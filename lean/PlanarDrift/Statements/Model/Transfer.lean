module

public import PlanarDrift.Defs.Running
public import PlanarDrift.Defs.Sobolev

/-! The step from a random drift on any probability space to a law on the space of drifts, and
Theorems A and B on the space of drifts (`u.model.transfer`, `t.A`, `t.B`; §1.1, §1.2,
§1.4, §1.8).

All sections of the proof work with a law `μ` on `Drift` with `IsDriftLaw μ Q`. The main theorems
for a random drift `b` on `Ω` follow from `Drift.SingleScale` and `Drift.TheoremB` for
`μ = driftLaw P b`: see `SingleScale.proof_of` and `TheoremB.proof_of` in
`Proofs/Model/SetupTransfer.lean`, where the other inputs are the unique solvability of the
Dirichlet problems (`Killed.Data`) and the statements on the particle (`Process.ParticleKernel`,
`Process.Running`). -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal

namespace PlanarDrift

universe u

/-- `u.model.transfer`, §1.1, §1.8. For a random drift `b` on a probability space `Ω`: (i) the
map `ω ↦ [b ω]` to the space of drifts is measurable, so `driftLaw P b` is a probability measure;
(ii) it satisfies (P1)–(P4) with the same `Q`; (iii) the information of `b` in an open set `U` is
the pull-back of `Drift.sigma U`. Expectations are transferred by `integral_map`, `lintegral_map`;
the fields of `[b ω]` and of `b ω` are equal, since the kernels depend on the class only
(`greenDensity_congr` and the lemmas after it).

Proof: (iii) and (i) from `Drift.Sigma`, since the integrals over bounded Borel sets do not see null
sets. Then (P1)–(P3) are statements on the laws of these integrals, which generate the Borel
σ-algebra; (P4) by Fubini, since `[b ω](x) = b ω x` for almost every `(ω, x)`. -/
def Drift.Law.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q : ℝ), IsRandomDrift P b Q →
    (Measurable fun ω => Drift.ofField (b ω)) ∧ IsProbabilityMeasure (driftLaw P b) ∧
    IsDriftLaw (driftLaw P b) Q ∧
    ∀ U : Set Plane, IsOpen U →
      fieldSigma b U = MeasurableSpace.comap (fun ω => Drift.ofField (b ω)) (Drift.sigma U)

/-- What the estimate (1.3) says about the numbers `ahom η`, for a law on the space of drifts:
`HomogenizesTo` of `Statements/Main.lean` without the clause on unique solutions, which holds for
every drift (`Killed.Data`). The event is any Borel set of drifts. The constant `C` depends on `μ`,
`U`, `ε`. -/
def HomogenizesOn (μ : Measure Drift) (η₀ : ℝ) (ahom : ℝ → ℝ) : Prop :=
  (∀ η ∈ Ioc 0 η₀, ahom η ∈ Icc (3 / 4) (4 / 3)) ∧
  ∀ U, IsLipschitzDomain U → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 2 ≤ R →
    ∃ G : Set Drift, MeasurableSet G ∧ ENNReal.ofReal (1 - ε) ≤ μ G ∧
      ∀ b ∈ G, ∀ f Df h Dh D2h, IsH1 U f Df → IsH2 U h Dh D2h → ∀ uR ubar,
        SolvesDirichlet U 1 (fun x => (η * R) • b (R • x)) f h uR →
        SolvesDirichlet U (ahom η) 0 f h ubar →
        eLpNorm (fun x => uR x - ubar x) 2 (volume.restrict U) ≤
          ENNReal.ofReal (C * Real.log R ^ (-(1 / 2) : ℝ)) * (h1Norm U f Df + h2Norm U h Dh D2h)

/-- What Theorem B says about one `η`, for a law on the space of drifts, §1.4: the rates of
`ā_r → ahom` and `ĝ_r/g_r → 1`, the second order `2 ahom g_r` of `ā_r - ahom`, and the two limits
`ĝ_r log r → 1` and `(ā_r - ahom) log r → 2 ahom`. These are the hypotheses of
`Process.flowsTo_of`. The numbers are those of the paper, `Running.Stmt`. -/
structure RunsTo (μ : Measure Drift) (Q η C ahom : ℝ) : Prop where
  /-- `|ā_r - ahom| ≤ C g_r`. -/
  diffusivity : ∀ r, 1 ≤ r → |runningDiffusivity μ η r - ahom| ≤ C * coupling η Q r
  /-- `|ā_r - ahom - 2 ahom g_r| ≤ C g_r^{11/10}` if `r ≥ g_r^{-1/16}`. -/
  second : ∀ r, 1 ≤ r → coupling η Q r ^ (-(1 / 16) : ℝ) ≤ r →
    |runningDiffusivity μ η r - ahom - 2 * ahom * coupling η Q r| ≤
      C * coupling η Q r ^ (11 / 10 : ℝ)
  /-- `|ĝ_r/g_r - 1| ≤ C g_r^{1/10}`. -/
  coupling : ∀ r, 1 ≤ r →
    |runningCoupling μ η r / coupling η Q r - 1| ≤ C * coupling η Q r ^ (1 / 10 : ℝ)
  /-- `ĝ_r log r → 1`. -/
  asymptotics : Tendsto (fun r => runningCoupling μ η r * Real.log r) atTop (𝓝 1)
  /-- `(ā_r - ahom) log r → 2 ahom`. -/
  limit : Tendsto (fun r => (runningDiffusivity μ η r - ahom) * Real.log r) atTop
    (𝓝 (2 * ahom))

/-- `t.A` on the space of drifts, §1.2, proof §4.6. -/
def Drift.SingleScale.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ ahom : ℝ → ℝ, HomogenizesOn μ η₀ ahom

/-- `t.B` on the space of drifts, §1.4, proof §4.6, with `ahom` as in Theorem A. -/
def Drift.TheoremB.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ ahom : ℝ → ℝ, HomogenizesOn μ η₀ ahom ∧
      ∃ C : ℝ, ∀ η ∈ Ioc 0 η₀, RunsTo μ Q η C (ahom η)

end PlanarDrift
