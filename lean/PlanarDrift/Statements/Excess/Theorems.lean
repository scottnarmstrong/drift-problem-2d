module

public import PlanarDrift.Defs.Induction
public import PlanarDrift.Statements.Model.Transfer

/-! The steps of the deduction of Theorems A and B from Theorem 4.1 and Proposition 4.6, §4.6, for
a law on the space of drifts. The assemblies are `Drift.TheoremB.proof_of` and
`Drift.SingleScale.proof_of` in `Proofs/Excess/AssemblyTheorems.lean`.

**Constants.** `P` is fixed as the largest of the numbers `P₀` of the propositions; then `η₀`
depends on the law only. In Theorem A the constants depend on `U`, `ε` and the law, but not on `η`
and `R`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `t.B`, §4.6: `𝒮(R)` for all `R`, and the limit `ahom` with its rate and the second order,
for all small `η`. `C` does not depend on `P`.

Proof: `Drift.Limit.proof_of`, from `InductionTheorem`, `Flow.Running`, with `R = r`, and
`Flow.Limit`. -/
def Drift.Limit.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ Cst C P₀ : ℝ, 1 ≤ Cst ∧ 0 < C ∧ ∀ P : ℝ, P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀,
        (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) ∧
        (∀ r : ℝ, 1 ≤ r → runningDiffusivity μ η r ∈ Icc (3 / 4 : ℝ) (4 / 3)) ∧
        ∃ ahom ∈ Icc (3 / 4 : ℝ) (4 / 3), RunsTo μ Q η C ahom

/-- `u.s8.tA.good`, §4.6: if `g_r` is small, then the square with centre `0` and side `r` is
`δ`-good at the length `r` with `δ ≤ C (log r)^{-1/2}`, outside an event of probability at most `ε`;
also `δ ≤ δ₀`. `c₀` and `C` do not depend on `η` and `r`.

Inputs: for `r ≥ 2 η^{-2/5}` `Residual.NextScale` and `Excess.NextScale` with `R = r/2`; for smaller
`r` the clauses (R), with `q = P log g_r⁻¹`, and (E) of `InductionAt`, and `log r ≤ C log g₀⁻¹`. In
`IsGoodAt` with `S = r` only `z = 0` occurs, and `r ‖𝐞_r‖_{C^{1/8}} ≤ 2 ‖r𝐞_r‖_{C^{99/100}}`. -/
def Drift.GoodSquare.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ ε δ₀ : ℝ, 0 < ε → 0 < δ₀ → ∃ c₀ C : ℝ, 0 < c₀ ∧ ∀ η ∈ Ioc 0 η₀,
        (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) → ∀ r : ℝ, 1 < r → coupling η Q r ≤ c₀ →
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ C * Real.log r ^ (-(1 / 2) : ℝ) ∧
            μ {b | ¬IsGoodAt μ η r δ 0 r b} ≤ ENNReal.ofReal ε

/-- `u.s8.tA.short`, §4.6: for a bounded drift the solution of the Dirichlet problem is
bounded by the data, for every realization; here in `L²(U)`. `C` depends on `U` and on the bound
`B`.

Proof: `Good.SupDrift` for `u - h`, whose right side `f + σ Δh - β·∇h` is in `L²(U)`; `Bg.H1Div` or
the definition of `IsH2` for `∫ ∇h·∇φ = -∫ Δh φ`. -/
def Drift.ShortLength.Stmt : Prop :=
  ∀ U : Set Plane, IsOpen U → Bornology.IsBounded U → ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ β : Plane → Plane, AEStronglyMeasurable β (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict U, ‖β x‖ ≤ B) →
      ∀ (f h u : Plane → ℝ) (p ph : Plane → Plane) (H : Fin 2 → Plane → Plane),
        IsH1 U f p → IsH2 U h ph H → SolvesDirichlet U σ β f h u →
        eLpNorm u 2 (volume.restrict U) ≤ ENNReal.ofReal C * (h1Norm U f p + h2Norm U h ph H)

/-- §4.6: the solutions of `-σ Δv = f` for two values of `σ`, with the same boundary values.

Proof: `v - v'` is in `H¹₀(U)` and `∫ ∇(v-v')·∇φ = (1/σ - 1/σ') ∫ fφ`; test with `v - v'`, and
`Bg.Poincare` in a square which contains `U`. -/
def Drift.DiffusivityChange.Stmt : Prop :=
  ∀ U : Set Plane, IsOpen U → Bornology.IsBounded U → ∃ C : ℝ, 0 < C ∧
    ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ σ' ∈ Icc (1 / 2 : ℝ) 2, ∀ (f h v v' : Plane → ℝ) (p : Plane → Plane),
      IsH1 U f p → SolvesDirichlet U σ 0 f h v → SolvesDirichlet U σ' 0 f h v' →
      eLpNorm (fun x => v x - v' x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (C * |σ - σ'|) * h1Norm U f p

/-- §4.6: the Dirichlet problem in `V = K⁻¹U`, with the norms. (i) `V` is a Lipschitz domain;
(ii) the data; (iii) the solution; (iv) the norm of `L²`.

Inputs: `Bg.H1Affine` with `O = 1`, `z = 0`, `s = K`; the change of variables
`MeasureTheory.Measure.setIntegral_comp_smul`, and the norm of `L²(V)` of `g(K·)` is `K⁻¹` times
that of `g`. Test functions in `V` are `φ(K·)` with test functions `φ` in `U`. -/
def Drift.Rescale.Stmt : Prop :=
  ∀ (U : Set Plane) (K : ℝ), IsOpen U → 1 ≤ K →
    (IsLipschitzDomain U → IsLipschitzDomain ((K • ·) ⁻¹' U)) ∧
    (∀ (f h : Plane → ℝ) (p ph : Plane → Plane) (H : Fin 2 → Plane → Plane),
      IsH1 U f p → IsH2 U h ph H → ∃ (p' ph' : Plane → Plane) (H' : Fin 2 → Plane → Plane),
        IsH1 ((K • ·) ⁻¹' U) (fun x => K ^ 2 * f (K • x)) p' ∧
        IsH2 ((K • ·) ⁻¹' U) (fun x => h (K • x)) ph' H' ∧
        h1Norm ((K • ·) ⁻¹' U) (fun x => K ^ 2 * f (K • x)) p' +
            h2Norm ((K • ·) ⁻¹' U) (fun x => h (K • x)) ph' H' ≤
          ENNReal.ofReal (K ^ 2) * (h1Norm U f p + h2Norm U h ph H)) ∧
    (∀ (σ : ℝ) (β : Plane → Plane) (f h u : Plane → ℝ), SolvesDirichlet U σ β f h u →
      SolvesDirichlet ((K • ·) ⁻¹' U) σ (fun x => K • β (K • x)) (fun x => K ^ 2 * f (K • x))
        (fun x => h (K • x)) (fun x => u (K • x))) ∧
    ∀ g : Plane → ℝ, eLpNorm g 2 (volume.restrict U) =
      ENNReal.ofReal K * eLpNorm (fun x => g (K • x)) 2 (volume.restrict ((K • ·) ⁻¹' U))

end PlanarDrift
