module

public import PlanarDrift.Defs.Residual
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-! Section 11, the leading field, §11.4: Lemmas Lemma 11.7, Lemma 11.8 and l.CU.gauss.

**Constants.** `ω` is the fixed function of §11.4. `C`, `c` and `A₀` depend on `ω` and on the law
only. They are quantified before `A`, `C_*` and `P`: this is the point of the subsection (§11.4:
"The constants `C` and `c` depend neither on `P` nor on `C_*`", §11.4). `P₀` and `η₀` are inside
`Standing`.

**Measurability.** `ê_z`, `ẽ` and their integrals are jointly measurable in the drift and the point
(`Residual.LocalField`, part Model); `ê_z` is bounded by `δ`, and `ẽ` for each `r₀` and `η` by a
constant. So the variances and covariances below are those of bounded variables, and no integral has
a default value. The norms in `L²(μ)` have values in `[0,∞]`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-! ### The local residual -/

/-- The properties of the local residual (`x.CU.local`, §11.4): `ê_z(y)` is measurable jointly
in the drift and `y`, and `|ê_z| ≤ δ` in `z + (-2,2)²`; its integrals against `𝓑ψ` are determined by
the drift in the halo of `□_z`, they are the conditional expectations of those of `ẽ`, and they are
at most `C δ ‖ψ‖_{C²}`.

Inputs: `Residual.LocalMean`, `Residual.GoodMeasurable`, the joint measurability of the residual, `N
≥ 4`, and Fubini's theorem on `𝒢(□_z)`, where the integrand is bounded. -/
def Residual.LocalField.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (S : Scales) (z : Fin 2 → ℤ), 0 < S.η → 0 < S.r₀ → 4 ≤ S.N → 0 ≤ S.δ →
    S.σ ∈ Icc (1 / 2 : ℝ) 2 →
    Measurable (fun q : Drift × Plane => S.localField z q.1 q.2) ∧
    (∀ b, ∀ y ∈ openSquare (latticePoint z) 4, ‖S.localField z b y‖ ≤ S.δ) ∧
    ∀ (ψ : Plane → Plane) (B : ℝ), IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ →
      Measurable[Drift.sigma (S.haloAt z)] (S.localInt z ψ) ∧
      (∀ b, S.localInt z ψ b = Drift.localMean S.μ (S.haloAt z) (S.good z) (S.trueInt ψ) b) ∧
      ∀ b, |S.localInt z ψ b| ≤ C * S.δ * B

/-- "By (P1) we may assume that `z = 0`", §11.4: the local residual of `□_z` is that of `□_0`
for the shifted drift, almost surely. Here it matters that `r₀` is an integer. Proof: the gauge is
equivariant under shifts (part Model), and a regular conditional law is unique up to a null set. -/
def Residual.LocalShift.Stmt : Prop :=
  ∀ S : Scales, IsDriftLaw S.μ S.Q → 0 < S.η → 0 < S.r₀ → 4 ≤ S.N → 0 ≤ S.δ →
    ∀ (z : Fin 2 → ℤ) (ψ : Plane → Plane) (B : ℝ),
      IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ →
      ∀ᵐ b ∂S.μ, S.localInt z ψ b =
        S.localInt 0 (fun y => ψ (y + latticePoint z)) (Drift.shift (S.r₀ • latticePoint z) b) ∧
        S.trueInt ψ b =
          S.trueInt (fun y => ψ (y + latticePoint z)) (Drift.shift (S.r₀ • latticePoint z) b)

/-- Lemma 11.7, §11.4, proof §11.4: for `φ ∈ C_c^2(z + (-2,2)²)` with `‖φ‖_{C²} ≤ B`,
`𝔼[|∫ (ê_z - ẽ)·𝓑φ|²]^{1/2} ≤ g^{P/5} B`.

Inputs: `Residual.LocalShift`, `Residual.Unique` at the length `r₀`, `Residual.CompletionExists` and
`Residual.CompletionAverage` for `F = trueInt φ`, `Residual.GoodProb`, Proposition 4.9 for the order
4 off
the event `𝒢(□_0)`, `Residual.Params`. -/
def Residual.Local.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S _ =>
      ∀ (z : Fin 2 → ℤ) (φ : Plane → Plane) (B : ℝ),
        IsCkTest 2 1 (openSquare (latticePoint z) 4) B φ →
        eLpNorm (fun b => S.localInt z φ b - S.trueInt φ b) 2 S.μ ≤
          ENNReal.ofReal (S.g ^ (S.P / 5) * B)

/-! ### The variance of a block -/

/-- `u.CU.varlocal`, Step 1 of the proof of Lemma 11.8, §11.4, with (11.10): the
variance of the sum of `ξ̂_z` over a square of `n²` points is at most `n²` times the sum of all
covariances of the `ξ̃_z`, plus the sum of the absolute values at distances above `g⁻³`, plus `g`.
The two error terms `C n N³ δ²` and `C g^{P/5-6}` of the paper are in the last `g`. The covariances
of the `ξ̃_z` are summable by hypothesis; that they are is part of `Residual.SumCov`.

Inputs: `Residual.LocalField`, `Residual.LocalShift`, `Residual.Local`, (P1), (P2). -/
def Residual.VarLocal.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S _ => ∀ p : Plane, ‖p‖ = 1 →
      Summable (fun z => cov[S.trueCell ω p 0, S.trueCell ω p z; S.μ]) →
      ∀ a : Fin 2 → ℤ, Var[fun b => ∑ z ∈ S.block a, S.localCell ω p z b; S.μ] ≤
        S.n ^ 2 * (∑' z, cov[S.trueCell ω p 0, S.trueCell ω p z; S.μ] +
          ∑' z, {z | S.g ^ (-3 : ℝ) < ‖latticePoint z‖}.indicator
            (fun z => |cov[S.trueCell ω p 0, S.trueCell ω p z; S.μ]|) z + S.g)

/-- `u.CU.sumcov`, Step 2, §11.4: the sum of all covariances of the `ξ̃_z` converges absolutely
and is `η² Q_{r₀} = 4π ā_{r₀}² ĝ_{r₀} ≤ C g`. This is the only term of the order of `g`, and `C`
does not depend on `C_*` or `P`.

Inputs: Lemma 3.2 in the form with one variable integrated over the plane, (P1) with `r₀` an
integer, `∑_z 𝓑(ω_z p) = p`, p.flow. -/
def Residual.SumCov.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S _ => ∀ p : Plane, ‖p‖ = 1 →
      HasSum (fun z => cov[S.trueCell ω p 0, S.trueCell ω p z; S.μ])
        (S.η ^ 2 * runningStrength S.μ S.η S.r₀) ∧
      S.η ^ 2 * runningStrength S.μ S.η S.r₀ ≤ C * S.g

/-- `u.CU.covtail`, Step 3, §11.4: the sum of `|cov[ξ̃_0, ξ̃_z]|` over `|z| > g⁻³` is at most
`g`.

Proof without paths: `ξ̃_z = ∫ 𝖯_{r₀} F_z` with `|F_z(y)| ≤ C r₀ e^{-c|y-z|}` in units of `r₀`.
Replace the resolvent of the plane by that of the disk `B_{|z|/3}(z')`, `z' ∈ {0, z}`, which depends
on the drift in the disk only (part Model). The error is bounded by Proposition 4.5; separate the
starting points at `|y - z'| = |z|/5`. By (P2) the two localized variables are independent. The
covariance is at most `C r₀² e^{-c|z|}`, and `log r₀ ≤ g⁻¹`. -/
def Residual.CovTail.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S _ => ∀ p : Plane, ‖p‖ = 1 →
      Summable ({z | S.g ^ (-3 : ℝ) < ‖latticePoint z‖}.indicator
        (fun z => |cov[S.trueCell ω p 0, S.trueCell ω p z; S.μ]|)) ∧
      ∑' z, {z | S.g ^ (-3 : ℝ) < ‖latticePoint z‖}.indicator
        (fun z => |cov[S.trueCell ω p 0, S.trueCell ω p z; S.μ]|) z ≤ S.g

/-- Lemma 11.8, §11.4, proof §11.4: for a square `Z` of `n²` points and `|p| = 1`,
`var[∑_{z ∈ Z} ∫ ê_z·𝓑(ω_z p)] ≤ C n² g`. `C` depends neither on `C_*` nor on `P`.

Assembly: `Residual.Variance.proof_of`, from the three steps above. -/
def Residual.Variance.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C A₀ : ℝ, 0 < C ∧ ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S _ =>
      ∀ (a : Fin 2 → ℤ) (p : Plane), ‖p‖ = 1 →
        Var[fun b => ∑ z ∈ S.block a, S.localCell ω p z b; S.μ] ≤ C * S.n ^ 2 * S.g

/-! ### The Gaussian bound -/

/-- `u.CU.mean`, §11.4: for `g^{1/40} ≤ t ≤ 1` and a field `φ` supported in a disk of radius
`2t` with `t^j |∇^j φ| ≤ 1` for `j ≤ 4`, the expectation of `∫ f̂·φ` is at most `g^{1/2} t / 2`.

Inputs: `Residual.Local`; the expectation of `ẽ` is periodic under `ℤ²` by (P1), odd by (P3) and at
most `(C_* g_{r₀})^{1/2}` by clause (R), so its integral over a period cell is zero. No periodic
Poisson equation is needed: `∫ F ψ = ∫ F (ψ - ψ * 1_cell)` for a periodic `F` with mean zero, and
the difference is bounded by second derivatives of `ψ`, the cell being centred at `0`. -/
def Residual.Mean.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S _ =>
      ∀ (t : ℝ) (x : Plane) (φ : Plane → Plane), S.g ^ (1 / 40 : ℝ) ≤ t → t ≤ 1 →
        IsCkTest 4 t (Metric.ball x (2 * t)) 1 φ →
        |∫ b, S.leading ω b φ ∂S.μ| ≤ √S.g * t / 2

/-- `u.CU.bernstein`, (11.12), §11.4, proof §11.4: for the same `t` and `φ` and
every `λ ≥ 1`, `ℙ[|∫ f̂·φ| > λ g^{1/2} t] ≤ C exp(-c min(λ², g^{-1/20} λ))`.

Inputs: `Residual.Mean`, `Residual.Variance`, `Residual.LocalField` (locality, bound), (P2) with
`Bg.SeparatedIndep`, and `Bg.ColoredBernstein` with four classes of blocks. -/
def Residual.Bernstein.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C c A₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S _ =>
      ∀ (t : ℝ) (x : Plane) (φ : Plane → Plane), S.g ^ (1 / 40 : ℝ) ≤ t → t ≤ 1 →
        IsCkTest 4 t (Metric.ball x (2 * t)) 1 φ → ∀ l : ℝ, 1 ≤ l →
        S.μ {b | l * √S.g * t < |S.leading ω b φ|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * min (l ^ 2) (S.g ^ (-(1 / 20) : ℝ) * l))))

/-- Lemma 11.9, §11.4, proof §11.4: for every `T ≥ 1`, with probability at least `1 - C
e^{-cT²} - g^{4P}`, `[f̂]_t ≤ C (T + |log t|) g^{1/2} t` for every dyadic `t = 2^{-j} ≥ g^{1/40}`;
here `|log t|` is replaced by `j`. `C` and `c` depend neither on `C_*` nor on `P`.

Inputs: `Residual.Bernstein` and `Bg.TestExpansion` for the components of `φ`. The functional `f̂`
may be applied to the series term by term, since it converges with its first four derivatives. -/
def Residual.Gauss.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C c A₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S _ => ∀ T : ℝ, 1 ≤ T →
      S.μ {b | ¬∀ j : ℕ, S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ j →
          SeminormLE (S.leading ω b) ((1 / 2 : ℝ) ^ j) (C * (T + j) * √S.g * (1 / 2 : ℝ) ^ j)} ≤
        ENNReal.ofReal (C * Real.exp (-(c * T ^ 2)) + S.g ^ (4 * S.P))

end PlanarDrift
