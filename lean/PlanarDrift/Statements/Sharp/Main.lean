module

public import PlanarDrift.Defs.Residual
public import PlanarDrift.Statements.MainTheorems
public import PlanarDrift.Statements.Model.Theorems

/-! Section 13, the sharp rate at all scales: the common setting, §13, the sums `S_r(φ)`,
§13.1, the two lemmas Lemma 13.1 (§13.1) and Lemma 13.2 (§13.2), and Theorem C for a law
on the space of drifts (§13.3).

**Constants.** `A` (the constant in `N` and `δ`), `C_*`, `P` and `η` are fixed. All limits are for
this `η`, so no constant has to be uniform in it, §13. "Almost surely" comes before "for every
solution": the null set may depend on `V`, `φ`, `M`, and not on `u`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-- The setting of Section 13, §13: `η ∈ (0, η₀]` and `P` are those of the proof of Theorem A, so
that `𝒮(R)` holds for every `R ≥ 1`. The assertion `B` is about the data of Section 11 for all
lengths `r`, with the same `A`, `C_*`, `P` and `η`. -/
def AtAllLengths (μ : Measure Drift) [hμ : IsProbabilityMeasure μ] (Q A : ℝ)
    (B : (ℝ → Scales) → Prop) : Prop :=
  ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀,
    (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) → B fun r => ⟨μ, hμ, Q, η, A, Cst, P, r⟩

namespace Scales

variable (S : Scales)

/-- `D_r = (g log g⁻¹)^{1/2}`, §13.1. -/
noncomputable def D : ℝ := √(S.g * Real.log S.g⁻¹)

/-- The sum `S_r(φ) = h ∑_z φ(hz) (ξ_z - 𝔼[ξ_z])` of (13.1), §13.1, where
`ξ_z = ∫ ê_z·𝓑(ω_z p)` with `p = (1,0)` is `localCell`. For `φ` with compact support it is finite.
-/
noncomputable def testSum (ω : Plane → ℝ) (φ : Plane → ℝ) (b : Drift) : ℝ :=
  S.h * ∑ᶠ z : Fin 2 → ℤ, φ (S.h • latticePoint z) *
    (S.localCell ω (EuclideanSpace.single 0 1) z b -
      ∫ d, S.localCell ω (EuclideanSpace.single 0 1) z d ∂S.μ)

end Scales

/-- `u` solves `-Δu + ηr b(r·)·∇u = 0` in `V`, without boundary values; `p` is its gradient. -/
structure IsHomogeneousSol (V : Set Plane) (β : Plane → Plane) (u : Plane → ℝ) (p : Plane → Plane) :
    Prop where
  isH1 : IsH1 V u p
  eqn : ∀ φ, IsTest V φ → (∫ x in V, ⟪p x, ∇ φ x⟫) + ∫ x in V, ⟪β x, p x⟫ * φ x = 0

/-- **Lemma 13.1**, §13.1, proof §13.1. Let `V` be bounded and open, `φ ∈ C_c^∞(V)`,
`M < ∞`. Almost surely, as `r → ∞` along the powers of two,
`σ ∫_V (u - x₁) Δφ = S_r(φ) + o(g^{1/2})`, uniformly for all solutions `u ∈ H¹(V)` of
`-Δu + ηr b(r·)·∇u = 0` with `‖u - x₁‖_{L²(V)} ≤ M D_r`. -/
def Sharp.Test.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S =>
      ∀ (V : Set Plane) (φ : Plane → ℝ) (M : ℝ), IsOpen V → Bornology.IsBounded V → IsTest V φ →
        ∀ᵐ b ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (u : Plane → ℝ) (p : Plane → Plane),
          IsHomogeneousSol V (fun x => ((S (2 ^ n)).η * 2 ^ n) • b ((2 : ℝ) ^ n • x)) u p →
          eLpNorm (fun x => u x - x 0) 2 (volume.restrict V) ≤
            ENNReal.ofReal (M * (S (2 ^ n)).D) →
          |(S (2 ^ n)).σ * (∫ x in V, (u x - x 0) * Δ φ x) - (S (2 ^ n)).testSum ω φ b| ≤
            ε * √(S (2 ^ n)).g

/-- **Lemma 13.2**, §13.2, proof §13.2: for `φ ∈ C_c^∞(ℝ²)`, almost surely
`limsup |S_r(φ)| / D_r = (8π)^{1/2} ā ‖φ‖_{L²}` as `r → ∞` along the powers of two. Here `ā` is the
limit of `ā_r`, which exists by Theorem B; the limit superior is taken in `[0,∞]`. -/
def Sharp.Iterated.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S =>
      ∀ ahom : ℝ, Tendsto (runningDiffusivity μ (S 1).η) atTop (nhds ahom) →
      ∀ φ : Plane → ℝ, IsTest univ φ → ∀ᵐ b ∂μ,
        limsup (fun n : ℕ => ENNReal.ofReal (|(S (2 ^ n)).testSum ω φ b| / (S (2 ^ n)).D)) atTop =
          ENNReal.ofReal (√(8 * Real.pi) * ahom * √(∫ x, φ x ^ 2))

/-- **Theorem C** for a law on the space of drifts, §1.4, proof §13.3.

Assembly from `Sharp.RateUnit`, for domains in the unit square, `Sharp.RateDilate`,
`Bg.DilateEigenvalue` and `Bg.FirstEigenvalue`. -/
def Sharp.Rate.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀,
      (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) →
      ∀ ahom : ℝ, 0 < ahom → Tendsto (runningDiffusivity μ η) atTop (nhds ahom) →
      ∀ U, IsLipschitzDomain U → ∀ l : ℝ, IsFirstEigenvalue U l → SharpRateOn μ η U l

/-- The first eigenvalue of a bounded Lipschitz domain exists and is positive; with it,
`‖ψ‖ ≤ l⁻¹ ‖F‖` for the solution `ψ ∈ H¹₀(U)` of `-Δψ = F`, §13.3. (It holds for every bounded
open set.) -/
def Bg.FirstEigenvalue.Stmt : Prop :=
  ∀ U, IsLipschitzDomain U → U.Nonempty → ∃ l : ℝ, 0 < l ∧ IsFirstEigenvalue U l ∧
    ∀ (F ψ : Plane → ℝ) (p : Plane → Plane), MemLp F 2 (volume.restrict U) → IsH10 U ψ p →
      (∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x) →
      ENNReal.ofReal l * eLpNorm ψ 2 (volume.restrict U) ≤ eLpNorm F 2 (volume.restrict U)

end PlanarDrift
