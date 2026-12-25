module

public import PlanarDrift.Statements.Bg.Layer
public import PlanarDrift.Statements.MainTheorems
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-! Background for the proof of Theorem C, §13.3: the first eigenvalue, the solution operator
of the Dirichlet problem, and the approximation of its solutions by test functions, in the form of
inequalities for functions with a bounded norm `layerNorm`. `Bg.FirstEigenvalue` itself is in
`Statements/Sharp/Main.lean`. No drift occurs. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-- The solution operator `T : F ↦ ψ` of `-Δψ = F`, `ψ ∈ H¹₀(U)`, in `L²(U)`: it is linear, bounded,
symmetric and compact, and `ψ` is unique.

Proof: `Bg.Dirichlet` with `ρ = 1`; symmetry by testing with solutions (`Bg.WeakSolH10`).
Compactness: `U` lies in a square; the averages of the extension by zero over the cells of
generation `i` are operators of finite rank, and `‖ψ - ψ_i‖ ≤ C 3⁻ⁱ ‖∇ψ‖` by `Bg.Poincare` in the
cells; the compact operators are closed. -/
def Bg.DirichletInverse.Stmt : Prop :=
  ∀ U : Set Plane, IsOpen U → Bornology.IsBounded U →
    ∃ T : Lp ℝ 2 (volume.restrict U) →L[ℝ] Lp ℝ 2 (volume.restrict U),
      IsCompactOperator T ∧ (∀ F G, ⟪T F, G⟫ = ⟪F, T G⟫) ∧
      ∀ F : Lp ℝ 2 (volume.restrict U),
        (∃ p, IsH10 U (T F) p ∧
          ∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x) ∧
        ∀ ψ p, IsH10 U ψ p →
          (∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x) →
          ψ =ᵐ[volume.restrict U] T F

/-- The norm of a compact, symmetric and nonnegative operator is an eigenvalue. Mathlib has the
spectral theorem for compact symmetric operators and `IsSelfAdjoint.hasEigenvector_of_isMaxOn`. -/
def Bg.CompactNorm.Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E),
    IsCompactOperator T → (∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) → (∀ x, 0 ≤ ⟪T x, x⟫) → T ≠ 0 →
    ∃ x, x ≠ 0 ∧ T x = ‖T‖ • x

/-- The change of units `x = K y` for eigenvalues, §4.6 and §13.3: `V = K⁻¹U` has the first
eigenvalue `K² λ₁(U)`. That `V` is a Lipschitz domain is in `Drift.Rescale`. Input: `Bg.H1Affine`
with `K` and with `K⁻¹`. -/
def Bg.DilateEigenvalue.Stmt : Prop :=
  ∀ (U : Set Plane) (K l : ℝ), IsOpen U → 0 < K → IsFirstEigenvalue U l →
    IsFirstEigenvalue ((fun y => K • y) ⁻¹' U) (K ^ 2 * l)

/-- §13.3, in place of the convergence `φᵢ → ψ` in `H^{5/4}`: for the solution `ψ` of `-Δψ = F`
there is a test function `φ` close to `ψ`, such that `∫ w (F + Δφ)` is small, uniformly for all `w`
with a bounded norm `layerNorm`.

Proof: take `χ_t ψ` with `Bg.LayerCutoff` and approximate it by `Bg.MollifyLaplace`. Weakly
`F + Δ(χ_t ψ) = (1-χ_t) F + 2∇χ_t·∇ψ + ψ Δχ_t`, and this vanishes outside the layer of width `t`,
where the norm of `w` in `L²` is at most `t^{5/8}`. The norm of `∇ψ` in the layer is at most
`C t^{1/2}` by `Bg.LipLayer` with `s = 0`, and that of `ψ` at most `C t^{3/2}` by
`Bg.LipH10LayerLocal`; the global bound of `Bg.LipH10Layer` gives only `C t` and is not enough. The
sum is at most `C t^{1/8}`. -/
def Bg.TestLaplacian.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → ∀ (F ψ : Plane → ℝ) (p : Plane → Plane),
    MemLp F 2 (volume.restrict U) → IsH10 U ψ p →
    (∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x) →
    ∀ M ε : ℝ, 0 < ε → ∃ φ, IsTest U φ ∧
      eLpNorm (fun x => φ x - ψ x) 2 (volume.restrict U) ≤ ENNReal.ofReal ε ∧
      ∀ w : Plane → ℝ, MemLp w 2 (volume.restrict U) → layerNorm U w ≤ ENNReal.ofReal M →
        |∫ x in U, w x * (F x + Δ φ x)| ≤ ε

/-- §13.3 for the averages of `w` over finitely many sets, in place of the weak limit and the
countable dense set: finitely many test functions `φᵢ` with `‖φᵢ‖ ≤ l⁻¹ + ε` control the norm of
the averages. Here `l⁻¹` is a bound for the solution operator.

Proof: the averages `Pw` are in the span `X` of the indicator functions, which has finite dimension,
and `‖Pw‖ = ∫ w G` with `G = Pw / ‖Pw‖ ∈ X`. Take a finite net `G_i` of the unit ball of `X` (with
`0`, so that `N > 0`), the solutions `ψ_i` of `-Δψ_i = G_i` (`Bg.Dirichlet`), and `φ_i` from
`Bg.TestLaplacian`. The norm of `w` in `L²` is bounded by `layerNorm`, as `U` is bounded. -/
def Bg.SupTest.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → ∀ l : ℝ, 0 < l →
    (∀ (F ψ : Plane → ℝ) (p : Plane → Plane), MemLp F 2 (volume.restrict U) → IsH10 U ψ p →
      (∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x) →
      ENNReal.ofReal l * eLpNorm ψ 2 (volume.restrict U) ≤ eLpNorm F 2 (volume.restrict U)) →
    ∀ (M ε : ℝ) (m : ℕ) (E : Fin m → Set Plane), 0 < ε →
      (∀ j, MeasurableSet (E j) ∧ E j ⊆ U ∧ volume (E j) ≠ 0) →
      Pairwise (fun j k => Disjoint (E j) (E k)) →
      ∃ (N : ℕ) (φ : Fin N → Plane → ℝ),
        (∀ i, IsTest U (φ i) ∧ √(∫ x, φ i x ^ 2) ≤ l⁻¹ + ε) ∧
        ∀ w : Plane → ℝ, MemLp w 2 (volume.restrict U) → layerNorm U w ≤ ENNReal.ofReal M →
          ∃ i, eLpNorm (fun x => ∑ j, (E j).indicator (fun _ => ⨍ y in E j, w y) x) 2
            (volume.restrict U) ≤ ENNReal.ofReal (|∫ x in U, w x * Δ (φ i) x| + ε)

end PlanarDrift
