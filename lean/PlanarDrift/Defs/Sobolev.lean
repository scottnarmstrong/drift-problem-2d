module

public import PlanarDrift.Defs.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Lipschitz domains, test functions, `H¹`, `H¹₀`, `H²` and the Dirichlet problem of Theorem A,
§1.2. The first four definitions of spaces are those of an earlier project. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

/-- Bounded Lipschitz domains: near each boundary point and in suitable orthonormal coordinates, `U`
is the set above the graph of a Lipschitz function. Connectedness is not required, so
that Theorem A covers more sets than in the paper. -/
structure IsLipschitzDomain (U : Set Plane) : Prop where
  isOpen : IsOpen U
  isBounded : Bornology.IsBounded U
  graph : ∀ x ∈ frontier U, ∃ (O : Plane ≃ₗᵢ[ℝ] Plane) (l : ℝ) (L : NNReal) (γ : ℝ → ℝ),
    0 < l ∧ LipschitzWith L γ ∧ ∀ y, dist y x < l → (y ∈ U ↔ γ (O (y - x) 0) < O (y - x) 1)

/-- Smooth test functions with compact support in `U`. -/
structure IsTest (U : Set Plane) (φ : Plane → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ U

/-- `u ∈ H¹(U)` with the gradient `p`. -/
structure IsH1 (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane) : Prop where
  memLp : MemLp u 2 (volume.restrict U)
  gradMemLp : MemLp p 2 (volume.restrict U)
  weakGrad : ∀ φ, IsTest U φ → ∀ i : Fin 2,
    ∫ x in U, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x in U, p x i * φ x

/-- `u ∈ H¹₀(U)` with the gradient `p`: a limit in `H¹(U)` of test functions. -/
structure IsH10 (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane) : Prop extends IsH1 U u p where
  approx : ∃ φ : ℕ → Plane → ℝ, (∀ n, IsTest U (φ n)) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict U)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x - p x) 2 (volume.restrict U)) atTop (𝓝 0)

/-- `h ∈ H²(U)` with the gradient `p` and the second derivatives `H i = ∇ pᵢ`. -/
structure IsH2 (U : Set Plane) (h : Plane → ℝ) (p : Plane → Plane) (H : Fin 2 → Plane → Plane) :
    Prop where
  isH1 : IsH1 U h p
  grad : ∀ i, IsH1 U (fun x => p x i) (H i)

/-- The norm of `H¹(U)`, for a function `f` with the gradient `p`. -/
noncomputable def h1Norm (U : Set Plane) (f : Plane → ℝ) (p : Plane → Plane) : ℝ≥0∞ :=
  eLpNorm f 2 (volume.restrict U) + eLpNorm p 2 (volume.restrict U)

/-- The norm of `H²(U)`, for a function `h` with the gradient `p` and second derivatives `H`. -/
noncomputable def h2Norm (U : Set Plane) (h : Plane → ℝ) (p : Plane → Plane)
    (H : Fin 2 → Plane → Plane) : ℝ≥0∞ :=
  h1Norm U h p + ∑ i, eLpNorm (H i) 2 (volume.restrict U)

/-- `u ∈ H¹(U)` is the weak solution of `-σ Δu + β·∇u = f` in `U` with `u = h` on `∂U`, that is,
`u - h ∈ H¹₀(U)`. -/
def SolvesDirichlet (U : Set Plane) (σ : ℝ) (β : Plane → Plane) (f h u : Plane → ℝ) : Prop :=
  ∃ p q : Plane → Plane, IsH1 U u p ∧ IsH10 U (fun x => u x - h x) q ∧ ∀ φ, IsTest U φ →
    σ * (∫ x in U, ⟪p x, ∇ φ x⟫) + ∫ x in U, ⟪β x, p x⟫ * φ x = ∫ x in U, f x * φ x

/-- The Dirichlet problem has exactly one solution, up to null sets. -/
def UniquelySolvable (U : Set Plane) (σ : ℝ) (β : Plane → Plane) (f h : Plane → ℝ) : Prop :=
  ∃ u, SolvesDirichlet U σ β f h u ∧
    ∀ v, SolvesDirichlet U σ β f h v → v =ᵐ[volume.restrict U] u

end PlanarDrift
