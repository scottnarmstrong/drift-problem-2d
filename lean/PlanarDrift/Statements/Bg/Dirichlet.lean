module

public import PlanarDrift.Defs.Coarse
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Background on linear equations in bounded open sets for a fixed drift: existence and uniqueness
(`b.lax.milgram`, §8.3; `b.dirichlet`, §6.1, §6.4) and the maximum principle with boundary values
(`b.maxprinciple.weak`, §6.4). All bounds of the coefficients are qualitative: no constant
occurs in a conclusion. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- An equation with data in `L²(U)` holds for all test functions in `H¹₀(U)` (used without comment,
for example at §6.4 and §8.2). By approximation; `p`, `g`, `q` in `L²(U)` give the convergence of
all integrals. -/
def Bg.WeakSolH10.Stmt : Prop :=
  ∀ (U : Set Plane) (ρ k : Plane → ℝ) (g p : Plane → Plane) (q : Plane → ℝ), IsOpen U →
    IsCoeff U ρ k → MemLp g 2 (volume.restrict U) → MemLp q 2 (volume.restrict U) →
    MemLp p 2 (volume.restrict U) → IsWeakSol U ρ k g q p → ∀ w r, IsH10 U w r →
    ∫ x in U, ⟪flux ρ k p x, r x⟫ = ∫ x in U, (q x * w x - ⟪g x, r x⟫)

/-- `b.lax.milgram`. The equation `-∇·(𝐚∇u + u b₁) + b₂·∇u + m u = f + ∇·g` has exactly one solution
in `H¹₀(U)`, if the form is coercive on test functions. Lax–Milgram: Mathlib,
`IsCoercive.continuousLinearEquivOfBilin`. The users are the killed resolvent at a small length (`𝐚
= I`, the drift is `b₂` for `𝓛` and `-b₁` or `b₁` for the adjoint), and the potentials of §8.4, for
which `b₁ = 𝐞`, `m = θρ`. -/
def Bg.LaxMilgram.Stmt : Prop :=
  ∀ (U : Set Plane) (ρ k m : Plane → ℝ) (b₁ b₂ : Plane → Plane) (c : ℝ), IsOpen U →
    Bornology.IsBounded U → IsCoeff U ρ k → MemLp m ∞ (volume.restrict U) →
    MemLp b₁ ∞ (volume.restrict U) → MemLp b₂ ∞ (volume.restrict U) → 0 < c →
    (∀ φ, IsTest U φ → c * ∫ x in U, ‖∇ φ x‖ ^ 2 ≤
      ∫ x in U, (ρ x * ‖∇ φ x‖ ^ 2 + φ x * ⟪b₁ x + b₂ x, ∇ φ x⟫ + m x * φ x ^ 2)) →
    ∀ (f : Plane → ℝ) (g : Plane → Plane), MemLp f 2 (volume.restrict U) →
      MemLp g 2 (volume.restrict U) →
    ∃ u p, IsH10 U u p ∧
      (∀ w r, IsH10 U w r → ∫ x in U, (⟪flux ρ k p x + u x • b₁ x, r x⟫ +
        (⟪b₂ x, p x⟫ + m x * u x) * w x) = ∫ x in U, (f x * w x - ⟪g x, r x⟫)) ∧
      ∀ u' p', IsH10 U u' p' →
        (∀ φ, IsTest U φ → ∫ x in U, (⟪flux ρ k p' x + u' x • b₁ x, ∇ φ x⟫ +
          (⟪b₂ x, p' x⟫ + m x * u' x) * φ x) = ∫ x in U, (f x * φ x - ⟪g x, ∇ φ x⟫)) →
        u' =ᵐ[volume.restrict U] u ∧ p' =ᵐ[volume.restrict U] p

/-- `b.dirichlet`. The Dirichlet problem for `-∇·(𝐚∇u) + αu = q + ∇·g` with `α ≥ 0` and the boundary
values of a function `V ∈ H¹(U)`: existence and uniqueness. Port of `DirichletProblem` of
an earlier project, with a variable `ρ` in place of the
constant `ν` and the term `αu` (§6.3). From `Bg.LaxMilgram` for `u - V`, or in the same way. -/
def Bg.Dirichlet.Stmt : Prop :=
  ∀ (U : Set Plane) (ρ k : Plane → ℝ) (α : ℝ), IsOpen U → Bornology.IsBounded U → IsCoeff U ρ k →
    0 ≤ α → ∀ (V : Plane → ℝ) (pV : Plane → Plane), IsH1 U V pV →
    ∀ (g : Plane → Plane) (q : Plane → ℝ), MemLp g 2 (volume.restrict U) →
      MemLp q 2 (volume.restrict U) →
    ∃ u p, IsH1 U u p ∧ IsH10 U (fun x => u x - V x) (fun x => p x - pV x) ∧
      IsWeakSol U ρ k g (fun x => q x - α * u x) p ∧
      ∀ u' p', IsH10 U (fun x => u' x - V x) (fun x => p' x - pV x) →
        IsWeakSol U ρ k g (fun x => q x - α * u' x) p' →
        u' =ᵐ[volume.restrict U] u ∧ p' =ᵐ[volume.restrict U] p

/-- `b.maxprinciple.weak`, first form: a subsolution with `(u-M)₊ ∈ H¹₀(U)` is at most `M`. Port of
`WeakMaximum` of an earlier project, with a variable `ρ`. Test with `(u-M)₊`; `Jξ·ξ = 0`. -/
def Bg.WeakMaximum.Stmt : Prop :=
  ∀ (U : Set Plane) (ρ k : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsCoeff U ρ k →
    ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH1 U u p →
    (∀ w r, IsH10 U w r → 0 ≤ᵐ[volume.restrict U] w → ∫ x in U, ⟪flux ρ k p x, r x⟫ ≤ 0) →
    ∀ M : ℝ, (∃ r, IsH10 U (fun x => max (u x - M) 0) r) → ∀ᵐ x ∂volume.restrict U, u x ≤ M

/-- `b.maxprinciple.weak`, §6.4: a solution of the homogeneous equation with continuous
boundary values `g` is at most the maximum of `g` on the boundary. For the lower bound apply it to
`-v`, `-g`. Here `v ∈ g + H¹₀(U)` and `g` is continuous on the closure. Proof: for `ε > 0` the
function `(v-m-ε)₊` is at most `|v-g| + (g-m-ε)₊`, and the last term vanishes near the boundary; so
it is in `H¹₀(U)` by `Bg.H10Sandwich` and `Bg.H10OfCompact`, and `Bg.WeakMaximum` applies. -/
def Bg.BoundaryMaximum.Stmt : Prop :=
  ∀ (U : Set Plane) (ρ k : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsCoeff U ρ k →
    ∀ (v g : Plane → ℝ) (p pg : Plane → Plane), IsH1 U v p → IsH1 U g pg →
    IsWeakSol U ρ k 0 0 p → IsH10 U (fun x => v x - g x) (fun x => p x - pg x) →
    ContinuousOn g (closure U) → ∀ m : ℝ, (∀ x ∈ frontier U, g x ≤ m) →
    ∀ᵐ x ∂volume.restrict U, v x ≤ m

end PlanarDrift
