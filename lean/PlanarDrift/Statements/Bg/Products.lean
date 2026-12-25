module

public import PlanarDrift.Defs.Sobolev

/-! Background, node `b.h1.products`: integration by parts, products and quotients of functions in
`H¹(U)`. Used at §6.1, §11.3 and §12.3, where the paper quotes `W^{1,4}`; bounded
functions in `H¹` suffice. An earlier project has the case of one smooth factor
(`Proofs/PDE/Spaces/Product.lean`).

The products of two functions in `L²` below are integrable, so that no integral has a default value.
-/

@[expose] public section

open MeasureTheory Set

namespace PlanarDrift

/-- `b.h1.products`. Integration by parts for `u ∈ H¹(U)` and `w ∈ H¹₀(U)`: the definition of the
weak gradient extends to `H¹₀` by density. -/
def Bg.H1Parts.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u w : Plane → ℝ) (p r : Plane → Plane),
    IsH1 U u p → IsH10 U w r → ∀ i : Fin 2, ∫ x in U, u x * r x i = -∫ x in U, p x i * w x

/-- `b.h1.products`. The product rule. (i) For any two functions in `H¹(U)`, tested. (ii) If the
product and its gradient are in `L²(U)`, for example if one factor is bounded and the products of
the gradients with the other factors are in `L²`, then the product is in `H¹(U)`. Proof of (i):
approximate `χ u` by test functions, with a cutoff `χ` which is one near the support of `φ`; both
sides are continuous. -/
def Bg.H1Mul.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u v : Plane → ℝ) (p q : Plane → Plane),
    IsH1 U u p → IsH1 U v q →
    (∀ φ, IsTest U φ → ∀ i : Fin 2,
      ∫ x in U, u x * v x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        -∫ x in U, (u x * q x i + v x * p x i) * φ x) ∧
    (MemLp (fun x => u x * v x) 2 (volume.restrict U) →
      MemLp (fun x => u x • q x + v x • p x) 2 (volume.restrict U) →
      IsH1 U (fun x => u x * v x) (fun x => u x • q x + v x • p x))

/-- `b.h1.products`. The product of `f ∈ H¹₀(U)` and a bounded `g ∈ H¹(U)` is in `H¹₀(U)` if `f ∇g`
is in `L²`, in particular if `f` is bounded too. Proof: `min (φₙ⁺, f⁺) g` with test functions `φₙ →
f`. -/
def Bg.H10Mul.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (f g : Plane → ℝ) (p q : Plane → Plane) (M : ℝ),
    IsH10 U f p → IsH1 U g q → (∀ᵐ x ∂volume.restrict U, |g x| ≤ M) →
    MemLp (fun x => f x • q x) 2 (volume.restrict U) →
    IsH10 U (fun x => f x * g x) (fun x => f x • q x + g x • p x)

/-- `b.h1.products`. Quotients: if `g ∈ H¹(U)` is at least `c > 0` and `f ∇g` is in `L²`, then `f /
g` is in `H¹(U)`, and in `H¹₀(U)` if `f` is. No upper bound for `g` is needed. It covers `ρ/ρ^♯` at
§11.3, `ρ_r/ρ_s` at §3.2 and `φ/χ` at §12.3. -/
def Bg.H1Div.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (f g : Plane → ℝ) (p q : Plane → Plane) (c : ℝ), 0 < c →
    IsH1 U g q → (∀ᵐ x ∂volume.restrict U, c ≤ g x) →
    MemLp (fun x => f x • q x) 2 (volume.restrict U) →
    (IsH1 U f p →
      IsH1 U (fun x => f x / g x) (fun x => (g x)⁻¹ • p x - (f x / g x ^ 2) • q x)) ∧
    (IsH10 U f p →
      IsH10 U (fun x => f x / g x) (fun x => (g x)⁻¹ • p x - (f x / g x ^ 2) • q x))

end PlanarDrift
