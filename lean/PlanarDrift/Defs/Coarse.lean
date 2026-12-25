module

public import PlanarDrift.Defs.Norms

/-! Coefficient fields `𝐚 = ρ I - k J` (§3.1, §6.1), weak solutions, the coarse-grained matrix
(3.9) as a quadratic form, the defect `ℰ₀` and the excess `ℰ` (§3.3), and the change of units
(§6.1).

A coefficient field is the pair `(ρ, k)`. Its transpose `𝐚ᵗ = ρ I + k J` is the pair `(ρ, -k)`. So a
statement for `𝐦 ∈ {𝐚, 𝐚ᵗ}` is a statement for all pairs, together with the fact that defect and
excess of `(ρ, -k)` are those of `(ρ, k)`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### Coefficient fields and solutions -/

/-- The flux `𝐚 p = ρ p - k J p`, §3.1. The flux of the transposed field is `flux ρ (-k) p`. -/
noncomputable def flux (ρ k : Plane → ℝ) (p : Plane → Plane) (x : Plane) : Plane :=
  ρ x • p x - k x • rot (p x)

/-- The standing assumption of §3.3 and §6.1: `ρ > 0`, and `ρ`, `ρ⁻¹`, `k` are bounded in `V`. No
constant in a statement may depend on `M`. -/
structure IsCoeff (V : Set Plane) (ρ k : Plane → ℝ) : Prop where
  aestronglyMeasurable_rho : AEStronglyMeasurable ρ (volume.restrict V)
  aestronglyMeasurable_k : AEStronglyMeasurable k (volume.restrict V)
  bounds : ∃ M : ℝ, 0 < M ∧ ∀ᵐ x ∂volume.restrict V, M⁻¹ ≤ ρ x ∧ ρ x ≤ M ∧ |k x| ≤ M

/-- `u ∈ H¹_loc(U)` with the gradient `p`: `u ∈ H¹` of every square whose closure lies in `U`. -/
def IsH1Loc (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane) : Prop :=
  ∀ (z : Plane) (l : ℝ), closure (openSquare z l) ⊆ U → IsH1 (openSquare z l) u p

/-- A function with the gradient `p` is a weak solution of `-∇·(𝐚∇v) = ∇·g + q` in the open set `U`.
It is read for `p`, `g`, `q` in `L²_loc(U)`. If they are in `L²(U)`, then the equation holds for all
`φ ∈ H¹₀(U)`, by approximation. -/
def IsWeakSol (U : Set Plane) (ρ k : Plane → ℝ) (g : Plane → Plane) (q : Plane → ℝ)
    (p : Plane → Plane) : Prop :=
  ∀ φ, IsTest U φ →
    ∫ x in U, ⟪flux ρ k p x, ∇ φ x⟫ = ∫ x in U, (q x * φ x - ⟪g x, ∇ φ x⟫)

/-- The equation (6.5), §6.1:
`-∇·(𝐚∇f) = c₁ ∇·(f e) + c₂ e·∇f + c₃ f + ∇·g` in `U`, for a function `f` with the gradient `p`. -/
def IsPerturbedSol (U : Set Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (c₁ c₂ c₃ : ℝ)
    (g : Plane → Plane) (f : Plane → ℝ) (p : Plane → Plane) : Prop :=
  IsWeakSol U ρ k (fun x => (c₁ * f x) • e x + g x) (fun x => c₂ * ⟪e x, p x⟫ + c₃ * f x) p

/-- The number `Z = (∫_V ρ |∇v|²)^{1/2}` of §6.3, for a function with the gradient `p`. In two
dimensions it does not depend on the unit of length. -/
noncomputable def energyNorm (V : Set Plane) (ρ : Plane → ℝ) (p : Plane → Plane) : ℝ :=
  √(∫ x in V, ρ x * ‖p x‖ ^ 2)

/-! ### The coarse-grained matrix, the defect and the excess -/

/-- `G ∈ (∇H¹(V))^⊥`, the orthogonal complement in `L²(V; ℝ²)`, §3.3. -/
def IsOrthGradients (V : Set Plane) (G : Plane → Plane) : Prop :=
  MemLp G 2 (volume.restrict V) ∧ ∀ v q, IsH1 V v q → ∫ x in V, ⟪G x, q x⟫ = 0

/-- The values in the minimum (3.9), for `F = p + ∇φ` and `q + G` in place of the paper's `G`. -/
def coarseValues (V : Set Plane) (ρ k : Plane → ℝ) (p q : Plane) : Set ℝ :=
  {m | ∃ φ r G, IsH10 V φ r ∧ IsOrthGradients V G ∧
    m = ⨍ x in V, (ρ x * ‖p + r x‖ ^ 2 + (ρ x)⁻¹ * ‖q + G x + k x • rot (p + r x)‖ ^ 2)}

/-- The quadratic form `(p, q) · 𝐀(V; 𝐚) (p, q)` of the coarse-grained matrix (3.9), §3.3. The
values are nonnegative, and `φ = 0`, `G = 0` give one, so the infimum is not a junk value. That it
is attained, and that it is a quadratic form, are theorems (`IsCoeff V ρ k`). -/
noncomputable def coarseForm (V : Set Plane) (ρ k : Plane → ℝ) (p q : Plane) : ℝ :=
  sInf (coarseValues V ρ k p q)

/-- The defect `ℰ₀(V; 𝐚, σ)`, §3.3: the maximum of `((p, q) · 𝐀(V; 𝐚) (p, q) - 2)^{1/2}` over
`p = σ^{-1/2} e`, `q = ± σ^{1/2} e`, `|e| = 1`. It is finite if `IsCoeff V ρ k`. -/
noncomputable def defect (V : Set Plane) (ρ k : Plane → ℝ) (σ : ℝ) : ℝ≥0∞ :=
  ⨆ (e : Plane) (_ : ‖e‖ = 1) (t : ℝ) (_ : t = 1 ∨ t = -1),
    ENNReal.ofReal √(coarseForm V ρ k ((√σ)⁻¹ • e) ((t * √σ) • e) - 2)

/-- The excess `ℰ(□; 𝐚, σ)` of the square with centre `z` and side `l`, §3.3: the supremum over
`i` of `3^{-i/96}` times the largest defect of the `9^i` cells of generation `i`. -/
noncomputable def excess (z : Plane) (l : ℝ) (ρ k : Plane → ℝ) (σ : ℝ) : ℝ≥0∞ :=
  ⨆ (i : ℕ) (K : Fin 2 → Fin (3 ^ i)),
    ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 96)) * defect (cell z l i K) ρ k σ

/-! ### Units -/

/-- The field `f` in units of the length `S`, with the origin at `z`: `x ↦ f (z + S x)`, §6.1.
In these units `ρ`, `k` are `rescale z S ρ`, `rescale z S k`. A field which has the dimension of a
derivative, such as a gradient, the residual or the drift, is `rescale z S (S • e)`. -/
def rescale {E : Type*} (z : Plane) (S : ℝ) (f : Plane → E) (x : Plane) : E := f (z + S • x)

end PlanarDrift
