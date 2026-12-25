module

public import PlanarDrift.Defs.Sobolev
public import Mathlib.MeasureTheory.Integral.Average

/-! Background, node `b.h1`: calculus in `H¹(U)` and `H¹₀(U)` for the pairs of a function and its
gradient (`IsH1`, `IsH10` of `PlanarDrift.Defs.Sobolev`). The paper uses these facts without a
proof, for example at §6.1, §8.3. Both members of a pair are determined almost
everywhere in `U` only, and nothing is said about their values outside `U`.

The statements marked "port" are those of an earlier project
(`Statements/Background/PDE/Spaces.lean`,
proofs in `Proofs/PDE/Spaces/`), which has the same definitions. The algebra of the two spaces
(sums, multiples, congruence almost everywhere, limits in `L²`;
`Proofs/PDE/Spaces/{Test,Basic}.lean` there) is ported with them and has no statement of its own.
Every hypothesis on integrability is contained in `IsH1` or written out; no integral below is that
of a function which is not integrable. -/

@[expose] public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift

/-- `b.h1`. The weak gradient is unique. Port of `WeakGradUnique`. -/
def Bg.WeakGradUnique.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u : Plane → ℝ) (p q : Plane → Plane),
    IsH1 U u p → IsH1 U u q → p =ᵐ[volume.restrict U] q

/-- `b.h1`. Restriction to a smaller open set. Port of `H1Restrict`. -/
def Bg.H1Restrict.Stmt : Prop :=
  ∀ (U V : Set Plane), IsOpen V → V ⊆ U → ∀ (u : Plane → ℝ) (p : Plane → Plane),
    IsH1 U u p → IsH1 V u p

/-- `b.h1`. To be in `H¹(U)` is a local property, apart from the integrability in `U`. It serves to
glue functions which are given on overlapping open sets (Proposition 8.13, Step 2). Proof: a
partition of
unity on the support of the test function. -/
def Bg.H1Local.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u : Plane → ℝ) (p : Plane → Plane),
    MemLp u 2 (volume.restrict U) → MemLp p 2 (volume.restrict U) →
    (∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ IsH1 V u p) → IsH1 U u p

/-- `b.h1`. A function of class `C¹` in `U` is in `H¹(U)` if it and its gradient are square
integrable; then the weak gradient is the classical one. -/
def Bg.H1OfContDiff.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ u : Plane → ℝ, ContDiffOn ℝ 1 u U →
    MemLp u 2 (volume.restrict U) → MemLp (∇ u) 2 (volume.restrict U) → IsH1 U u (∇ u)

/-- `b.h1`. Extension by zero. Port of `H10Extend`. -/
def Bg.H10Extend.Stmt : Prop :=
  ∀ (U V : Set Plane), IsOpen U → IsOpen V → U ⊆ V → ∀ (w : Plane → ℝ) (r : Plane → Plane),
    IsH10 U w r → IsH10 V (U.indicator w) (U.indicator r)

/-- `b.h1`. Multiplication by a test function maps `H¹(U)` into `H¹₀(U)`. Port of `H1Cutoff`. -/
def Bg.H1Cutoff.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u : Plane → ℝ) (p : Plane → Plane) (χ : Plane → ℝ),
    IsH1 U u p → IsTest U χ →
      IsH10 U (fun x => χ x * u x) (fun x => χ x • p x + u x • ∇ χ x)

/-- `b.h1`. A function in `H¹(U)` which vanishes outside a compact subset of `U` is in `H¹₀(U)`.
Port of `IsH1.isH10_of_compact` (`Proofs/PDE/Spaces/Cutoff.lean`), there with `p = 0` outside `K`,
which holds almost everywhere by `Bg.WeakGradUnique` in `U \ K`. -/
def Bg.H10OfCompact.Stmt : Prop :=
  ∀ (U K : Set Plane), IsOpen U → IsCompact K → K ⊆ U → ∀ (w : Plane → ℝ) (r : Plane → Plane),
    IsH1 U w r → (∀ x ∉ K, w x = 0) → IsH10 U w r

/-- `b.h1`. A function in `H¹(U)` which is continuous on the closure of the bounded open set `U` and
vanishes on the boundary is in `H¹₀(U)`; no regularity of `U` is needed. Proof: `(u - ε)₊` vanishes
outside a compact subset of `U`. -/
def Bg.H10OfContinuous.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → Bornology.IsBounded U → ∀ (u : Plane → ℝ) (p : Plane → Plane),
    IsH1 U u p → ContinuousOn u (closure U) → (∀ x ∈ frontier U, u x = 0) → IsH10 U u p

/-- `b.h1`. The positive part, in `H¹(U)` and in `H¹₀(U)`. Port of `PositivePart`. Minima, maxima
and truncations of functions follow by sums. -/
def Bg.PositivePart.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u : Plane → ℝ) (p : Plane → Plane),
    (IsH1 U u p → IsH1 U (fun x => max (u x) 0) ({x | 0 < u x}.indicator p)) ∧
    (IsH10 U u p → IsH10 U (fun x => max (u x) 0) ({x | 0 < u x}.indicator p))

/-- `b.h1`. A function in `H¹(U)` between zero and a function in `H¹₀(U)` is in `H¹₀(U)`. It
replaces the continuity up to the boundary at §8.4, and enters the weak maximum
principle. Proof: `min (a, φₙ⁺)` with test functions `φₙ → b`. -/
def Bg.H10Sandwich.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (a b : Plane → ℝ) (p q : Plane → Plane),
    IsH1 U a p → IsH10 U b q → (∀ᵐ x ∂volume.restrict U, 0 ≤ a x ∧ a x ≤ b x) → IsH10 U a p

/-- `b.h1`. The chain rule. (i) For a function `F` of class `C¹` with a bounded derivative; (ii) for
`u ≥ c` it suffices that `F` is such a function on `[c, ∞)`, as in `log (u + ε)`, `1 / u` and `u ^
θ`. In a set of finite measure the hypothesis on `F ∘ u` holds always. -/
def Bg.H1Chain.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH1 U u p →
    ∀ (F F' : ℝ → ℝ) (M : ℝ), MemLp (fun x => F (u x)) 2 (volume.restrict U) →
    ((∀ t, HasDerivAt F (F' t) t ∧ |F' t| ≤ M) → Continuous F' →
      IsH1 U (fun x => F (u x)) (fun x => F' (u x) • p x)) ∧
    ∀ c : ℝ, (∀ t ∈ Ici c, HasDerivAt F (F' t) t ∧ |F' t| ≤ M) → ContinuousOn F' (Ici c) →
      (∀ᵐ x ∂volume.restrict U, c ≤ u x) →
      IsH1 U (fun x => F (u x)) (fun x => F' (u x) • p x)

/-- `b.h1`. Similarities `y ↦ z + s O y`: dilations, translations and the symmetries of (P3), for
`H¹` and `H¹₀`. Extends `IsH1.comp_affine` of an earlier project,
which has `O = 1`. -/
def Bg.H1Affine.Stmt : Prop :=
  ∀ (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) (s : ℝ), 0 < s → ∀ (U : Set Plane), IsOpen U →
    ∀ (u : Plane → ℝ) (p : Plane → Plane),
    (IsH1 U u p → IsH1 ((fun y => z + s • O y) ⁻¹' U) (fun y => u (z + s • O y))
      (fun y => s • O.symm (p (z + s • O y)))) ∧
    (IsH10 U u p → IsH10 ((fun y => z + s • O y) ⁻¹' U) (fun y => u (z + s • O y))
      (fun y => s • O.symm (p (z + s • O y))))

/-- `b.h1`. The Poincaré inequalities, for `H¹₀` of an open subset of a square and for the
difference to the mean in a square. `C` is absolute. Port of `Poincare`, which has `U` equal to the
square; the first part follows from it by extension by zero. -/
def Bg.Poincare.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (u : Plane → ℝ) (p : Plane → Plane),
    (∀ U : Set Plane, IsOpen U → U ⊆ openSquare z l → IsH10 U u p →
      ∫ x in U, u x ^ 2 ≤ C * l ^ 2 * ∫ x in U, ‖p x‖ ^ 2) ∧
    (IsH1 (openSquare z l) u p →
      ∫ x in openSquare z l, (u x - ⨍ y in openSquare z l, u y) ^ 2 ≤
        C * l ^ 2 * ∫ x in openSquare z l, ‖p x‖ ^ 2)

/-- `b.h1`. A field in `L²` of a square which is weakly curl free is the gradient of a function in
`H¹`. With `Bg.ConstantSkew` it says that the gradients form a closed subspace, the orthogonal
complement of `(∇H¹)^⊥` ("Hence it is a gradient", §6.2). For a field `F` without divergence apply
it to `rot F`: then `F = J∇v`. Proof: mollification, `CurlFreePotential` of an earlier project for
smooth fields (`Proofs/PDE/Smooth/`), and Poincaré's inequality. -/
def Bg.WeakPotential.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ F : Plane → Plane,
    MemLp F 2 (volume.restrict (openSquare z l)) →
    (∀ φ, IsTest (openSquare z l) φ → ∫ x in openSquare z l, ⟪F x, rot (∇ φ x)⟫ = 0) →
    ∃ u, IsH1 (openSquare z l) u F

/-- `b.h1`. The increments of a function in `H¹₀(U)`, extended by zero, with the constant one. -/
def Bg.H10Increment.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (w : Plane → ℝ) (r : Plane → Plane), IsH10 U w r →
    ∀ h : Plane, ∫ x, (U.indicator w (x - h) - U.indicator w x) ^ 2 ≤
      ‖h‖ ^ 2 * ∫ x in U, ‖r x‖ ^ 2

/-- `b.h1`. The gradient of a function in `H¹₀` has mean zero. Port of `H10MeanGrad`. -/
def Bg.H10MeanGrad.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → Bornology.IsBounded U → ∀ (w : Plane → ℝ) (r : Plane → Plane),
    IsH10 U w r → ∫ x in U, r x = 0

/-- `b.h1`, `b.h1.products`. The field `J∇u` has no divergence, tested in `H¹₀`: "`∇·(J∇u) = 0`",
§3.1, §12.3. Port of `ConstantSkew`. -/
def Bg.ConstantSkew.Stmt : Prop :=
  ∀ (U : Set Plane), IsOpen U → ∀ (u w : Plane → ℝ) (p r : Plane → Plane),
    IsH1 U u p → IsH10 U w r → ∫ x in U, ⟪rot (p x), r x⟫ = 0

end PlanarDrift
