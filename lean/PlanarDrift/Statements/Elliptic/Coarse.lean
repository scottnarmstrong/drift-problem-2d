module

public import PlanarDrift.Defs.Excess

/-! The coarse-grained matrix (3.9), pairs of solutions, the inequality (3.11) and the
excess of a square: Subsections 3.3 and 6.2, §§3.2–3.3 and §6.2. The fields are `𝐚 = (ρ, k)`; a
statement for `𝐚ᵗ` is that for `(ρ, -k)`, and `Coarse.defect_neg`, `Coarse.excess_neg` (proved) say
that defect and excess are the same. `σ > 0` is arbitrary here.

All integrals are those of integrable functions: the gradients are in `L²`, and `ρ`, `ρ⁻¹`, `k` are
bounded by `IsCoeff`. No constant depends on these bounds. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-! ### The minimum (3.9) -/

/-- `u.CG.min`, §3.3 ("the minimum") and §6.2: the infimum in (3.9) is attained, and the
minimizer satisfies the two variational equations. Here `F = p + r` with `r = ∇φ`, and `q + G` is
the field `G` of the paper. By the equations the minimizer depends linearly on `(p, q)`.

Proof: projection in the Hilbert space of the pairs `(F, G)` onto the sum of `∇H¹₀(V)`, which is
closed by `Bg.Poincare`, and `(∇H¹(V))^⊥`, with the norm of the integrand; it is equivalent to that
of `L²` by `IsCoeff`. -/
def CG.Minimizers.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ) (ρ k : Plane → ℝ), 0 < l → IsCoeff (openSquare z l) ρ k → ∀ p q : Plane,
    ∃ φ r G, IsH10 (openSquare z l) φ r ∧ IsOrthGradients (openSquare z l) G ∧
      coarseForm (openSquare z l) ρ k p q = ⨍ x in openSquare z l,
        (ρ x * ‖p + r x‖ ^ 2 + (ρ x)⁻¹ * ‖q + G x + k x • rot (p + r x)‖ ^ 2) ∧
      (∀ w t, IsH10 (openSquare z l) w t → ∫ x in openSquare z l,
        (ρ x * ⟪p + r x, t x⟫ + (ρ x)⁻¹ * k x * ⟪q + G x + k x • rot (p + r x), rot (t x)⟫) = 0) ∧
      ∀ H, IsOrthGradients (openSquare z l) H →
        ∫ x in openSquare z l, (ρ x)⁻¹ * ⟪q + G x + k x • rot (p + r x), H x⟫ = 0

/-- `u.CG.min`: the coarse-grained matrix is a symmetric matrix (§3.3), that is, `coarseForm` is the
quadratic form of a symmetric bilinear form on `ℝ² × ℝ²`. From `CG.Minimizers`. -/
def CG.Quadratic.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ) (ρ k : Plane → ℝ), 0 < l → IsCoeff (openSquare z l) ρ k →
    ∃ B : Plane × Plane →ₗ[ℝ] Plane × Plane →ₗ[ℝ] ℝ, (∀ v w, B v w = B w v) ∧
      ∀ p q, coarseForm (openSquare z l) ρ k p q = B (p, q) (p, q)

/-- (3.10), §3.3: the two forms of the integrand for admissible `F = p + r` and `q + G`,
after integration, and the lower bound of the form. The pointwise identity is algebra with
`⟪rot x, x⟫ = 0`; the average of `F · (q + G)` is `p · q`, by the definition of `(∇H¹)^⊥` and
because `⨍ r = 0` (`Bg.H10MeanGrad`). -/
def CG.Square.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ) (ρ k : Plane → ℝ), 0 < l → IsCoeff (openSquare z l) ρ k → ∀ p q : Plane,
    (∀ φ r G, IsH10 (openSquare z l) φ r → IsOrthGradients (openSquare z l) G →
      (⨍ x in openSquare z l,
        (ρ x * ‖p + r x‖ ^ 2 + (ρ x)⁻¹ * ‖q + G x + k x • rot (p + r x)‖ ^ 2) =
        (⨍ x in openSquare z l, (ρ x)⁻¹ * ‖q + G x - flux ρ k (fun y => p + r y) x‖ ^ 2) +
          2 * ⟪p, q⟫) ∧
      ⨍ x in openSquare z l,
        (ρ x * ‖p + r x‖ ^ 2 + (ρ x)⁻¹ * ‖q + G x + k x • rot (p + r x)‖ ^ 2) =
        (⨍ x in openSquare z l, (ρ x)⁻¹ * ‖q + G x + flux ρ (-k) (fun y => p + r y) x‖ ^ 2) -
          2 * ⟪p, q⟫) ∧
    2 * |⟪p, q⟫| ≤ coarseForm (openSquare z l) ρ k p q

/-- `u.CG.subadditive`, §3.3: the coarse-grained matrix of a square is at most the average of those
of the parts of a partition into finitely many squares. Proof: competitors in the parts, glued
together, are admissible: extension by zero for `H¹₀`, restriction of gradients for `(∇H¹)^⊥`. -/
def CG.Subadditive.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ) (ρ k : Plane → ℝ), 0 < l → IsCoeff (openSquare z l) ρ k →
    ∀ (ι : Type) [Fintype ι] (y : ι → Plane) (t : ι → ℝ), (∀ i, 0 < t i) →
    (∀ i, openSquare (y i) (t i) ⊆ openSquare z l) →
    Pairwise (fun i j => Disjoint (openSquare (y i) (t i)) (openSquare (y j) (t j))) →
    volume (openSquare z l \ ⋃ i, openSquare (y i) (t i)) = 0 → ∀ p q : Plane,
    coarseForm (openSquare z l) ρ k p q ≤
      ∑ i, (t i / l) ^ 2 * coarseForm (openSquare (y i) (t i)) ρ k p q

/-- The defect and the excess of a field with `ρ`, `ρ⁻¹`, `k` bounded are finite (used without a
word, §3.3). From the constant competitors, `Coarse.coarseForm_le`. The bound is qualitative. -/
def CG.ExcessFinite.Stmt : Prop :=
  ∀ (z : Plane) (l σ : ℝ) (ρ k : Plane → ℝ), 0 < l → 0 < σ → IsCoeff (openSquare z l) ρ k →
    defect (openSquare z l) ρ k σ ≠ ∞ ∧ excess z l ρ k σ ≠ ∞

/-! ### Pairs of solutions: Lemma 6.1 -/

/-- Lemma 6.1, §6.2, existence, proof §6.2, with `IsPair` of `Defs/Excess.lean`. In
terms of the paper this is the pair for `𝐦 = 𝐚ᵗ = (ρ, -k)`; so for `𝐦 = (ρ, k)` take the pair of
`(ρ, -k)`. That the gradients are linear in `p` follows from their uniqueness, which no proof uses.

Proof: the variational equations of `CG.Minimizers` for the data `(p, σp)`, and
`(∇H¹(V))^{⊥⊥} = ∇H¹(V)` by `Bg.WeakPotential`. -/
def TK.PairExists.Stmt : Prop :=
  ∀ (z : Plane) (l σ : ℝ) (ρ k : Plane → ℝ), 0 < l → 0 < σ → IsCoeff (openSquare z l) ρ k →
    ∀ p : Plane, ∃ u w φ Du Dw Dφ, IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ

/-- Lemma 6.1, the identities (6.7) and (6.8) for every `v ∈ H¹(V)`
with the gradient `q`, the relation of the energies, and (6.11), §6.2, all for
`𝐦 = (ρ, -k)`. The last line is (6.11) with the defect; `defect ^ 2` is the maximum of the
form over the directions of `p`, by homogeneity.

Proof: the three pointwise identities of §6.2; `G - σp` is orthogonal to all gradients. For
the form: `(F, G) = (Du + Dw, flux ρ k Du - flux ρ (-k) Dw)` is the minimizer for `(p, σp)`, as the
functional is convex, and `CG.Square` gives its value `⨍ ρ⁻¹|2ρ Dw|² + 2σ|p|²`. -/
def TK.PairIdentities.Stmt : Prop :=
  ∀ (z : Plane) (l σ : ℝ) (ρ k : Plane → ℝ), 0 < l → 0 < σ → IsCoeff (openSquare z l) ρ k →
    ∀ p u w φ Du Dw Dφ, IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ →
    (∀ v q, IsH1 (openSquare z l) v q →
      ⟪p, ⨍ x in openSquare z l, (flux ρ (-k) q x - σ • q x)⟫ =
        2 * (⨍ x in openSquare z l, ρ x * ⟪q x, Dw x⟫) -
          ⨍ x in openSquare z l, ⟪flux ρ (-k) q x, Dφ x⟫ ∧
      ⟪p, ⨍ x in openSquare z l, (flux ρ k q x + σ • q x)⟫ =
        2 * (⨍ x in openSquare z l, ρ x * ⟪q x, Du x⟫) -
          ⨍ x in openSquare z l, ⟪flux ρ k q x, Dφ x⟫) ∧
    ⨍ x in openSquare z l, ρ x * ‖Du x‖ ^ 2 =
      σ * ‖p‖ ^ 2 + ⨍ x in openSquare z l, ρ x * ‖Dw x‖ ^ 2 ∧
    4 * ⨍ x in openSquare z l, ρ x * ‖Dw x‖ ^ 2 =
      coarseForm (openSquare z l) ρ k p (σ • p) - 2 * σ * ‖p‖ ^ 2 ∧
    ENNReal.ofReal (4 * ⨍ x in openSquare z l, ρ x * ‖Dw x‖ ^ 2) ≤
      ENNReal.ofReal (σ * ‖p‖ ^ 2) * defect (openSquare z l) ρ k σ ^ 2

/-! ### The excess of a square: Lemma 6.2 -/

/-- (3.11) and Lemma 6.2 (i), the inequality, §3.3 and §6.2: for a solution
the averages of flux and gradient are related by the defect and the energy. Proof of the paper:
§3.3, or `TK.PairIdentities` for `(ρ, -k)` with `v` a solution, so that the last integral
vanishes. -/
def TK.FluxGradient.Stmt : Prop :=
  ∀ (z : Plane) (l σ : ℝ) (ρ k : Plane → ℝ), 0 < l → 0 < σ → IsCoeff (openSquare z l) ρ k →
    ∀ v p, IsH1 (openSquare z l) v p → IsWeakSol (openSquare z l) ρ k 0 0 p →
    ‖⨍ x in openSquare z l, (flux ρ k p x - σ • p x)‖ₑ ≤
      ENNReal.ofReal √σ * defect (openSquare z l) ρ k σ *
        ENNReal.ofReal (avgEnergy (openSquare z l) ρ p)

/-- Lemma 6.2 (i), "no smaller constant works for both choices", §6.2, proof §6.2. Proof:
take the pair of `(ρ, ∓k)` for a vector `p` for which the defect is attained, or almost attained,
and `v = w` in (6.7). -/
def TK.DefectSharp.Stmt : Prop :=
  ∀ (z : Plane) (l σ B : ℝ) (ρ k : Plane → ℝ), 0 < l → 0 < σ → IsCoeff (openSquare z l) ρ k →
    0 ≤ B →
    (∀ k', k' = k ∨ k' = -k → ∀ v p, IsH1 (openSquare z l) v p →
      IsWeakSol (openSquare z l) ρ k' 0 0 p →
      ‖⨍ x in openSquare z l, (flux ρ k' p x - σ • p x)‖ ≤ B * avgEnergy (openSquare z l) ρ p) →
    defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal (B / √σ)

/-- Lemma 6.2 (ii), §6.2, proof §6.2: the squares of the defects are subadditive for a
partition into countably many squares, up to a null set. From `TK.FluxGradient` in the parts and
`TK.DefectSharp`. -/
def TK.SquaresSum.Stmt : Prop :=
  ∀ (z : Plane) (l σ : ℝ) (ρ k : Plane → ℝ), 0 < l → 0 < σ → IsCoeff (openSquare z l) ρ k →
    ∀ (ι : Type) [Countable ι] (y : ι → Plane) (t : ι → ℝ), (∀ i, 0 < t i) →
    (∀ i, openSquare (y i) (t i) ⊆ openSquare z l) →
    Pairwise (fun i j => Disjoint (openSquare (y i) (t i)) (openSquare (y j) (t j))) →
    volume (openSquare z l \ ⋃ i, openSquare (y i) (t i)) = 0 →
    defect (openSquare z l) ρ k σ ^ 2 ≤
      ∑' i, ENNReal.ofReal ((t i / l) ^ 2) * defect (openSquare (y i) (t i)) ρ k σ ^ 2

/-- Lemma 6.2 (iii), §6.2, proof §§6.2–6.3: a square `V` of side `l` which is covered by
finitely many disjoint squares of side `r` with excess at most `δ`. The fields are bounded in `V`;
the squares of the cover may be larger. `C` is universal. For one square `I ⊇ V` it is the loss of a
small power for a small square, `ℰ(V) ≤ C δ (r/l)^{1/96}`. From `TK.SquaresSum`. -/
def TK.SquaresCover.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l r σ δ : ℝ) (ρ k : Plane → ℝ) (I : Finset Plane), 0 < l →
    0 < r → 0 < σ → IsCoeff (openSquare z l) ρ k →
    (∀ y ∈ I, ∀ y' ∈ I, y ≠ y' → Disjoint (openSquare y r) (openSquare y' r)) →
    volume (openSquare z l \ ⋃ y ∈ I, openSquare y r) = 0 →
    (∀ y ∈ I, excess y r ρ k σ ≤ ENNReal.ofReal δ) →
    excess z l ρ k σ ≤ ENNReal.ofReal (C * δ * max 1 (r / l) ^ (1 / 96 : ℝ))

/-- (3.12), §3.3, proof §6.3: for a solution of the homogeneous equation the flux is
close to `σ` times the gradient in the norm of order `-1/10`. From `TK.FluxGradient` in all cells
and `TK.Averages`; the series is `∑ 3^{-i/10+i/96}`. -/
def TK.WeakNorm.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ : ℝ) (ρ k : Plane → ℝ), 0 < l → 0 < σ →
    IsCoeff (openSquare z l) ρ k → ∀ v p, IsH1 (openSquare z l) v p →
    IsWeakSol (openSquare z l) ρ k 0 0 p →
    ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => flux ρ k p x - σ • p x) ≤
      ENNReal.ofReal (C * √σ) * excess z l ρ k σ *
        ENNReal.ofReal (energyNorm (openSquare z l) ρ p)

end PlanarDrift
