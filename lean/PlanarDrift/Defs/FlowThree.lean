module

public import PlanarDrift.Defs.FlowChain
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Section 7, the objects of the expansion of the diffusivity to the next order (of the paper,
§7.6): the combination `𝒟` of three lengths, the contribution of the mean correction,
and the division of a chain into blocks. As always in this section `θ = K⁻²`, `γ = 1-θ`, and the
derivative `K∂_K` is replaced by the difference between two lengths `K ≤ K' ≤ 2K` (difference V2).
-/

@[expose] public section

open MeasureTheory

namespace PlanarDrift

/-- The combination `𝒟f(t) = f(t) - f(t/2)/2 + f(t/4)/16` of (7.21), §7.6. It vanishes
for `t⁻²` and `t⁻² log t`, and it multiplies constants by `9/16`. -/
noncomputable def three {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E) (t : ℝ) : E :=
  f t - (1 / 2 : ℝ) • f (t / 2) + (1 / 16 : ℝ) • f (t / 4)

/-- Two lengths `K ≤ K' ≤ 2K` with `K ≥ 4`, and the free bonds `R k` for all lengths `k ≥ 1`. The
combination `three` at `K` and `K'` uses the lengths `K/4, …, K'`, which are all in the range. -/
structure IsThreeLengths (L : ℕ) (g σ K K' : ℝ) (ℓ : ℕ) (A : ℝ)
    (R : ℝ → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) : Prop where
  range : IsRange L g σ K ℓ A
  range' : IsRange L g σ K' ℓ A
  four_le : 4 ≤ K
  le : K ≤ K'
  le_two : K' ≤ 2 * K
  free : ∀ k : ℝ, 1 ≤ k → IsFreeBond σ k ℓ (R k)

/-- The contribution of the mean correction `T` to `4(ã - σ)`, the number `Δϑ(0)` of the paper; see
`Flow.Moment.Stmt`. Here `R` is the free bond at the length `K`. -/
noncomputable def meanMoment {ℓ : ℕ} (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) : ℝ :=
  meanFunctional K (meanBond (1 - (K ^ 2)⁻¹) R T) (T (LocalSpace.sq ℓ)) -
    2 * ∑ i, momentFunctional K (meanBond (1 - (K ^ 2)⁻¹) R T) i (T (LocalSpace.coord ℓ i))

/-- The contribution to `diffusivityTerm` of a division of the `m+1` corrections of a chain into
blocks, §7.6: the drifts `b k` of the blocks `k : κ` are independent copies, and the correction
number `j` belongs to the block `c j`. This is the expectation `𝔼'`. In the range of Section 7 the
expectations exist and the sum converges absolutely: `Flow.BlocksSummable.Stmt`. -/
noncomputable def diffusivityBlocks {ℓ : ℕ} {κ : Type*} [Fintype κ] (μ : Measure Drift) (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) {m : ℕ} (c : Fin (m + 1) → κ) : ℝ :=
  ∑' p : Fin m → Fin 2 → ℤ, ∫ b : κ → Drift, secondMoment K R (∫ d, D d ∂μ)
    (chainAt (fun j => centredAt μ D (b (c j))) (fun _ => R)
      (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))
    ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) ∂(Measure.pi fun _ => μ)

/-- The divisions of five corrections into a pair and a triple, §7.6; the first correction is in
the block `0`. -/
def IsFiveBlocks (c : Fin 5 → Fin 2) : Prop :=
  c 0 = 0 ∧ ∀ k, 2 ≤ Fintype.card {j // c j = k}

/-- The divisions of six corrections into three pairs, §7.6, with the blocks numbered in the order
of their first elements. -/
def IsSixBlocks (c : Fin 6 → Fin 3) : Prop :=
  c 0 = 0 ∧ (∀ k, Fintype.card {j // c j = k} = 2) ∧ ∃ i, c i = 1 ∧ ∀ j, c j = 2 → i < j

/-- The corrections of every block are consecutive, §7.6: `AABBB`, `AAABB`, `AABBCC`. -/
def IsConsecutive {m n : ℕ} (c : Fin (m + 1) → Fin n) : Prop := Monotone c

end PlanarDrift
