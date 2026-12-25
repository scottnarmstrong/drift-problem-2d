module

public import PlanarDrift.Defs.FlowThree

/-! For `Flow.BlocksMixed.Stmt` (§7.6): the finite combinatorics of the divisions into blocks. A
division which is not consecutive has at least two bonds between two blocks, and at least three
bonds between three blocks; the bonds are counted for every pair of blocks. -/

public section

namespace PlanarDrift.FlowMixed

/-- The number of bonds between the blocks `k` and `l`. -/
@[expose] def bondCount {m n : ℕ} (c : Fin (m + 1) → Fin n) (k l : Fin n) : ℕ :=
  ∑ j : Fin m, if (c j.castSucc = k ∧ c j.succ = l) ∨ (c j.castSucc = l ∧ c j.succ = k)
    then 1 else 0

/-- A pair and a triple: two bonds if the last correction is in the first block, else three. -/
theorem five_cases : ∀ c : Fin 5 → Fin 2, IsFiveBlocks c → ¬IsConsecutive c →
    (c (Fin.last 4) = 0 ∧ 2 ≤ bondCount c 0 1) ∨ (c (Fin.last 4) = 1 ∧ 3 ≤ bondCount c 0 1) := by
  unfold IsFiveBlocks IsConsecutive Monotone bondCount
  decide +kernel

/-- Three pairs: the graph of the bonds between the blocks is connected, and it contains a cycle
if the last correction is not in the first block. -/
theorem six_cases : ∀ c : Fin 6 → Fin 3, IsSixBlocks c → ¬IsConsecutive c →
    (c (Fin.last 5) = 0 ∧ 1 ≤ bondCount c 0 1 ∧ (1 ≤ bondCount c 0 2 ∨ 1 ≤ bondCount c 1 2)) ∨
    (c (Fin.last 5) = 1 ∧ 1 ≤ bondCount c 0 1 ∧ (2 ≤ bondCount c 0 2 ∨ 2 ≤ bondCount c 1 2 ∨
      (1 ≤ bondCount c 0 2 ∧ 1 ≤ bondCount c 1 2))) ∨
    (c (Fin.last 5) = 2 ∧ ((1 ≤ bondCount c 0 2 ∧ (2 ≤ bondCount c 0 1 ∨ 2 ≤ bondCount c 1 2 ∨
      (1 ≤ bondCount c 0 1 ∧ 1 ≤ bondCount c 1 2))) ∨
      (3 ≤ bondCount c 0 1 ∧ 1 ≤ bondCount c 1 2) ∨
      (1 ≤ bondCount c 0 1 ∧ 3 ≤ bondCount c 1 2))) := by
  unfold IsSixBlocks IsConsecutive Monotone bondCount
  decide +kernel

/-- The blocks have at most three elements. -/
theorem five_card : ∀ c : Fin 5 → Fin 2, IsFiveBlocks c →
    ∀ k, 0 < Fintype.card {j // c j = k} ∧ Fintype.card {j // c j = k} ≤ 3 := by
  unfold IsFiveBlocks
  decide +kernel

theorem six_card (c : Fin 6 → Fin 3) (h : IsSixBlocks c) (k : Fin 3) :
    0 < Fintype.card {j // c j = k} ∧ Fintype.card {j // c j = k} ≤ 3 := by
  rw [h.2.1 k]; omega

/-- A first point for every block. -/
theorem exists_rep {m n : ℕ} (c : Fin (m + 1) → Fin (n + 1)) (h0 : c 0 = 0)
    (h : ∀ k, 0 < Fintype.card {j // c j = k}) :
    ∃ r : Fin (n + 1) → Fin (m + 1), r 0 = 0 ∧ ∀ k, c (r k) = k := by
  have h1 : ∀ k, ∃ j, c j = k := fun k => by
    obtain ⟨j⟩ := Fintype.card_pos_iff.1 (h k)
    exact ⟨j.1, j.2⟩
  choose r hr using h1
  refine ⟨Function.update r 0 0, by simp, fun k => ?_⟩
  by_cases hk : k = 0
  · subst hk; simpa using h0
  · simpa [hk] using hr k

/-- If no point of a block with at most three points is far from all others of the block, then the
points have distances at most `2ℓ`. -/
theorem close_of_noIsolated {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {c : ι → κ}
    {ℓ : ℕ} {z : ι → Fin 2 → ℤ} (hcard : ∀ k, Fintype.card {j // c j = k} ≤ 3)
    (h : ∀ i, ∃ j ≠ i, c j = c i ∧ ‖z i - z j‖ ≤ ℓ) {i j : ι} (hij : c i = c j) :
    ‖z i - z j‖ ≤ 2 * ℓ := by
  by_contra hd
  push Not at hd
  obtain ⟨k, k1, k2, k3⟩ := h i
  obtain ⟨l, l1, l2, l3⟩ := h j
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have a1 : i ≠ j := by rintro rfl; rw [sub_self, norm_zero] at hd; linarith
  have a2 : k ≠ j := by rintro rfl; linarith
  have a3 : l ≠ i := by rintro rfl; rw [norm_sub_rev] at l3; linarith
  have a4 : k ≠ l := by
    rintro rfl
    have := norm_sub_le_norm_sub_add_norm_sub (z i) (z k) (z j)
    rw [norm_sub_rev (z k)] at this
    linarith
  have h1 : ({i, j, k, l} : Finset ι).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair a4]
    · simp [a2.symm, l1.symm]
    · simp [a1, k1.symm, a3.symm]
  have h2 : ({i, j, k, l} : Finset ι) ⊆ Finset.univ.filter fun x => c x = c i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [*]
  have h3 := Finset.card_le_card h2
  have h4 := hcard (c i)
  rw [Fintype.card_subtype] at h4
  omega

end PlanarDrift.FlowMixed
