module

public import PlanarDrift.Proofs.Flow.SixBlocks.Few

/-! For `Flow.FiveBlocks.Stmt` and `Flow.SixBlocks.Stmt` (§7.6), the combinatorics: two different
divisions into blocks are separated by a point which is alone, and a configuration without an
isolated point has few clusters, or its clusters give a division into blocks. -/

public section

open Set

namespace PlanarDrift.FlowClusters

/-- If every point has a partner in both divisions and the blocks of `c` have at most three points,
then the division `c₀` is constant on the blocks of `c`. -/
theorem const_of_partner {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {c : ι → κ} {c₀ : ι → κ'} (h3 : ∀ k, Fintype.card {j // c j = k} ≤ 3)
    (hs : ∀ i, ∃ j ≠ i, c j = c i ∧ c₀ j = c₀ i) {i i' : ι} (h : c i = c i') : c₀ i = c₀ i' := by
  by_contra hne
  obtain ⟨j, hj, hj1, hj2⟩ := hs i
  obtain ⟨j', hj', hj1', hj2'⟩ := hs i'
  have n1 : i ≠ i' := fun e => hne (by rw [e])
  have n2 : i ≠ j' := fun e => hne (by rw [e, hj2'])
  have n3 : j ≠ i' := fun e => hne (by rw [← e, hj2])
  have n4 : j ≠ j' := fun e => hne (by rw [← hj2, e, hj2'])
  have h4 : ({i, j, i', j'} : Finset ι).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hj.symm, n1, n2]),
      Finset.card_insert_of_notMem (by simp [n3, n4]), Finset.card_pair hj'.symm]
  have h5 : ({i, j, i', j'} : Finset ι) ⊆ Finset.univ.filter fun s => c s = c i := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rw [Finset.mem_filter]
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨Finset.mem_univ _, rfl⟩
    · exact ⟨Finset.mem_univ _, hj1⟩
    · exact ⟨Finset.mem_univ _, h.symm⟩
    · exact ⟨Finset.mem_univ _, hj1'.trans h.symm⟩
  have h6 := Finset.card_le_card h5
  have h7 := h3 (c i)
  rw [Fintype.card_subtype] at h7
  omega

/-- The numbers of points of the blocks. -/
theorem sum_blocks {N n : ℕ} (c : Fin N → Fin n) : ∑ k, Fintype.card {j // c j = k} = N := by
  have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact (Finset.sum_congr rfl fun k _ => Fintype.card_subtype _).trans h.symm

theorem exists_block {N n k : ℕ} {c : Fin N → Fin n} {i : Fin n} (hk : 1 ≤ k)
    (h : k ≤ Fintype.card {j // c j = i}) : ∃ j, c j = i := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.1 (hk.trans h)
  exact ⟨j.1, j.2⟩

theorem two_le_block {N n : ℕ} {c : Fin N → Fin n} (h : ∀ i, ∃ j ≠ i, c j = c i) {k : Fin n}
    (hk : ∃ i, c i = k) : 2 ≤ Fintype.card {j // c j = k} := by
  obtain ⟨i, rfl⟩ := hk
  obtain ⟨j, hj, hij⟩ := h i
  exact Fintype.one_lt_card_iff.2 ⟨⟨i, rfl⟩, ⟨j, hij⟩, fun h => hj (congrArg Subtype.val h).symm⟩

/-- A point is alone in the intersection of its blocks, for two different divisions of five. -/
theorem five_separated {c c₀ : Fin 5 → Fin 2} (h : IsFiveBlocks c) (h₀ : IsFiveBlocks c₀)
    (hne : c ≠ c₀) : ∃ i, ∀ j ≠ i, c j = c i → c₀ i ≠ c₀ j := by
  by_contra hs
  push Not at hs
  have hsum := sum_blocks c
  rw [Fin.sum_univ_two] at hsum
  have h2 := h.2
  have key {i i'} := const_of_partner (c := c) (c₀ := c₀) (i := i) (i' := i')
    (Fin.forall_fin_two.2 ⟨by have := h2 1; omega, by have := h2 0; omega⟩)
    fun i => by obtain ⟨j, a, b, e⟩ := hs i; exact ⟨j, a, b, e.symm⟩
  refine hne (funext fun i => ?_)
  by_cases hi : c i = 0
  · rw [hi, key (hi.trans h.1.symm), h₀.1]
  · obtain ⟨k, hk⟩ := exists_block one_le_two (h₀.2 1)
    have hk' : c k ≠ 0 := fun e => by
      have := key (e.trans h.1.symm)
      rw [hk, h₀.1] at this
      exact one_ne_zero this
    have hi' := Fin.eq_one_of_ne_zero _ hi
    rw [hi', key (hi'.trans (Fin.eq_one_of_ne_zero _ hk').symm), hk]

/-- The same for two different divisions of six points in pairs. -/
theorem six_separated {c c₀ : Fin 6 → Fin 3} (h : IsSixBlocks c) (h₀ : IsSixBlocks c₀)
    (hne : c ≠ c₀) : ∃ i, ∀ j ≠ i, c j = c i → c₀ i ≠ c₀ j := by
  by_contra hs
  push Not at hs
  have key {i i'} := const_of_partner (c := c) (c₀ := c₀) (i := i) (i' := i')
    (fun k => by rw [h.2.1 k]; norm_num)
    fun i => by obtain ⟨j, a, b, e⟩ := hs i; exact ⟨j, a, b, e.symm⟩
  obtain ⟨h0, -, i₁, hi₁, hm⟩ := h
  obtain ⟨h0', h2', i₁', hi₁', hm'⟩ := h₀
  obtain ⟨k, hk⟩ := exists_block one_le_two (h2' 2).ge
  have k0 {i} (hi : c i = 0) : c₀ i = 0 := (key (hi.trans h0.symm)).trans h0'
  have cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  -- the block of `1` in `c₀` is the block of `1` in `c`
  have a1 : c i₁' = 1 := by
    rcases cases (c i₁') with e | e | e
    · have := k0 e; omega
    · exact e
    · have b1 : c k = 1 := by
        rcases cases (c k) with e' | e' | e'
        · have := k0 e'; omega
        · exact e'
        · have := key (e'.trans e.symm); omega
      have b2 := hm _ e
      have b3 := hm' i₁ ((key (hi₁.trans b1.symm)).trans hk)
      omega
  have a2 : c k = 2 := by
    rcases cases (c k) with e | e | e
    · have := k0 e; omega
    · have := key (e.trans a1.symm); omega
    · exact e
  refine hne (funext fun i => ?_)
  rcases cases (c i) with e | e | e
  · rw [e, k0 e]
  · rw [e, key (e.trans a1.symm), hi₁']
  · rw [e, key (e.trans a2.symm), hk]

section clusters

variable {m ℓ : ℕ} {z : Fin (m + 1) → Fin 2 → ℤ}

/-- Five points: one cluster, or the clusters give a division. -/
theorem five_clusters {z : Fin 5 → Fin 2 → ℤ} (hiso : NoIsolated ℓ z)
    (h : ¬FewClusters ℓ 0 z) :
    ∃ c, IsFiveBlocks c ∧ ∀ i j, c i ≠ c j → (ℓ : ℝ) < ‖z i - z j‖ := by
  classical
  unfold FewClusters at h
  push Not at h
  obtain ⟨E, h0, hE, hcard⟩ := h
  obtain ⟨e, he⟩ := Finset.card_pos.1 hcard
  set R := Relation.EqvGen fun i j => ‖z i - z j‖ ≤ ℓ with hR
  have he0 : ¬R 0 e := hE 0 (by simp) e (by simp [he]) fun e' => h0 (e' ▸ he)
  set c : Fin 5 → Fin 2 := fun i => if R 0 i then 0 else 1 with hc
  have hcl {i j} (hij : ‖z i - z j‖ ≤ ℓ) : c i = c j := by
    have h1 : R i j := .rel _ _ hij
    have h2 : R 0 i ↔ R 0 j := ⟨fun h => h.trans _ _ _ h1, fun h => h.trans _ _ _ h1.symm⟩
    simp only [hc, h2]
  have c0 : c 0 = 0 := ite_eq_left (.refl 0)
  refine ⟨c, ⟨c0, fun k => ?_⟩, fun i j hij => not_le.1 fun h => hij (hcl h)⟩
  refine two_le_block (fun i => ?_) ?_
  · obtain ⟨j, hj, h1⟩ := hiso i
    exact ⟨j, hj, (hcl h1).symm⟩
  · revert k
    exact Fin.forall_fin_two.2 ⟨⟨0, c0⟩, ⟨e, ite_eq_right he0⟩⟩

/-- Six points: at most two clusters, or the clusters give a division in pairs. -/
theorem six_clusters {z : Fin 6 → Fin 2 → ℤ} (hiso : NoIsolated ℓ z)
    (h : ¬FewClusters ℓ 1 z) :
    ∃ c, IsSixBlocks c ∧ ∀ i j, c i ≠ c j → (ℓ : ℝ) < ‖z i - z j‖ := by
  classical
  unfold FewClusters at h
  push Not at h
  obtain ⟨E, h0, hE, hcard⟩ := h
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.1 hcard
  set R := Relation.EqvGen fun i j => ‖z i - z j‖ ≤ ℓ with hR
  have he0 : ¬R 0 e := hE 0 (by simp) e (by simp [he]) fun e' => h0 (e' ▸ he)
  have hf0 : ¬R 0 f := hE 0 (by simp) f (by simp [hf]) fun e' => h0 (e' ▸ hf)
  have hef' : ¬R e f := hE e (by simp [he]) f (by simp [hf]) hef
  obtain ⟨i₁, hi₁, hmin⟩ := (Finset.univ.filter fun i => ¬R 0 i).exists_min_image id
    ⟨e, by simpa using he0⟩
  replace hi₁ : ¬R 0 i₁ := (Finset.mem_filter.1 hi₁).2
  replace hmin (j) (hj : ¬R 0 j) : i₁ ≤ j := hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  set c : Fin 6 → Fin 3 := fun i => if R 0 i then 0 else if R i₁ i then 1 else 2 with hc
  have hcl {i j} (hij : ‖z i - z j‖ ≤ ℓ) : c i = c j := by
    have h1 : R i j := .rel _ _ hij
    have h2 (a) : R a i ↔ R a j := ⟨fun h => h.trans _ _ _ h1, fun h => h.trans _ _ _ h1.symm⟩
    simp only [hc, h2]
  have c0 : c 0 = 0 := ite_eq_left (.refl 0)
  have c1 : c i₁ = 1 := (ite_eq_right hi₁).trans (ite_eq_left (.refl _))
  have c2 : ∃ i, c i = 2 := by
    by_cases h1 : R i₁ e
    · exact ⟨f, (ite_eq_right hf0).trans (ite_eq_right fun h2 => hef' (h1.symm.trans _ _ _ h2))⟩
    · exact ⟨e, (ite_eq_right he0).trans (ite_eq_right h1)⟩
  have h2 (k : Fin 3) : 2 ≤ Fintype.card {j // c j = k} := by
    refine two_le_block (fun i => ?_) ?_
    · obtain ⟨j, hj, h1⟩ := hiso i
      exact ⟨j, hj, (hcl h1).symm⟩
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      exacts [⟨0, c0⟩, ⟨i₁, c1⟩, c2]
  have hsum := sum_blocks c
  rw [Fin.sum_univ_three] at hsum
  have k0 := h2 0
  have k1 := h2 1
  have k2 := h2 2
  refine ⟨c, ⟨c0, fun k => ?_, i₁, c1, fun j hj => ?_⟩, fun i j hij =>
    not_le.1 fun h => hij (hcl h)⟩
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    all_goals omega
  · refine lt_of_le_of_ne (hmin j fun h => ?_) fun h => ?_
    · have : c j = 0 := ite_eq_left h
      omega
    · rw [← h, c1] at hj
      omega

end clusters

end PlanarDrift.FlowClusters
