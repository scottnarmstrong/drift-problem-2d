module

public import PlanarDrift.Statements.Flow.Clusters
public import PlanarDrift.Proofs.Flow.Clusters.TreeSums

/-! `Flow.ClusterSum.Stmt` and `Flow.ClusterAll.Stmt` (Lemma 7.8, §7.5): the sums of the
products of the weights of the bonds over the positions of the corrections. -/

public section

open Set
open scoped ENNReal

namespace PlanarDrift

namespace FlowClusters

theorem ofReal_bondProd {m : ℕ} (κ K : ℝ) (ℓ : ℕ) (z : Fin (m + 1) → Fin 2 → ℤ) :
    ENNReal.ofReal (bondProd (Bg.weight 1 κ (K + ℓ)) z) =
      ∏ j : Fin m, bondWeight κ K ℓ (z j.castSucc - z j.succ) :=
  ENNReal.ofReal_prod_of_nonneg fun j _ => by unfold Bg.weight; positivity

theorem bondProd_nonneg {m : ℕ} (κ K : ℝ) (z : Fin (m + 1) → Fin 2 → ℤ) :
    0 ≤ bondProd (Bg.weight 1 κ K) z :=
  Finset.prod_nonneg fun j _ => by unfold Bg.weight; positivity

/-- The first ends of the bonds of two chains. -/
@[expose] def pairU (m m' : ℕ) : Fin m ⊕ Fin m' → Fin (m + 1) ⊕ Fin (m' + 1) :=
  Sum.map Fin.castSucc Fin.castSucc

/-- The second ends of the bonds of two chains. -/
@[expose] def pairV (m m' : ℕ) : Fin m ⊕ Fin m' → Fin (m + 1) ⊕ Fin (m' + 1) :=
  Sum.map Fin.succ Fin.succ

/-- The positions of two chains, with the first point at `0`. -/
@[expose] def pairZ {m m' : ℕ} (p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ)) :
    Fin (m + 1) ⊕ Fin (m' + 1) → Fin 2 → ℤ :=
  Sum.elim (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) p.2

/-- The positions of one chain, with the first point at `0`. -/
@[expose] def oneZ {m : ℕ} (p : Fin m → Fin 2 → ℤ) : Fin (m + 1) → Fin 2 → ℤ := Fin.cons 0 p

theorem oneZ_injective {m : ℕ} : Function.Injective (oneZ (m := m)) :=
  Fin.cons_right_injective (α := fun _ => Fin 2 → ℤ) 0

theorem pairZ_injective {m m' : ℕ} : Function.Injective (pairZ (m := m) (m' := m')) := by
  intro p q h
  refine Prod.ext (oneZ_injective (funext fun i => ?_)) (funext fun i => ?_)
  · exact congrFun h (Sum.inl i)
  · exact congrFun h (Sum.inr i)

theorem ofReal_pair {m m' : ℕ} (κ K : ℝ) (ℓ : ℕ)
    (p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ)) :
    ENNReal.ofReal (bondProd (Bg.weight 1 κ (K + ℓ)) (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) *
      bondProd (Bg.weight 1 κ (K + ℓ)) p.2) =
      ∏ b, bondWeight κ K ℓ (pairZ p (pairU m m' b) - pairZ p (pairV m m' b)) := by
  rw [ENNReal.ofReal_mul (bondProd_nonneg _ _ _), ofReal_bondProd, ofReal_bondProd,
    Fintype.prod_sum_type]
  rfl

theorem ofReal_one {m : ℕ} (κ K : ℝ) (ℓ : ℕ) (p : Fin m → Fin 2 → ℤ) :
    ENNReal.ofReal
      ((1 + ‖latticePoint ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))‖) *
        bondProd (Bg.weight 1 κ (K + ℓ)) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)) =
      lengthWeight (oneZ p (Fin.last m)) *
        ∏ j : Fin m, bondWeight κ K ℓ (oneZ p j.castSucc - oneZ p j.succ) := by
  rw [ENNReal.ofReal_mul (by positivity), ofReal_bondProd]
  rfl

/-- The bonds connect the points of one chain. -/
theorem one_connected {m : ℕ} (S : Finset (Fin (m + 1))) (h0 : 0 ∈ S)
    (h : ∀ i ∈ S, ∀ j, Joined (Fin.castSucc : Fin m → Fin (m + 1)) Fin.succ i j → j ∈ S) :
    S = Finset.univ := by
  refine Finset.eq_univ_iff_forall.2 fun i => ?_
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih => exact h _ ih _ ⟨i, .inl ⟨rfl, rfl⟩⟩

/-- The bonds and one link connect the points of two chains. -/
theorem pair_connected {m m' : ℕ} (S : Finset (Fin (m + 1) ⊕ Fin (m' + 1))) (h0 : Sum.inl 0 ∈ S)
    (h : ∀ i ∈ S, ∀ j, Joined (pairU m m') (pairV m m') i j → j ∈ S)
    (hl : ∃ i i', Sum.inl i ∈ S → Sum.inr i' ∈ S) : S = Finset.univ := by
  have h1 : ∀ i, Sum.inl i ∈ S := fun i => by
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih => exact h _ ih _ ⟨.inl i, .inl ⟨rfl, rfl⟩⟩
  have h2 : ∀ i : Fin (m' + 1), Sum.inr i ∈ S ↔ Sum.inr 0 ∈ S := fun i => by
    induction i using Fin.induction with
    | zero => exact Iff.rfl
    | succ i ih =>
      rw [← ih]
      exact ⟨fun hi => h _ hi _ ⟨.inr i, .inr ⟨rfl, rfl⟩⟩,
        fun hi => h _ hi _ ⟨.inr i, .inl ⟨rfl, rfl⟩⟩⟩
  obtain ⟨i, i', hl⟩ := hl
  refine Finset.eq_univ_iff_forall.2 fun s => ?_
  rcases s with s | s
  · exact h1 s
  · exact (h2 s).2 ((h2 i').1 (hl (h1 i)))

/-- The powers of `ℓ` and the numbers are absorbed in one constant. -/
theorem absorb {c a k C ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h1 : c * a ^ k ≤ C) (h2 : a * k ≤ C) {X : ℝ}
    (hX : 0 ≤ X) : (c : ℝ) * ((a * (ℓ : ℝ) ^ a) ^ k * X) ≤ C * (ℓ : ℝ) ^ C * X := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h3 : (c : ℝ) * a ^ k ≤ C := by exact_mod_cast h1
  calc (c : ℝ) * ((a * (ℓ : ℝ) ^ a) ^ k * X) = (c * a ^ k) * (ℓ : ℝ) ^ (a * k) * X := by
        rw [mul_pow, ← pow_mul]; ring
    _ ≤ C * (ℓ : ℝ) ^ C * X := by gcongr

end FlowClusters

open FlowClusters

/-- Lemma 7.8 (i) and Lemma 7.8 (ii), §7.5. -/
theorem Flow.ClusterSum.proof : Flow.ClusterSum.Stmt := by
  intro κ m m' hκ
  obtain ⟨a, ha, H⟩ := exists_edge_sums κ hκ
  obtain ⟨c₁, hc₁⟩ : ∃ c, Nat.card ((Fin (m + 1) ⊕ Fin (m' + 1) → Fin (m + 1) ⊕ Fin (m' + 1)) ×
    Finset (Fin (m + 1) ⊕ Fin (m' + 1))) = c := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, Nat.card ((Fin (m + 1) → Fin (m + 1)) × Finset (Fin (m + 1))) = c :=
    ⟨_, rfl⟩
  have card₁ : Fintype.card (Fin (m + 1) ⊕ Fin (m' + 1)) = m + m' + 2 := by simp; omega
  refine ⟨c₁ * a ^ (m + m' + 1) + a * (m + m' + 1) + (c₂ * (m + 1) * a ^ m + a * m),
    fun K ℓ hK hℓ => ?_⟩
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hL : (0 : ℝ) ≤ a * (ℓ : ℝ) ^ a := by positivity
  have HE : EdgeSums κ K ℓ (a * (ℓ : ℝ) ^ a) := H K ℓ hK hℓ
  constructor
  · simp only [ofReal_pair]
    refine (tsum_clusters_le (r := Sum.inl 0) hκ hK hL HE (pairU m m') (pairV m m') pairZ
      pairZ_injective (fun _ => rfl) _ (fun q hq => hq.1) fun q hq S hS hcl => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨i, i', hi⟩ := hq.2
      exact pair_connected S hS (fun i hi j hj => hcl i hi j (.inr hj))
        ⟨i, i', fun h => hcl _ h _ (.inl hi)⟩
    · rw [← @Nat.card_eq_fintype_card ((_ → _) × _) _, hc₁, card₁,
        show m + m' + 2 - 1 = m + m' + 1 by omega,
        show (m + m' + 2) / 2 - 1 = (m + m') / 2 by omega]
      exact absorb hℓ (by omega) (by omega) (by positivity)
  · simp only [ofReal_one]
    refine ((tsum_length_clusters_le (r := 0) hκ hK hL HE Fin.castSucc Fin.succ oneZ
      oneZ_injective (fun _ => rfl) _ (fun q hq => hq) fun q hq S hS hcl =>
        one_connected S hS fun i hi j hj => hcl i hi j (.inr hj)) (Fin.last m)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← @Nat.card_eq_fintype_card ((_ → _) × _) _, hc₂, Fintype.card_fin,
      show m + 1 - 1 = m by omega, ← mul_assoc, ← Nat.cast_mul]
    simp only [show (m + 1 ≤ 3) = (m ≤ 2) from propext (by omega)]
    exact absorb hℓ (by omega) (by omega) (by positivity)

namespace FlowClusters

/-- The predecessor. -/
@[expose] def pre {m : ℕ} (j : Fin (m + 1)) : Fin (m + 1) := ⟨j - 1, by omega⟩

theorem joined_pre {m : ℕ} {j : Fin (m + 1)} (hj : j ≠ 0) :
    ∃ b : Fin m, b.succ = j ∧ b.castSucc = pre j := by
  have h : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
  refine ⟨⟨j - 1, by omega⟩, Fin.ext ?_, Fin.ext rfl⟩
  simp only [Fin.succ_mk]
  omega

theorem isTree_pre (m : ℕ) : IsTree (0 : Fin (m + 1)) pre := by
  refine ⟨rfl, fun j => j, fun j hj => ?_⟩
  have h : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
  change (j : ℕ) - 1 < j
  omega

/-- The tree of two chains with a link between the points `i` and `i'`. -/
@[expose] def linkTree {m m' : ℕ} (i : Fin (m + 1)) (i' : Fin (m' + 1)) :
    Fin (m + 1) ⊕ Fin (m' + 1) → Fin (m + 1) ⊕ Fin (m' + 1) :=
  Sum.elim (fun j => .inl (pre j)) fun k => if h : k < i' then .inr ⟨k + 1, by omega⟩
    else if k = i' then .inl i else .inr (pre k)

theorem isTree_link {m m' : ℕ} (i : Fin (m + 1)) (i' : Fin (m' + 1)) :
    IsTree (Sum.inl 0) (linkTree i i') := by
  refine ⟨rfl, Sum.elim (fun j => (j : ℕ)) fun k => m + 1 + ((k - i') + (i' - k) : ℕ), ?_⟩
  rintro (j | k) hj
  · have h : (j : ℕ) ≠ 0 := fun h => hj (congrArg Sum.inl (Fin.ext h))
    change (j : ℕ) - 1 < j
    omega
  · simp only [linkTree, Sum.elim_inr]
    split_ifs with h1 h2
    · have : (k : ℕ) < i' := h1
      simp only [Sum.elim_inr]; omega
    · simp only [Sum.elim_inl]; omega
    · have h3 : ¬(k : ℕ) < i' := h1
      have h4 : (k : ℕ) ≠ i' := fun h => h2 (Fin.ext h)
      simp only [Sum.elim_inr, pre]; omega

theorem joined_link {m m' : ℕ} (i : Fin (m + 1)) (i' : Fin (m' + 1))
    {s : Fin (m + 1) ⊕ Fin (m' + 1)} (h0 : s ≠ .inl 0) (hs : s ≠ .inr i') :
    Joined (pairU m m') (pairV m m') s (linkTree i i' s) := by
  rcases s with j | k
  · obtain ⟨b, h1, h2⟩ := joined_pre (j := j) fun h => h0 (congrArg _ h)
    exact ⟨.inl b, .inr ⟨congrArg Sum.inl h1, congrArg Sum.inl h2⟩⟩
  · have hk : k ≠ i' := fun h => hs (congrArg _ h)
    simp only [linkTree, Sum.elim_inr, hk, ite_false]
    split_ifs with h
    · have : (k : ℕ) < i' := h
      exact ⟨.inr ⟨k, by omega⟩, .inl ⟨rfl, rfl⟩⟩
    · have h3 : ¬(k : ℕ) < i' := h
      have h4 : (k : ℕ) ≠ i' := fun h => hk (Fin.ext h)
      obtain ⟨b, h1, h2⟩ := joined_pre (j := k) fun h => by
        have : (k : ℕ) = 0 := congrArg Fin.val h
        omega
      exact ⟨.inr b, .inr ⟨congrArg Sum.inr h1, congrArg Sum.inr h2⟩⟩

private theorem pow_bound {L K : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) {c n k k' : ℕ} (hc : c ≤ 2 ^ n)
    (hk : k ≤ n) (hk' : k' ≤ n) : (c : ℝ) * (L ^ k * K ^ k') ≤ (2 * L * K) ^ n := by
  have h1 : (c : ℝ) ≤ 2 ^ n := by exact_mod_cast hc
  calc (c : ℝ) * (L ^ k * K ^ k') ≤ 2 ^ n * (L ^ n * K ^ n) := by gcongr
    _ = (2 * L * K) ^ n := by rw [mul_pow, mul_pow]; ring

/-- The sum over the positions of two chains with a link. -/
theorem tsum_linked_le {κ K L : ℝ} {ℓ : ℕ} (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (HE : EdgeSums κ K ℓ L) (m m' : ℕ) :
    ∑' q : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ),
      {q | IsLinked ℓ (Fin.cons 0 q.1 : Fin (m + 1) → Fin 2 → ℤ) q.2}.indicator
        (fun q => ∏ b, bondWeight κ K ℓ (pairZ q (pairU m m' b) - pairZ q (pairV m m' b))) q ≤
      ENNReal.ofReal ((2 * L * K) ^ (m + m' + 2)) := by
  set E : Fin (m' + 1) → Finset (Fin (m + 1) ⊕ Fin (m' + 1)) := fun i' =>
    (Finset.univ.erase (.inl 0)).erase (.inr i') with hE
  have hEc : ∀ i', (E i').card = m + m' := fun i' => by
    rw [hE, Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (by simp),
      Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have mem : ∀ {i' s}, s ∈ E i' ↔ s ≠ .inr i' ∧ s ≠ .inl 0 := fun {i' s} => by simp [hE]
  have hcard : Fintype.card (Fin (m + 1) ⊕ Fin (m' + 1)) - 1 = m + m' + 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  refine (tsum_le_card_mul (T := Fin (m + 1) × Fin (m' + 1)) _
    (fun s q => ∏ i ∈ Finset.univ.erase (Sum.inl 0),
      edge κ K ℓ (E s.2) i (pairZ q i - pairZ q (linkTree s.1 s.2 i))) (fun _ => True)
    (fun q hq => ?_) (R := L ^ (m + m' + 1) * K ^ (m + m')) fun s _ => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
  · have hqQ := Set.mem_of_indicator_ne_zero hq
    rw [Set.indicator_of_mem hqQ]
    obtain ⟨i, i', hi⟩ := hqQ
    refine ⟨(i, i'), trivial, prod_bondWeight_le (E := E i') hκ hK (isTree_link i i')
      (pairU m m') (pairV m m') (pairZ q) (fun s hs => ⟨(mem.1 hs).2,
        joined_link i i' (mem.1 hs).2 (mem.1 hs).1⟩) fun s hs hsE => ?_⟩
    have : s = .inr i' := by
      by_contra h
      exact hsE (mem.2 ⟨h, hs⟩)
    subst this
    have h1 : linkTree i i' (.inr i') = .inl i := by simp [linkTree]
    rw [h1, norm_sub_rev]
    exact hi
  · have := tsum_edges_le (zero_le_one.trans hL) (zero_le_one.trans hK) HE
      (isTree_link s.1 s.2) pairZ pairZ_injective (fun _ => rfl) (E := E s.2)
      fun h => (mem.1 h).2 rfl
    rwa [hEc, hcard] at this
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    refine pow_bound hL hK ?_ (by omega) (by omega)
    calc (m + 1) * (m' + 1) ≤ 2 ^ (m + 1) * 2 ^ (m' + 1) :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (m + m' + 2) := by rw [← pow_add]; congr 1; omega

/-- The sum over the positions of one chain with the factor `1 + |z_m|`. -/
theorem tsum_chain_le {κ K L : ℝ} {ℓ : ℕ} (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (HE : EdgeSums κ K ℓ L) (m : ℕ) :
    ∑' q : Fin m → Fin 2 → ℤ, lengthWeight (oneZ q (Fin.last m)) *
        ∏ j : Fin m, bondWeight κ K ℓ (oneZ q j.castSucc - oneZ q j.succ) ≤
      ENNReal.ofReal ((2 * L * K) ^ (m + 1)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [tsum_eq_single default fun b hb => absurd (Subsingleton.elim b default) hb]
    have h1 : (1 : ℝ) ≤ (2 * L * K) ^ (0 + 1) := by
      rw [zero_add, pow_one]
      nlinarith
    have h2 : latticePoint 0 = 0 := by ext i; simp [latticePoint]
    have h3 : oneZ (default : Fin 0 → Fin 2 → ℤ) (Fin.last 0) = 0 := rfl
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, h3, lengthWeight, h2]
    exact ENNReal.ofReal_le_ofReal (by simpa using h1)
  · have hr : (0 : Fin (m + 1)) ∉ Finset.univ.erase (0 : Fin (m + 1)) := by simp
    have hcard : (Finset.univ.erase (0 : Fin (m + 1))).card = m := by simp
    refine (ENNReal.tsum_le_tsum fun q => mul_le_mul_right (prod_bondWeight_le
      (E := Finset.univ.erase 0) hκ hK (isTree_pre m) Fin.castSucc Fin.succ (oneZ q)
      (fun i hi => ⟨Finset.ne_of_mem_erase hi, ?_⟩) fun i hi hiE => ?_) _).trans
      ((tsum_length_edges_le (zero_le_one.trans hL) hK HE (isTree_pre m) oneZ oneZ_injective
        (fun _ => rfl) hr (Fin.last m) ⟨Fin.last m, fun h => ?_⟩ (N := m + 1)
        fun _ _ => by rw [hcard]).trans (ENNReal.ofReal_le_ofReal ?_))
    · obtain ⟨b, h1, h2⟩ := joined_pre (Finset.ne_of_mem_erase hi)
      exact ⟨b, .inr ⟨h1, h2⟩⟩
    · exact absurd (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩) hiE
    · have := congrArg Fin.val h
      simp only [Fin.val_last, Fin.val_zero] at this
      omega
    · rw [Fintype.card_fin]
      exact pow_bound hL hK Nat.lt_two_pow_self.le (by omega) le_rfl

end FlowClusters

/-- Lemma 7.8 (iii), §7.5 and §7.5. -/
theorem Flow.ClusterAll.proof : Flow.ClusterAll.Stmt := by
  intro κ hκ
  obtain ⟨a, ha, H⟩ := exists_edge_sums κ hκ
  refine ⟨2 * a, fun m m' K ℓ hK hℓ => ?_⟩
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hL1 : 1 ≤ a * (ℓ : ℝ) ^ a := one_le_mul_of_one_le_of_one_le ha' (one_le_pow₀ hℓ')
  have HE : EdgeSums κ K ℓ (a * (ℓ : ℝ) ^ a) := H K ℓ hK hℓ
  have hbase : 2 * (a * (ℓ : ℝ) ^ a) * K ≤ ((2 * a : ℕ) : ℝ) * (ℓ : ℝ) ^ (2 * a) * K := by
    have : (ℓ : ℝ) ^ a ≤ (ℓ : ℝ) ^ (2 * a) := pow_le_pow_right₀ hℓ' (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
    gcongr
  have h0 : 0 ≤ 2 * (a * (ℓ : ℝ) ^ a) * K := by positivity
  constructor
  · simp only [ofReal_pair]
    exact (tsum_linked_le hκ hK hL1 HE m m').trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 hbase _))
  · simp only [ofReal_one]
    exact (tsum_chain_le hκ hK hL1 HE m).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 hbase _))

end PlanarDrift
