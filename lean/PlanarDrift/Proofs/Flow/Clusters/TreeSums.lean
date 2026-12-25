module

public import PlanarDrift.Proofs.Flow.Clusters.Explore
public import PlanarDrift.Proofs.Flow.Clusters.Weights

/-! The sums over the configurations with a given tree, and over all configurations without a
cluster of one element (§7.5), for a general system of bonds. The bond number `b` joins the
points number `u b` and `v b`. -/

public section

open Set
open scoped ENNReal
open PlanarDrift.FlowSeries (latticePoint_sub)

namespace PlanarDrift.FlowClusters

/-- The weight of a bond, in `[0,∞]`. -/
@[expose] noncomputable def bondWeight (κ K : ℝ) (ℓ : ℕ) (x : Fin 2 → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (Bg.weight 1 κ (K + ℓ) x)

/-- The factor `1 + |x|`, in `[0,∞]`. -/
@[expose] noncomputable def lengthWeight (x : Fin 2 → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + ‖latticePoint x‖)

theorem bondWeight_symm (κ K : ℝ) (ℓ : ℕ) (x y : Fin 2 → ℤ) :
    bondWeight κ K ℓ (x - y) = bondWeight κ K ℓ (y - x) := by
  simp only [bondWeight, Bg.weight, latticePoint_sub, norm_sub_rev (latticePoint x)]

theorem bondWeight_le_one {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (ℓ : ℕ) (x : Fin 2 → ℤ) :
    bondWeight κ K ℓ x ≤ 1 := by
  rw [bondWeight, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := norm_nonneg (latticePoint x)
  rw [Bg.weight, pow_one, div_le_one (by positivity)]
  refine (Real.exp_le_one_iff.2 ?_).trans (by linarith)
  rw [neg_nonpos]
  positivity

/-- The bounds of `exists_edge_sums` for the constant `L`. -/
@[expose] def EdgeSums (κ K : ℝ) (ℓ : ℕ) (L : ℝ) : Prop :=
  ∑' x, bondWeight κ K ℓ x ≤ ENNReal.ofReal (L * K) ∧
    ∑' x, lengthWeight x * bondWeight κ K ℓ x ≤ ENNReal.ofReal (L * K ^ 2) ∧
    ∑' x, near ℓ x ≤ ENNReal.ofReal L ∧ ∑' x, lengthWeight x * near ℓ x ≤ ENNReal.ofReal L

variable {P ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι} {p : ι → ι}

/-- The sum along a tree, if the sum over the edge below `i` is at most `L K^{n i}`. -/
theorem tsum_tree_le_pow (hp : IsTree r p) (Z : P → ι → Fin 2 → ℤ) (hZ : Function.Injective Z)
    (h0 : ∀ q, Z q r = 0) (f : ι → (Fin 2 → ℤ) → ℝ≥0∞) {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (n : ι → ℕ) (hf : ∀ i ≠ r, ∑' x, f i x ≤ ENNReal.ofReal (L * K ^ n i)) :
    ∑' q, ∏ i ∈ Finset.univ.erase r, f i (Z q i - Z q (p i)) ≤
      ENNReal.ofReal (L ^ (Fintype.card ι - 1) * K ^ ∑ i ∈ Finset.univ.erase r, n i) := by
  refine (tsum_tree_le hp Z hZ h0 f).trans ?_
  calc ∏ i ∈ Finset.univ.erase r, ∑' x, f i x
      ≤ ∏ i ∈ Finset.univ.erase r, ENNReal.ofReal (L * K ^ n i) :=
        Finset.prod_le_prod fun i hi => hf i (Finset.ne_of_mem_erase hi)
    _ = ENNReal.ofReal (∏ i ∈ Finset.univ.erase r, (L * K ^ n i)) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity).symm
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

/-- The length of a point is at most the sum of the lengths of the edges. -/
theorem lengthWeight_le (hp : IsTree r p) (z : ι → Fin 2 → ℤ) (h0 : z r = 0) (t : ι)
    (hne : ∃ i, i ≠ r) :
    lengthWeight (z t) ≤ ∑ i ∈ Finset.univ.erase r, lengthWeight (z i - z (p i)) := by
  obtain ⟨-, d, hd⟩ := hp
  have hl0 : latticePoint 0 = 0 := by ext i; simp [latticePoint]
  have key : ∀ n t, d t ≤ n → ‖latticePoint (z t)‖ ≤
      ∑ i ∈ (Finset.univ.erase r).filter (fun i => d i ≤ n), ‖latticePoint (z i - z (p i))‖ := by
    intro n
    induction n with
    | zero =>
      intro t ht
      by_cases htr : t = r
      · rw [htr, h0, hl0, norm_zero]; positivity
      · exact absurd (hd t htr) (by omega)
    | succ n ih =>
      intro t ht
      by_cases htr : t = r
      · rw [htr, h0, hl0, norm_zero]; positivity
      rcases Nat.lt_or_ge (d t) (n + 1) with h | h
      · refine (ih t (by omega)).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
          norm_nonneg _)
        exact Finset.monotone_filter_right _ fun i _ hi => Nat.le_succ_of_le hi
      · have h1 := ih (p t) (by have := hd t htr; omega)
        have h2 : ‖latticePoint (z t)‖ ≤
            ‖latticePoint (z t - z (p t))‖ + ‖latticePoint (z (p t))‖ := by
          rw [latticePoint_sub]
          simpa using norm_add_le (latticePoint (z t) - latticePoint (z (p t)))
            (latticePoint (z (p t)))
        have h3 : insert t ((Finset.univ.erase r).filter fun i => d i ≤ n) ⊆
            (Finset.univ.erase r).filter fun i => d i ≤ n + 1 := by
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · simp [htr, ht]
          · have := Finset.mem_filter.1 hi
            exact Finset.mem_filter.2 ⟨this.1, by omega⟩
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h3 fun _ _ _ => norm_nonneg _)
        rw [Finset.sum_insert (by simp; omega)]
        linarith
  obtain ⟨j, hj⟩ := hne
  simp only [lengthWeight]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ((key (d t) t le_rfl).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _))
  have : 1 ≤ (Finset.univ.erase r).card := Finset.card_pos.2 ⟨j, by simp [hj]⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast this

/-- The weight of the edge below `i`: a bond if `i ∈ E`, otherwise two close points. -/
@[expose] noncomputable def edge (κ K : ℝ) (ℓ : ℕ) (E : Finset ι) (i : ι) (x : Fin 2 → ℤ) : ℝ≥0∞ :=
  if i ∈ E then bondWeight κ K ℓ x else near ℓ x

theorem tsum_edges_le {κ K L : ℝ} {ℓ : ℕ} (hL : 0 ≤ L) (hK : 0 ≤ K) (H : EdgeSums κ K ℓ L)
    (hp : IsTree r p) (Z : P → ι → Fin 2 → ℤ) (hZ : Function.Injective Z) (h0 : ∀ q, Z q r = 0)
    {E : Finset ι} (hE : r ∉ E) :
    ∑' q, ∏ i ∈ Finset.univ.erase r, edge κ K ℓ E i (Z q i - Z q (p i)) ≤
      ENNReal.ofReal (L ^ (Fintype.card ι - 1) * K ^ E.card) := by
  refine (tsum_tree_le_pow hp Z hZ h0 (edge κ K ℓ E) hL hK (fun i => if i ∈ E then 1 else 0)
    fun i _ => ?_).trans (le_of_eq ?_)
  · by_cases hi : i ∈ E
    · simpa only [edge, hi, ite_true, pow_one] using H.1
    · simpa only [edge, hi, ite_false, pow_zero, mul_one] using H.2.2.1
  · have : (Finset.univ.erase r).filter (· ∈ E) = E := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨fun h' => hE (h' ▸ h), h⟩⟩
    rw [Finset.sum_boole, this, Nat.cast_id]

theorem tsum_length_edges_le {κ K L : ℝ} {ℓ : ℕ} (hL : 0 ≤ L) (hK : 1 ≤ K) (H : EdgeSums κ K ℓ L)
    (hp : IsTree r p) (Z : P → ι → Fin 2 → ℤ) (hZ : Function.Injective Z) (h0 : ∀ q, Z q r = 0)
    {E : Finset ι} (hE : r ∉ E) (t : ι) (hne : ∃ i, i ≠ r) {N : ℕ}
    (hN : ∀ k ∈ E, E.card + 1 ≤ N) :
    ∑' q, lengthWeight (Z q t) * ∏ i ∈ Finset.univ.erase r, edge κ K ℓ E i (Z q i - Z q (p i)) ≤
      ENNReal.ofReal (Fintype.card ι * (L ^ (Fintype.card ι - 1) * K ^ N)) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  set g : ι → ι → (Fin 2 → ℤ) → ℝ≥0∞ := fun k i x =>
    if i = k then lengthWeight x * edge κ K ℓ E i x else edge κ K ℓ E i x with hg
  have hk : ∀ k ∈ Finset.univ.erase r,
      ∑' q, ∏ i ∈ Finset.univ.erase r, g k i (Z q i - Z q (p i)) ≤
        ENNReal.ofReal (L ^ (Fintype.card ι - 1) * K ^ N) := by
    intro k _
    refine (tsum_tree_le_pow hp Z hZ h0 (g k) hL hK0
      (fun i => (if i ∈ E then 1 else 0) + if i = k then (if k ∈ E then 1 else 0) else 0)
      fun i _ => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · by_cases hik : i = k
      · subst hik
        by_cases hi : i ∈ E
        · simpa only [hg, edge, hi, ite_true] using H.2.1
        · simpa only [hg, edge, hi, ite_true, ite_false, add_zero, pow_zero, mul_one]
            using H.2.2.2
      · by_cases hi : i ∈ E
        · simpa only [hg, edge, hi, hik, ite_true, ite_false, add_zero, pow_one] using H.1
        · simpa only [hg, edge, hi, hik, ite_false, add_zero, pow_zero, mul_one] using H.2.2.1
    · refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK ?_) (by positivity)
      have h1 : ((Finset.univ.erase r).filter (· ∈ E)).card ≤ E.card :=
        Finset.card_le_card fun i hi => (Finset.mem_filter.1 hi).2
      rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_ite_eq']
      by_cases hkE : k ∈ E
      · have := hN k hkE
        simp only [hkE, ite_true]
        split_ifs
        all_goals omega
      · rcases E.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
        · simp
        · have := hN j hj
          simp only [hkE, ite_false, ite_self]
          omega
  calc _ ≤ ∑' q, ∑ k ∈ Finset.univ.erase r,
        ∏ i ∈ Finset.univ.erase r, g k i (Z q i - Z q (p i)) := by
        refine ENNReal.tsum_le_tsum fun q => ?_
        refine (mul_le_mul_left (lengthWeight_le hp (Z q) (h0 q) t hne) _).trans (le_of_eq ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ _ hk, ← mul_assoc]
        congr 1
        · simp [hg]
        · exact Finset.prod_congr rfl fun i hi => by simp [hg, Finset.ne_of_mem_erase hi]
    _ = ∑ k ∈ Finset.univ.erase r, ∑' q,
        ∏ i ∈ Finset.univ.erase r, g k i (Z q i - Z q (p i)) :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ k ∈ Finset.univ.erase r, ENNReal.ofReal (L ^ (Fintype.card ι - 1) * K ^ N) :=
        Finset.sum_le_sum hk
    _ ≤ ∑ _k : ι, ENNReal.ofReal (L ^ (Fintype.card ι - 1) * K ^ N) :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The points number `i` and `j` are joined by a bond. -/
@[expose] def Joined {B : Type*} (u v : B → ι) (i j : ι) : Prop :=
  ∃ b, (u b = i ∧ v b = j) ∨ (v b = i ∧ u b = j)

/-- The product over all bonds is at most that over the edges of a tree. -/
theorem prod_bondWeight_le {B : Type*} [Fintype B] {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) {ℓ : ℕ}
    (hp : IsTree r p) (u v : B → ι) (z : ι → Fin 2 → ℤ) {E : Finset ι}
    (hE : ∀ i ∈ E, i ≠ r ∧ Joined u v i (p i)) (hc : ∀ i ≠ r, i ∉ E → ‖z i - z (p i)‖ ≤ ℓ) :
    ∏ b, bondWeight κ K ℓ (z (u b) - z (v b)) ≤
      ∏ i ∈ Finset.univ.erase r, edge κ K ℓ E i (z i - z (p i)) := by
  refine (prod_bonds_le hp u v (fun i j => bondWeight κ K ℓ (z i - z j))
    (fun i j => bondWeight_symm κ K ℓ _ _) (fun i j => bondWeight_le_one hκ hK ℓ _) E hE).trans
    (le_of_eq ?_)
  have hsub : E ⊆ Finset.univ.erase r := fun i hi =>
    Finset.mem_erase.2 ⟨(hE i hi).1, Finset.mem_univ _⟩
  rw [← Finset.prod_subset hsub fun i hi hiE => ?_]
  · exact Finset.prod_congr rfl fun i hi => by rw [edge, ite_eq_left hi]
  · rw [edge, ite_eq_right hiE, near_eq (hc i (Finset.ne_of_mem_erase hi) hiE)]

/-- For every configuration there is a tree such that the product over the bonds is at most the
product over the edges. -/
theorem exists_tree_bound {B : Type*} [Fintype B] {κ K : ℝ} {ℓ : ℕ} (hκ : 0 < κ) (hK : 1 ≤ K)
    (u v : B → ι) (z : ι → Fin 2 → ℤ) (hiso : NoIsolated ℓ z)
    (hconn : ∀ S : Finset ι, r ∈ S →
      (∀ i ∈ S, ∀ j, ‖z i - z j‖ ≤ ℓ ∨ Joined u v i j → j ∈ S) → S = Finset.univ) :
    ∃ s : (ι → ι) × Finset ι, (IsTree r s.1 ∧ 2 * (s.2.card + 1) ≤ Fintype.card ι ∧ r ∉ s.2) ∧
      ∏ b, bondWeight κ K ℓ (z (u b) - z (v b)) ≤
        ∏ i ∈ Finset.univ.erase r, edge κ K ℓ s.2 i (z i - z (s.1 i)) := by
  obtain ⟨p, E, hp, hcard, h1, h2⟩ := exists_tree r (fun i j => ‖z i - z j‖ ≤ ℓ)
    (Joined u v) (fun i j h => by rwa [norm_sub_rev])
    (fun i j ⟨b, h⟩ => ⟨b, h.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩⟩)
    (fun S hr hS => by
      by_contra hcon
      push Not at hcon
      refine hS (hconn S hr fun i hi j hij => ?_)
      by_contra hj
      have := hcon i hi j hj
      exact hij.elim (fun h => absurd h (not_le.2 this.1)) this.2) hiso
  exact ⟨(p, E), ⟨hp, hcard, fun h => (h2 r h).1 rfl⟩, prod_bondWeight_le hκ hK hp u v z h2 h1⟩

/-- A sum of functions, each of which is at most one of finitely many. -/
theorem tsum_le_card_mul {T : Type*} [Fintype T] (G : P → ℝ≥0∞) (f : T → P → ℝ≥0∞)
    (good : T → Prop) (hG : ∀ q, G q ≠ 0 → ∃ s, good s ∧ G q ≤ f s q) {R : ℝ}
    (hR : ∀ s, good s → ∑' q, f s q ≤ ENNReal.ofReal R) :
    ∑' q, G q ≤ ENNReal.ofReal (Fintype.card T * R) := by
  classical
  calc ∑' q, G q ≤ ∑' q, ∑ s ∈ Finset.univ.filter good, f s q := by
        refine ENNReal.tsum_le_tsum fun q => ?_
        by_cases hq : G q = 0
        · rw [hq]; exact zero_le
        · obtain ⟨s, hs, h⟩ := hG q hq
          exact h.trans (Finset.single_le_sum (f := fun s => f s q) (fun _ _ => zero_le)
            (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩))
    _ = ∑ s ∈ Finset.univ.filter good, ∑' q, f s q :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ s ∈ Finset.univ.filter good, ENNReal.ofReal R :=
        Finset.sum_le_sum fun s hs => hR s (Finset.mem_filter.1 hs).2
    _ ≤ ∑ _s : T, ENNReal.ofReal R := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

section clusters

variable {B : Type*} [Fintype B] {κ K L : ℝ} {ℓ : ℕ} (hκ : 0 < κ) (hK : 1 ≤ K)
  (hL : 0 ≤ L) (H : EdgeSums κ K ℓ L) (u v : B → ι) (Z : P → ι → Fin 2 → ℤ)
  (hZ : Function.Injective Z) (h0 : ∀ q, Z q r = 0) (Q : Set P)
  (hiso : ∀ q ∈ Q, NoIsolated ℓ (Z q))
  (hconn : ∀ q ∈ Q, ∀ S : Finset ι, r ∈ S →
    (∀ i ∈ S, ∀ j, ‖Z q i - Z q j‖ ≤ ℓ ∨ Joined u v i j → j ∈ S) → S = Finset.univ)
include hκ hK hL H hZ h0 hiso hconn

/-- The sum over all configurations in a set `Q` in which no cluster has a single element and in
which clusters and bonds connect all points. -/
theorem tsum_clusters_le :
    ∑' q, Q.indicator (fun q => ∏ b, bondWeight κ K ℓ (Z q (u b) - Z q (v b))) q ≤
      ENNReal.ofReal (Fintype.card ((ι → ι) × Finset ι) *
        (L ^ (Fintype.card ι - 1) * K ^ (Fintype.card ι / 2 - 1))) := by
  refine tsum_le_card_mul _ (fun s q => ∏ i ∈ Finset.univ.erase r,
    edge κ K ℓ s.2 i (Z q i - Z q (s.1 i)))
    (fun s => IsTree r s.1 ∧ 2 * (s.2.card + 1) ≤ Fintype.card ι ∧ r ∉ s.2)
    (fun q hq => ?_) fun s hs => ?_
  · have hqQ : q ∈ Q := Set.mem_of_indicator_ne_zero hq
    rw [Set.indicator_of_mem hqQ]
    exact exists_tree_bound hκ hK u v (Z q) (hiso q hqQ) (hconn q hqQ)
  · obtain ⟨h1, h2, h3⟩ := hs
    refine (tsum_edges_le hL (zero_le_one.trans hK) H h1 Z hZ h0 h3).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by omega)) (by positivity)

/-- The same sum with the factor `1 + |z_t|`. -/
theorem tsum_length_clusters_le (t : ι) :
    ∑' q, Q.indicator (fun q => lengthWeight (Z q t) *
        ∏ b, bondWeight κ K ℓ (Z q (u b) - Z q (v b))) q ≤
      ENNReal.ofReal (Fintype.card ((ι → ι) × Finset ι) * (Fintype.card ι *
        (L ^ (Fintype.card ι - 1) *
          K ^ (if Fintype.card ι ≤ 3 then 0 else Fintype.card ι / 2)))) := by
  refine tsum_le_card_mul _ (fun s q => lengthWeight (Z q t) * ∏ i ∈ Finset.univ.erase r,
    edge κ K ℓ s.2 i (Z q i - Z q (s.1 i)))
    (fun s => IsTree r s.1 ∧ 2 * (s.2.card + 1) ≤ Fintype.card ι ∧ r ∉ s.2)
    (fun q hq => ?_) fun s hs => ?_
  · have hqQ : q ∈ Q := Set.mem_of_indicator_ne_zero hq
    rw [Set.indicator_of_mem hqQ]
    obtain ⟨s, hs, h⟩ := exists_tree_bound hκ hK u v (Z q) (hiso q hqQ) (hconn q hqQ)
    exact ⟨s, hs, mul_le_mul_right h _⟩
  · obtain ⟨h1, h2, h3⟩ := hs
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    refine tsum_length_edges_le hL hK H h1 Z hZ h0 h3 t (exists_ne r) fun k hk => ?_
    have := Finset.card_pos.2 ⟨k, hk⟩
    split_ifs
    all_goals omega

end clusters

end PlanarDrift.FlowClusters
