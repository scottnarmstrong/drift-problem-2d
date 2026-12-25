module

public import PlanarDrift.Proofs.Flow.Clusters.Isolated
public import PlanarDrift.Proofs.Flow.Clusters.Weights
public import PlanarDrift.Proofs.Flow.Clusters.Trees

/-! Four corrections (§7.5): either all points are close to each other, or one of them is
isolated, or they are divided in two pairs with a distance larger than `ℓ`; in the last case only
the pairing given by the two pairs has an expectation different from zero. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowClusters

/-! ### Sums over the pairings -/

section finsum

variable {T V : Type*} [NormedAddCommGroup V] {p : T → Prop} {f : T → V}

private theorem finsum_prop_zero {q : Prop} {x : V} (h : q → x = 0) : ∑ᶠ _ : q, x = 0 := by
  by_cases hq : q
  · have := uniqueProp hq
    rw [finsum_unique]
    exact h hq
  · have : IsEmpty q := ⟨hq⟩
    exact finsum_of_isEmpty _

theorem finsum_letters_zero (h : ∀ c, p c → f c = 0) : ∑ᶠ (c : T) (_ : p c), f c = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun c => finsum_prop_zero (h c)

theorem finsum_letters_single {c₀ : T} (h₀ : p c₀) (h : ∀ c, p c → c ≠ c₀ → f c = 0) :
    ∑ᶠ (c : T) (_ : p c), f c = f c₀ := by
  refine (finsum_eq_single (fun c => ∑ᶠ _ : p c, f c) c₀ fun c hc =>
    finsum_prop_zero fun hp => h c hp hc).trans ?_
  have := uniqueProp h₀
  exact finsum_unique _

theorem norm_finsum_letters_le [Fintype T] {M : ℝ} (hM : 0 ≤ M) (h : ∀ c, ‖f c‖ ≤ M) :
    ‖∑ᶠ (c : T) (_ : p c), f c‖ ≤ Fintype.card T * M := by
  rw [finsum_eq_sum_of_fintype]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => M) fun c _ => ?_).trans
    (by simp))
  by_cases hc : p c
  · have := uniqueProp hc
    rw [finsum_unique]
    exact h c
  · rw [finsum_prop_zero fun hp => absurd hp hc, norm_zero]
    exact hM

end finsum

/-! ### The positions of four points -/

section four

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem walk_le {ℓ : ℕ} {z : ι → Fin 2 → ℤ} {i j : ι} (w : (clusterGraph ℓ z).Walk i j) :
    ‖z i - z j‖ ≤ w.length * ℓ := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rename_i a b c
    have h1 : ‖z a - z b‖ ≤ ℓ := by
      rcases (SimpleGraph.fromRel_adj _ _ _).1 h with ⟨-, h | h⟩
      · exact h
      · rwa [norm_sub_rev]
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [norm_sub_le_norm_sub_add_norm_sub (z a) (z b) (z c)]

/-- The positions of four points. -/
theorem four_cases (h4 : Fintype.card ι = 4) (r : ι) (ℓ : ℕ) (z : ι → Fin 2 → ℤ) :
    (∀ i j, ‖z i - z j‖ ≤ 3 * ℓ) ∨ (∃ i, ∀ j ≠ i, (ℓ : ℝ) < ‖z i - z j‖) ∨
      ∃ c : ι → Bool, c r = false ∧ Fintype.card {i // c i = true} = 2 ∧
        ∀ i j, c i ≠ c j → (ℓ : ℝ) < ‖z i - z j‖ := by
  classical
  set G := clusterGraph ℓ z with hG
  set S : Finset ι := Finset.univ.filter (G.Reachable r) with hS
  have mem : ∀ i, i ∈ S ↔ G.Reachable r i := fun i => by simp [hS]
  have hr : r ∈ S := (mem r).2 (SimpleGraph.Reachable.refl r)
  have far : ∀ i j, i ∈ S → j ∉ S → (ℓ : ℝ) < ‖z i - z j‖ := by
    intro i j hi hj
    by_contra h
    refine hj ((mem j).2 (((mem i).1 hi).trans (SimpleGraph.Adj.reachable ?_)))
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hj (h ▸ hi), .inl (not_lt.1 h)⟩
  have far' : ∀ i j, i ∉ S → j ∈ S → (ℓ : ℝ) < ‖z i - z j‖ := fun i j hi hj => by
    rw [norm_sub_rev]; exact far j i hj hi
  have hcard : S.card + Sᶜ.card = 4 := by rw [Finset.card_add_card_compl, h4]
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨r, hr⟩
  rcases (by omega : S.card = 4 ∨ S.card = 1 ∨ Sᶜ.card = 1 ∨ Sᶜ.card = 2) with h | h | h | h
  · left
    have hu : S = Finset.univ := (Finset.card_eq_iff_eq_univ S).1 (by omega)
    intro i j
    have hi := (mem i).1 (hu ▸ Finset.mem_univ i)
    have hj := (mem j).1 (hu ▸ Finset.mem_univ j)
    obtain ⟨w⟩ := hi.symm.trans hj
    have h1 := w.toPath.2.length_lt
    have h2 : (((w.toPath : G.Walk i j).length : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast (by omega : (w.toPath : G.Walk i j).length ≤ 3)
    exact (walk_le _).trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  · right; left
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    exact ⟨a, fun j hj => far a j (by simp [ha]) (by simpa [ha] using hj)⟩
  · right; left
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    have h1 : ∀ j, j ∉ S ↔ j = a := fun j => by
      rw [← Finset.mem_compl, ha, Finset.mem_singleton]
    exact ⟨a, fun j hj => far' a j ((h1 a).2 rfl) (not_not.1 fun h => hj ((h1 j).1 h))⟩
  · right; right
    refine ⟨fun i => decide (i ∉ S), by simp [hr], ?_, fun i j hij => ?_⟩
    · rw [Fintype.card_subtype]
      convert h using 2
      ext i; simp
    · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp [hi, hj] at hij
      · exact far i j hi hj
      · exact far' i j hi hj
      · simp [hi, hj] at hij

/-- Two different divisions of four points in two pairs: some point has a partner in the one which
is not its partner in the other. -/
theorem exists_separated (h4 : Fintype.card ι = 4) {r : ι} {c c₀ : ι → Bool} (hr : c r = false)
    (hr₀ : c₀ r = false) (hc : Fintype.card {i // c i = true} = 2)
    (hc₀ : Fintype.card {i // c₀ i = true} = 2) (hne : c ≠ c₀) :
    ∃ i, ∀ j ≠ i, c j = c i → c₀ i ≠ c₀ j := by
  rw [Fintype.card_subtype] at hc hc₀
  set S := Finset.univ.filter fun i => c i = true with hS
  set S₀ := Finset.univ.filter fun i => c₀ i = true with hS₀
  have mem : ∀ i, i ∈ S ↔ c i = true := fun i => by simp [hS]
  have mem₀ : ∀ i, i ∈ S₀ ↔ c₀ i = true := fun i => by simp [hS₀]
  have hnot : ¬S ⊆ S₀ := fun h => hne (by
    have h1 := Finset.eq_of_subset_of_card_le h (by omega)
    funext i
    rw [Bool.eq_iff_iff, ← mem, ← mem₀, h1])
  obtain ⟨i, hi, hi₀⟩ := Finset.not_subset.1 hnot
  refine ⟨i, fun j hj hji h => ?_⟩
  have hjS : j ∈ S := (mem j).2 (hji.trans ((mem i).1 hi))
  have hj₀ : j ∉ S₀ := fun h' => hi₀ ((mem₀ i).2 (h.trans ((mem₀ j).1 h')))
  have hsub : ({i, j} : Finset ι) = S := Finset.eq_of_subset_of_card_le (by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hi
    · rwa [Finset.mem_singleton.1 hs]) (by rw [Finset.card_pair hj.symm]; omega)
  have hdis : Disjoint S S₀ := by
    rw [← hsub, Finset.disjoint_left]
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hi₀
    · rwa [Finset.mem_singleton.1 hs]
  have hu : S ∪ S₀ = Finset.univ := (Finset.card_eq_iff_eq_univ _).1 (by
    rw [Finset.card_union_of_disjoint hdis]; omega)
  have : r ∈ S ∪ S₀ := hu ▸ Finset.mem_univ r
  rcases Finset.mem_union.1 this with h | h
  · simp [(mem r).1 h] at hr
  · simp [(mem₀ r).1 h] at hr₀

/-- Every letter occurs twice. -/
theorem no_third (h4 : Fintype.card ι = 4) {c : ι → Bool}
    (hc : Fintype.card {i // c i = true} = 2) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (h1 : c i = c j) : c i ≠ c k := by
  intro h2
  rw [Fintype.card_subtype] at hc
  have h3 : ({i, j, k} : Finset ι).card = 3 := Finset.card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩
  have h5 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    fun i => c i = true
  rw [Finset.card_univ] at h5
  cases hci : c i with
  | true =>
    have : ({i, j, k} : Finset ι) ⊆ Finset.univ.filter fun i => c i = true := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rw [Finset.mem_filter]
      rcases hs with rfl | rfl | rfl
      · exact ⟨Finset.mem_univ _, hci⟩
      · exact ⟨Finset.mem_univ _, h1.symm.trans hci⟩
      · exact ⟨Finset.mem_univ _, h2.symm.trans hci⟩
    have := Finset.card_le_card this
    omega
  | false =>
    have : ({i, j, k} : Finset ι) ⊆ Finset.univ.filter fun i => ¬c i = true := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rw [Finset.mem_filter, Bool.not_eq_true]
      rcases hs with rfl | rfl | rfl
      · exact ⟨Finset.mem_univ _, hci⟩
      · exact ⟨Finset.mem_univ _, h1.symm.trans hci⟩
      · exact ⟨Finset.mem_univ _, h2.symm.trans hci⟩
    have := Finset.card_le_card this
    omega

end four

/-! ### The sum over the positions in one cluster -/

/-- The sum over the positions of four points at distances at most `3ℓ`. -/
theorem exists_near_sum : ∃ C : ℕ, ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ (P ι : Type) [Fintype ι] [DecidableEq ι],
    Fintype.card ι = 4 → ∀ (r : ι) (Z : P → ι → Fin 2 → ℤ), Function.Injective Z →
    (∀ q, Z q r = 0) → ∀ (g : P → ℝ≥0∞) (R : ℝ), 0 ≤ R →
    (∀ q, g q ≠ 0 → (∀ i j, ‖Z q i - Z q j‖ ≤ 3 * ℓ) ∧ g q ≤ ENNReal.ofReal (ℓ * R)) →
    ∑' q, g q ≤ ENNReal.ofReal (C * (ℓ : ℝ) ^ C * R) := by
  obtain ⟨a, ha, H⟩ := exists_edge_sums 1 one_pos
  refine ⟨a ^ 3 * 27 ^ a + (3 * a + 1), ?_⟩
  intro ℓ hℓ P ι _ _ h4 r Z hZ h0 g R hR hg
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hn := (H 1 (3 * ℓ) le_rfl (by omega)).2.2.1
  have htree : IsTree r fun _ : ι => r :=
    ⟨rfl, fun i => if i = r then 0 else 1, fun i hi => by simp [hi]⟩
  have hsum := tsum_tree_le htree Z hZ h0 fun _ => near (3 * ℓ)
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, h4]
    at hsum
  calc ∑' q, g q ≤ ∑' q, ENNReal.ofReal (ℓ * R) *
        ∏ i ∈ Finset.univ.erase r, near (3 * ℓ) (Z q i - Z q r) := by
        refine ENNReal.tsum_le_tsum fun q => ?_
        by_cases hq : g q = 0
        · rw [hq]; exact zero_le
        · obtain ⟨h1, h2⟩ := hg q hq
          rw [Finset.prod_eq_one fun i _ => near_eq (by simpa using h1 i r), mul_one]
          exact h2
    _ ≤ ENNReal.ofReal (ℓ * R) *
        ENNReal.ofReal (a * ((3 * ℓ : ℕ) : ℝ) ^ a) ^ (4 - 1) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact hsum.trans (pow_le_pow_left' hn _)
    _ = ENNReal.ofReal ((a ^ 3 * 27 ^ a : ℕ) * (ℓ : ℝ) ^ (3 * a + 1) * R) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        rw [show (27 : ℝ) = 3 ^ 3 by norm_num, mul_pow (3 : ℝ), ← pow_mul (3 : ℝ) 3 a,
          mul_pow (a : ℝ), mul_pow ((3 : ℝ) ^ a), ← pow_mul, ← pow_mul, pow_add, pow_one,
          mul_comm a 3]
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr ?_ * ?_ * R
        · exact_mod_cast Nat.le_add_right _ _
        · exact pow_le_pow_right₀ hℓ' (Nat.le_add_left _ _)

end PlanarDrift.FlowClusters
