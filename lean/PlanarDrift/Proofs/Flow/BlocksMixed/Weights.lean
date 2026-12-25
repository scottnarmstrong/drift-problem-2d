module

public import PlanarDrift.Proofs.Flow.BlocksMixed.Combi
public import PlanarDrift.Proofs.Flow.Diffusivity.Weights
public import PlanarDrift.Proofs.Flow.Bonds.Weights

/-! For `Flow.BlocksMixed.Stmt` (§7.6): the weight of a configuration with close blocks in terms
of the positions `y k` of the blocks only. The bonds inside a block are at most one, and the others
are given by the numbers `bondCount`. For three blocks two weights of a cycle are kept for one of
the two sums, and the factor `1 + |w|` goes to the other one. -/

public section

open PlanarDrift.FlowBonds (mul_weight_succ weight_le_one)
open PlanarDrift.FlowSeries (latticePoint_add weight_neg weight_sub_comm)

namespace PlanarDrift.FlowMixed

open FlowDiff

/-- The weight of a bond between the blocks `k` and `l`. -/
@[expose] noncomputable def blockBond {n : ℕ} (M : ℝ) (y : Fin n → Fin 2 → ℤ) (k l : Fin n) : ℝ :=
  if k = l then 1 else Bg.weight 1 (1 / 10) M (y k - y l)

/-- The weight of a configuration with close blocks. -/
theorem weight_close_le {m n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {M : ℝ} (hM : (ℓ : ℝ) ≤ M)
    {c : Fin (m + 1) → Fin n} {r : Fin n → Fin (m + 1)} (hr : ∀ k, c (r k) = k)
    {z : Fin (m + 1) → Fin 2 → ℤ} (hz : ∀ i j, c i = c j → ‖z i - z j‖ ≤ 2 * ℓ) :
    (1 + ‖latticePoint (z (Fin.last m))‖) * bondProd (Bg.weight 1 (1 / 10) M) z ≤
      (5 * ℓ * (27 * ℓ) ^ m) * ((1 + ‖latticePoint (z (r (c (Fin.last m))))‖) *
        ∏ j : Fin m, blockBond M (fun k => z (r k)) (c j.castSucc) (c j.succ)) := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 (i : Fin (m + 1)) : ‖z i - z (r (c i))‖ ≤ 2 * ℓ := hz _ _ (hr _).symm
  have h2 : 1 + ‖latticePoint (z (Fin.last m))‖ ≤
      5 * ℓ * (1 + ‖latticePoint (z (r (c (Fin.last m))))‖) := by
    have a1 := norm_add_le (latticePoint (z (r (c (Fin.last m)))))
      (latticePoint (z (Fin.last m) - z (r (c (Fin.last m)))))
    rw [← latticePoint_add, add_sub_cancel] at a1
    have a2 := norm_lattice_le (z (Fin.last m) - z (r (c (Fin.last m))))
    nlinarith [norm_nonneg (latticePoint (z (r (c (Fin.last m))))), h1 (Fin.last m)]
  have h3 : bondProd (Bg.weight 1 (1 / 10) M) z ≤ ∏ j : Fin m,
      (27 * ℓ * blockBond M (fun k => z (r k)) (c j.castSucc) (c j.succ)) := by
    refine Finset.prod_le_prod₀ (fun j _ => weight_nonneg' _ _ _ _) fun j _ => ?_
    by_cases h : c j.castSucc = c j.succ
    · rw [blockBond, ite_eq_left h]
      have := weight_le_one (a := 1) (by norm_num : (0 : ℝ) ≤ 1 / 10) (by linarith : 0 < M)
        (z j.castSucc - z j.succ)
      linarith
    · rw [blockBond, ite_eq_right h]
      refine weight_shift_le hℓ hM ?_
      rw [show z j.castSucc - z j.succ - (z (r (c j.castSucc)) - z (r (c j.succ))) =
        (z j.castSucc - z (r (c j.castSucc))) - (z j.succ - z (r (c j.succ))) by abel]
      linarith [norm_sub_le (z j.castSucc - z (r (c j.castSucc)))
        (z j.succ - z (r (c j.succ))), h1 j.castSucc, h1 j.succ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  refine (mul_le_mul h2 h3 (Finset.prod_nonneg fun _ _ => weight_nonneg' _ _ _ _)
    (by positivity)).trans (le_of_eq (by ring))

theorem prod_two {m : ℕ} (c : Fin (m + 1) → Fin 2) (M : ℝ) (y : Fin 2 → Fin 2 → ℤ) (h0 : y 0 = 0) :
    ∏ j : Fin m, blockBond M y (c j.castSucc) (c j.succ) =
      Bg.weight 1 (1 / 10) M (y 1) ^ bondCount c 0 1 := by
  rw [bondCount, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  generalize c j.castSucc = k
  generalize c j.succ = l
  fin_cases k <;> fin_cases l <;> simp [blockBond, h0, weight_neg]

theorem prod_three {m : ℕ} (c : Fin (m + 1) → Fin 3) (M : ℝ) (y : Fin 3 → Fin 2 → ℤ)
    (h0 : y 0 = 0) : ∏ j : Fin m, blockBond M y (c j.castSucc) (c j.succ) =
      Bg.weight 1 (1 / 10) M (y 1) ^ bondCount c 0 1 *
        Bg.weight 1 (1 / 10) M (y 2) ^ bondCount c 0 2 *
          Bg.weight 1 (1 / 10) M (y 1 - y 2) ^ bondCount c 1 2 := by
  rw [bondCount, bondCount, bondCount, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  generalize c j.castSucc = k
  generalize c j.succ = l
  fin_cases k <;> fin_cases l <;>
    simp [blockBond, h0, weight_neg, weight_sub_comm 1 _ M (y 2) (y 1)]

/-- Two blocks: the weight is at most the square of one bond. -/
theorem two_blocks_le {M : ℝ} (hM : 0 < M) (y : Fin 2 → Fin 2 → ℤ) (h0 : y 0 = 0) {k : Fin 2}
    {n : ℕ} (h : (k = 0 ∧ 2 ≤ n) ∨ (k = 1 ∧ 3 ≤ n)) :
    (1 + ‖latticePoint (y k)‖) * Bg.weight 1 (1 / 10) M (y 1) ^ n ≤
      Bg.weight 2 (1 / 10) M (y 1) := by
  have hκ : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have w0 := weight_nonneg' 1 (1 / 10) M (y 1)
  have w1 := weight_le_one (a := 1) hκ hM (y 1)
  have w2 := mul_weight_add 1 1 _ _ hκ hM (y 1)
  have w3 := mul_weight_succ 0 (1 / 10) M (y 1)
  have w4 := weight_le_one (a := 0) hκ hM (y 1)
  have hl : latticePoint 0 = 0 := by ext i; simp [latticePoint]
  rcases h with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · rw [h0, hl, norm_zero, add_zero, one_mul]
    refine (pow_le_pow_of_le_one w0 w1 hn).trans ?_
    rwa [pow_two]
  · calc _ ≤ (1 + ‖latticePoint (y 1)‖) * Bg.weight 1 (1 / 10) M (y 1) ^ 3 := by
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one w0 w1 hn
      _ = Bg.weight 0 (1 / 10) M (y 1) *
          (Bg.weight 1 (1 / 10) M (y 1) * Bg.weight 1 (1 / 10) M (y 1)) := by rw [← w3]; ring
      _ ≤ 1 * Bg.weight 2 (1 / 10) M (y 1) := by gcongr
      _ = _ := one_mul _

/-- The three trees on three blocks with the root `0`: the parents of the blocks. -/
@[expose] def parents (t : Fin 3) : Fin 3 → Fin 3 := ![![0, 0, 0], ![0, 0, 1], ![0, 2, 0]] t

/-- The weights on the edges of a tree, with the exponents `a` and `2 - a`. -/
@[expose] noncomputable def treeWeight (M : ℝ) (s : Fin 3 × Fin 3) (y : Fin 3 → Fin 2 → ℤ) : ℝ :=
  Bg.weight s.1 (1 / 10) M (y 1 - y (parents s.2 1)) *
    Bg.weight (2 - s.1) (1 / 10) M (y 2 - y (parents s.2 2))

/-- One bond takes the factor `1 + t`, and two weights of a cycle are left. -/
theorem cycle_le {A B C a₀ e₂ d₂ t : ℝ} {p q s : ℕ} (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B)
    (hB1 : B ≤ 1) (hC : 0 ≤ C) (hC1 : C ≤ 1) (ht : 0 ≤ t) (ha : (1 + t) * A = a₀)
    (hb : B * B ≤ e₂) (hd : C * C ≤ d₂) (hp : 1 ≤ p) (h : 2 ≤ q ∨ 2 ≤ s ∨ (1 ≤ q ∧ 1 ≤ s)) :
    (1 + t) * (A ^ p * B ^ q * C ^ s) ≤ a₀ * e₂ ∨ (1 + t) * (A ^ p * B ^ q * C ^ s) ≤ a₀ * d₂ := by
  have h1 : A ^ p ≤ A := pow_le_of_le_one hA hA1 (by omega)
  have ha0 : 0 ≤ a₀ := by rw [← ha]; positivity
  have key {x y : ℝ} (hx : 0 ≤ x) (h2 : B ^ q * C ^ s ≤ x) (h3 : x ≤ y) :
      (1 + t) * (A ^ p * B ^ q * C ^ s) ≤ a₀ * y := by
    calc _ = (1 + t) * A ^ p * (B ^ q * C ^ s) := by ring
      _ ≤ (1 + t) * A * y := by
        gcongr
        exact h2.trans h3
      _ = _ := by rw [ha]
  have q1 : B ^ q ≤ 1 := pow_le_one₀ hB hB1
  have s1 : C ^ s ≤ 1 := pow_le_one₀ hC hC1
  have q0 : 0 ≤ B ^ q := by positivity
  have s0 : 0 ≤ C ^ s := by positivity
  rcases h with h | h | ⟨h, h'⟩
  · have h2 := pow_le_pow_of_le_one hB hB1 h
    exact .inl (key (mul_nonneg hB hB) (by nlinarith) hb)
  · have h2 := pow_le_pow_of_le_one hC hC1 h
    exact .inr (key (mul_nonneg hC hC) (by nlinarith) hd)
  · have h2 : B ^ q ≤ B := pow_le_of_le_one hB hB1 (by omega)
    have h3 : C ^ s ≤ C := pow_le_of_le_one hC hC1 (by omega)
    have h4 : B ^ q * C ^ s ≤ B * C := mul_le_mul h2 h3 s0 hB
    rcases le_total B C with h5 | h5
    · exact .inr (key (mul_nonneg hC hC) (h4.trans (by gcongr)) hd)
    · exact .inl (key (mul_nonneg hB hB) (h4.trans (by gcongr)) hb)

/-- The factor `1 + t` is divided between two bonds, one of which has the exponent three. -/
theorem path_le {A C a₀ a₂ d₀ t t' t'' : ℝ} {p s : ℕ} (hA : 0 ≤ A) (hA1 : A ≤ 1) (hC : 0 ≤ C)
    (hC1 : C ≤ 1) (ht' : 0 ≤ t') (ht'' : 0 ≤ t'') (ht : t ≤ t' + t'')
    (ha : (1 + t') * A = a₀) (ha1 : a₀ ≤ 1) (h2 : A * A ≤ a₂) (hd : (1 + t'') * C = d₀)
    (hp : 3 ≤ p) (hs : 1 ≤ s) : (1 + t) * (A ^ p * C ^ s) ≤ 2 * (a₂ * d₀) := by
  have hCd : C ≤ d₀ := by rw [← hd]; exact le_mul_of_one_le_left hC (by linarith)
  have hd0 : 0 ≤ d₀ := hC.trans hCd
  have ha2 : 0 ≤ a₂ := (mul_nonneg hA hA).trans h2
  have ha0 : 0 ≤ a₀ := by rw [← ha]; positivity
  calc _ ≤ ((1 + t') + (1 + t'')) * (A ^ p * C ^ s) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ ((1 + t') + (1 + t'')) * (A ^ 3 * C) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_of_le_one hA hA1 hp)
        (pow_le_of_le_one hC hC1 (by omega)) (by positivity) (by positivity)) (by linarith)
    _ = a₀ * (A * A) * C + A * (A * A) * d₀ := by rw [← ha, ← hd]; ring
    _ ≤ 1 * a₂ * d₀ + 1 * a₂ * d₀ := by gcongr
    _ = _ := by ring

theorem drop_mid {A B C : ℝ} {p q s : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hC : 0 ≤ C) :
    A ^ p * B ^ q * C ^ s ≤ A ^ p * C ^ s := by
  gcongr
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hB hB1)

/-- Three blocks: the weight is at most that of a tree, with the exponents `(0,2)`, `(1,1)` or
`(2,0)`. -/
theorem three_blocks_le {M : ℝ} (hM : 0 < M) (y : Fin 3 → Fin 2 → ℤ) (h0 : y 0 = 0) {k : Fin 3}
    {p q s : ℕ} (h : (k = 0 ∧ 1 ≤ p ∧ (1 ≤ q ∨ 1 ≤ s)) ∨
      (k = 1 ∧ 1 ≤ p ∧ (2 ≤ q ∨ 2 ≤ s ∨ (1 ≤ q ∧ 1 ≤ s))) ∨
      (k = 2 ∧ ((1 ≤ q ∧ (2 ≤ p ∨ 2 ≤ s ∨ (1 ≤ p ∧ 1 ≤ s))) ∨ (3 ≤ p ∧ 1 ≤ s) ∨
        (1 ≤ p ∧ 3 ≤ s)))) :
    ∃ t, (1 + ‖latticePoint (y k)‖) * (Bg.weight 1 (1 / 10) M (y 1) ^ p *
      Bg.weight 1 (1 / 10) M (y 2) ^ q * Bg.weight 1 (1 / 10) M (y 1 - y 2) ^ s) ≤
        2 * treeWeight M t y := by
  have hκ : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hl : latticePoint 0 = 0 := by ext i; simp [latticePoint]
  -- the trees
  have t11 : treeWeight M (1, 0) y = Bg.weight 1 (1 / 10) M (y 1) *
      Bg.weight 1 (1 / 10) M (y 2) := by simp [treeWeight, parents, h0]
  have t11' : treeWeight M (1, 1) y = Bg.weight 1 (1 / 10) M (y 1) *
      Bg.weight 1 (1 / 10) M (y 1 - y 2) := by
    simp [treeWeight, parents, h0, weight_sub_comm 1 _ M (y 2) (y 1)]
  have t02 : treeWeight M (0, 0) y = Bg.weight 0 (1 / 10) M (y 1) *
      Bg.weight 2 (1 / 10) M (y 2) := by simp [treeWeight, parents, h0]
  have t02' : treeWeight M (0, 1) y = Bg.weight 0 (1 / 10) M (y 1) *
      Bg.weight 2 (1 / 10) M (y 1 - y 2) := by
    simp [treeWeight, parents, h0, weight_sub_comm 2 _ M (y 2) (y 1)]
  have t20 : treeWeight M (2, 0) y = Bg.weight 2 (1 / 10) M (y 1) *
      Bg.weight 0 (1 / 10) M (y 2) := by simp [treeWeight, parents, h0]
  have t20' : treeWeight M (2, 1) y = Bg.weight 2 (1 / 10) M (y 1) *
      Bg.weight 0 (1 / 10) M (y 1 - y 2) := by
    simp [treeWeight, parents, h0, weight_sub_comm 0 _ M (y 2) (y 1)]
  have t20'' : treeWeight M (2, 2) y = Bg.weight 2 (1 / 10) M (y 1 - y 2) *
      Bg.weight 0 (1 / 10) M (y 2) := by simp [treeWeight, parents, h0]
  have tri : ‖latticePoint (y 2)‖ ≤ ‖latticePoint (y 1)‖ + ‖latticePoint (y 1 - y 2)‖ := by
    have := norm_sub_le (latticePoint (y 1)) (latticePoint (y 1 - y 2))
    rwa [sub_eq_add_neg (latticePoint (y 1)), ← FlowBonds.latticePoint_neg, ← latticePoint_add,
      show y 1 + -(y 1 - y 2) = y 2 by abel] at this
  have b0 (x) := weight_nonneg' 1 (1 / 10) M x
  have b1 (x) := weight_le_one (a := 1) hκ hM x
  have b2 (x) := mul_weight_add 1 1 _ _ hκ hM x
  have b3 (x) := mul_weight_succ 0 (1 / 10) M x
  have b4 (x) := weight_le_one (a := 0) hκ hM x
  have b5 (a x) := weight_nonneg' a (1 / 10) M x
  have b7 (x) := norm_nonneg (latticePoint x)
  have up {x : ℝ} {t} (h : x ≤ treeWeight M t y) : x ≤ 2 * treeWeight M t y := by
    have : 0 ≤ treeWeight M t y := mul_nonneg (b5 _ _) (b5 _ _)
    linarith
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hA := pow_le_of_le_one (b0 (y 1)) (b1 (y 1)) (by omega : p ≠ 0)
    have hB := pow_le_one₀ (n := q) (b0 (y 2)) (b1 (y 2))
    have hC := pow_le_one₀ (n := s) (b0 (y 1 - y 2)) (b1 (y 1 - y 2))
    have hB0 := pow_nonneg (b0 (y 2)) q
    have hC0 := pow_nonneg (b0 (y 1 - y 2)) s
    rw [h0, hl, norm_zero, add_zero, one_mul, mul_assoc]
    rcases h2 with h2 | h2
    · have hB' := pow_le_of_le_one (b0 (y 2)) (b1 (y 2)) (by omega : q ≠ 0)
      refine ⟨(1, 0), up ?_⟩
      rw [t11]
      exact mul_le_mul hA ((mul_le_of_le_one_right hB0 hC).trans hB') (mul_nonneg hB0 hC0) (b0 _)
    · have hC' := pow_le_of_le_one (b0 (y 1 - y 2)) (b1 (y 1 - y 2)) (by omega : s ≠ 0)
      refine ⟨(1, 1), up ?_⟩
      rw [t11']
      exact mul_le_mul hA ((mul_le_of_le_one_left hC0 hB).trans hC') (mul_nonneg hB0 hC0) (b0 _)
  · rcases cycle_le (b0 (y 1)) (b1 _) (b0 (y 2)) (b1 _) (b0 (y 1 - y 2)) (b1 _) (b7 (y 1)) (b3 _)
      (b2 _) (b2 _) h1 h2 with h3 | h3
    · exact ⟨(0, 0), up (h3.trans_eq t02.symm)⟩
    · exact ⟨(0, 1), up (h3.trans_eq t02'.symm)⟩
  · have e := mul_comm (Bg.weight 1 (1 / 10) M (y 1) ^ p) (Bg.weight 1 (1 / 10) M (y 2) ^ q)
    rw [e]
    rcases cycle_le (b0 (y 2)) (b1 _) (b0 (y 1)) (b1 _) (b0 (y 1 - y 2)) (b1 _) (b7 (y 2)) (b3 _)
      (b2 _) (b2 _) h1 h2 with h3 | h3
    · exact ⟨(2, 0), up (h3.trans_eq ((mul_comm _ _).trans t20.symm))⟩
    · exact ⟨(2, 2), up (h3.trans_eq ((mul_comm _ _).trans t20''.symm))⟩
  · refine ⟨(2, 1), (mul_le_mul_of_nonneg_left (drop_mid (b0 (y 1)) (b0 (y 2)) (b1 _)
      (b0 (y 1 - y 2))) (add_nonneg zero_le_one (b7 _))).trans ?_⟩
    rw [t20']
    exact path_le (b0 _) (b1 _) (b0 _) (b1 _) (b7 _) (b7 _) tri (b3 _) (b4 _) (b2 _) (b3 _) h1 h2
  · refine ⟨(0, 1), (mul_le_mul_of_nonneg_left (drop_mid (b0 (y 1)) (b0 (y 2)) (b1 _)
      (b0 (y 1 - y 2))) (add_nonneg zero_le_one (b7 _))).trans ?_⟩
    rw [t02', mul_comm (_ ^ p), mul_comm (Bg.weight 0 _ _ _)]
    exact path_le (b0 _) (b1 _) (b0 _) (b1 _) (b7 _) (b7 _) (tri.trans_eq (add_comm _ _)) (b3 _)
      (b4 _) (b2 _) (b3 _) h2 h1

end PlanarDrift.FlowMixed
