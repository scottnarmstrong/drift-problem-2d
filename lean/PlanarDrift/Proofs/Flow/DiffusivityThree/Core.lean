module

public import PlanarDrift.Proofs.Flow.DiffusivityThree.Real

/-! The sum over the number of corrections in `Flow.DiffusivityThree.Stmt`, §7.6, as a
statement on real numbers: `a k m` is the term of the chains with `m+1` corrections at the length
`k`, and `S k` is the sum of the series. -/

public section

open Set Real

namespace PlanarDrift.FlowDiffThree

open FlowDiff

/-- The three pairs of lengths `K/j`, `K'/j`. -/
theorem pair_mem {K K' j : ℝ} (hK4 : 4 ≤ K) (hKK : K ≤ K') (hK2 : K' ≤ 2 * K)
    (hj : j = 1 ∨ j = 2 ∨ j = 4) : 1 ≤ K / j ∧ K / j ≤ K' / j ∧ K' / j ≤ 2 * (K / j) ∧
      K' / j ≤ K' ∧ K / 4 ≤ K / j ∧ K / j ≤ K := by
  rcases hj with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem inv_le_four {K k : ℝ} (hK : 0 < K) (hk : K / 4 ≤ k) : k⁻¹ ≤ 4 * K⁻¹ := by
  calc k⁻¹ ≤ (K / 4)⁻¹ := inv_anti₀ (by positivity) hk
    _ = _ := by rw [inv_div, div_eq_mul_inv]

theorem inv_pow_le_four {K k : ℝ} (hK : 0 < K) (hk : K / 4 ≤ k) (n : ℕ) :
    (k ^ n)⁻¹ ≤ 4 ^ n * (K ^ n)⁻¹ := by
  have h0 : 0 ≤ k⁻¹ := inv_nonneg.2 (le_trans (by positivity) hk)
  rw [← inv_pow k, ← inv_pow K, ← mul_pow]
  exact pow_le_pow_left₀ h0 (inv_le_four hK hk) n

theorem gamma_mem {k : ℝ} (hk : 1 ≤ k) : 0 ≤ 1 - (k ^ 2)⁻¹ ∧ 1 - (k ^ 2)⁻¹ ≤ 1 := by
  have h1 : (k ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hk)
  have h2 : 0 ≤ (k ^ 2)⁻¹ := by positivity
  constructor <;> linarith

theorem abs_gamma_mul_le {k : ℝ} (hk : 1 ≤ k) (n : ℕ) (y : ℝ) :
    |(1 - (k ^ 2)⁻¹) ^ n * y| ≤ |y| := by
  obtain ⟨h0, h1⟩ := gamma_mem hk
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
  exact mul_le_of_le_one_left (abs_nonneg y) (pow_le_one₀ h0 h1)

/-- Three corrections: the size `ε³` and the difference `ε³ k⁻²` suffice. -/
theorem three_corrections {K K' ε Lt : ℝ} {a : ℝ → ℝ} (hK4 : 4 ≤ K) (hKK : K ≤ K')
    (hK2 : K' ≤ 2 * K) (hε : 0 ≤ ε) (hLt : 0 ≤ Lt)
    (hT : ∀ k k' : ℝ, 1 ≤ k → k ≤ k' → k' ≤ 2 * k → k' ≤ K' →
      |a k| ≤ Lt * ε ^ 3 ∧ |a k' - a k| ≤ Lt * ε ^ 3 * (k ^ 2)⁻¹) :
    |three (fun k => (1 - (k ^ 2)⁻¹) ^ 2 * a k) K' -
        three (fun k => (1 - (k ^ 2)⁻¹) ^ 2 * a k) K| ≤ 160 * Lt * (ε ^ 3 * (K ^ 2)⁻¹) := by
  have hK0 : 0 < K := by linarith
  have key := abs_three_diff_le (fun k => (1 - (k ^ 2)⁻¹) ^ 2 * a k) (K := K) (K' := K')
    (B := 80 * Lt * (ε ^ 3 * (K ^ 2)⁻¹)) (μ := 0) fun j hj => ?_
  · rw [mul_zero, add_zero] at key
    exact key.trans (le_of_eq (by ring))
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := pair_mem hK4 hKK hK2 hj
  obtain ⟨q1, q2⟩ := hT _ _ p1 p2 p3 p4
  have i2 := inv_pow_le_four hK0 p5 2
  have t1 : ((K / j) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ p1)
  have tt : ((K' / j) ^ 2)⁻¹ ≤ ((K / j) ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) p2 2)
  have t0 : 0 ≤ ((K' / j) ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  have q3 := abs_gamma_le (a := a (K / j)) (a' := a (K' / j)) (μ := 0) 2 t0 tt t1
  rw [add_zero, add_zero] at q3
  rw [add_zero]
  refine q3.trans ?_
  generalize ((K / j) ^ 2)⁻¹ = t at *
  have t0' : 0 ≤ t := t0.trans tt
  have P : 0 ≤ Lt * ε ^ 3 := mul_nonneg hLt (pow_nonneg hε 3)
  have q4 : |a (K' / j) - a (K / j)| ≤ Lt * ε ^ 3 := q2.trans (mul_le_of_le_one_right P t1)
  calc _ ≤ Lt * ε ^ 3 * t + (2 : ℕ) * t * (Lt * ε ^ 3) + (2 : ℕ) * t * (Lt * ε ^ 3) := by
        gcongr
    _ = 5 * (Lt * ε ^ 3) * t := by push_cast; ring
    _ ≤ 5 * (Lt * ε ^ 3) * (4 ^ 2 * (K ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left i2 (mul_nonneg (by norm_num) P)
    _ = _ := by ring

/-- Four corrections at one pair of lengths, with the factor `γ³`. -/
theorem four_pair {K k k' ε c lam Ld Lf L3 : ℝ} {a a' : ℝ} (hK : 0 < K) (hk1 : 1 ≤ k)
    (hkk : k ≤ k') (hkK : k ≤ K) (hk4 : K / 4 ≤ k) (hε : 0 ≤ ε) (hLd : 0 ≤ Ld)
    (hLf : 0 ≤ Lf) (hL3 : 0 ≤ L3) (ha : |a| ≤ L3 * ε ^ 4) (ha' : |a'| ≤ L3 * ε ^ 4)
    (hd : |a' - a + c * lam| ≤
      Ld * (ε ^ 4 * (k ^ 2)⁻¹) + Lf * (ε ^ 4 * k⁻¹ + ε ^ 5 * k)) :
    |(1 - (k' ^ 2)⁻¹) ^ 3 * a' - (1 - (k ^ 2)⁻¹) ^ 3 * a + c * lam| ≤
      4 * (Ld + Lf + 9 * L3) * (ε ^ 4 * K⁻¹ + ε ^ 5 * K) := by
  have t1 : (k ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hk1)
  have tt : (k' ^ 2)⁻¹ ≤ (k ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) hkk 2)
  have t0 : 0 ≤ (k' ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  have t2 : (k ^ 2)⁻¹ ≤ k⁻¹ := inv_anti₀ (by linarith) (le_self_pow₀ hk1 two_ne_zero)
  refine (abs_gamma_le (a := a) (a' := a') (μ := c * lam) 3 t0 tt t1).trans ?_
  have i1 := inv_le_four hK hk4
  generalize (k ^ 2)⁻¹ = t at *
  have t0' : 0 ≤ t := t0.trans tt
  have k0 : 0 ≤ k⁻¹ := t0'.trans t2
  have kk : 0 ≤ k := le_trans zero_le_one hk1
  have u1 : ε ^ 4 * t ≤ ε ^ 4 * k⁻¹ + ε ^ 5 * k :=
    (mul_le_mul_of_nonneg_left t2 (pow_nonneg hε 4)).trans
      (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hε 5) kk))
  have u2 : ε ^ 4 * k⁻¹ + ε ^ 5 * k ≤ 4 * (ε ^ 4 * K⁻¹ + ε ^ 5 * K) := by
    have v1 : ε ^ 4 * k⁻¹ ≤ 4 * (ε ^ 4 * K⁻¹) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left i1 (pow_nonneg hε 4)
    have v2 : ε ^ 5 * k ≤ ε ^ 5 * K := mul_le_mul_of_nonneg_left hkK (pow_nonneg hε 5)
    have v3 : 0 ≤ ε ^ 5 * K := mul_nonneg (pow_nonneg hε 5) hK.le
    linarith only [v1, v2, v3]
  have Yn : 0 ≤ ε ^ 4 * k⁻¹ + ε ^ 5 * k :=
    add_nonneg (mul_nonneg (pow_nonneg hε 4) k0) (mul_nonneg (pow_nonneg hε 5) kk)
  have q4 : |a' - a| ≤ 2 * (L3 * ε ^ 4) := (abs_sub _ _).trans (by linarith only [ha, ha'])
  have q6 : |a' - a + c * lam| ≤ (Ld + Lf) * (ε ^ 4 * k⁻¹ + ε ^ 5 * k) := by
    rw [add_mul]
    exact hd.trans (add_le_add_left (mul_le_mul_of_nonneg_left u1 hLd) _)
  have q7 : (3 : ℕ) * t * |a' - a| ≤ 6 * L3 * (ε ^ 4 * k⁻¹ + ε ^ 5 * k) := by
    calc _ ≤ (3 : ℕ) * t * (2 * (L3 * ε ^ 4)) := by gcongr
      _ = 6 * L3 * (ε ^ 4 * t) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left u1 (mul_nonneg (by norm_num) hL3)
  have q8 : (3 : ℕ) * t * |a| ≤ 3 * L3 * (ε ^ 4 * k⁻¹ + ε ^ 5 * k) := by
    calc _ ≤ (3 : ℕ) * t * (L3 * ε ^ 4) := by gcongr
      _ = 3 * L3 * (ε ^ 4 * t) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left u1 (mul_nonneg (by norm_num) hL3)
  have Λn : 0 ≤ Ld + Lf + 9 * L3 := by positivity
  calc _ ≤ (Ld + Lf + 9 * L3) * (ε ^ 4 * k⁻¹ + ε ^ 5 * k) :=
        (add_le_add (add_le_add q6 q7) q8).trans (le_of_eq (by ring))
    _ ≤ (Ld + Lf + 9 * L3) * (4 * (ε ^ 4 * K⁻¹ + ε ^ 5 * K)) :=
        mul_le_mul_of_nonneg_left u2 Λn
    _ = _ := by ring

/-- Five to thirty-nine corrections: the sizes `ε⁵ k` suffice. -/
theorem high_corrections {K K' ε Lh : ℝ} {a : ℝ → ℝ} (n : ℕ) (hK4 : 4 ≤ K) (hKK : K ≤ K')
    (hK2 : K' ≤ 2 * K) (hε : 0 ≤ ε) (hLh : 0 ≤ Lh)
    (hH : ∀ k : ℝ, 1 ≤ k → k ≤ K' → |a k| ≤ Lh * ε ^ 5 * k) :
    |three (fun k => (1 - (k ^ 2)⁻¹) ^ n * a k) K' -
        three (fun k => (1 - (k ^ 2)⁻¹) ^ n * a k) K| ≤ 8 * Lh * (ε ^ 5 * K) := by
  have key : ∀ k : ℝ, 1 ≤ k → k ≤ K' → |(1 - (k ^ 2)⁻¹) ^ n * a k| ≤ Lh * ε ^ 5 * (2 * K) :=
    fun k hk hk' => (abs_gamma_mul_le hk n _).trans ((hH k hk hk').trans
      (mul_le_mul_of_nonneg_left (hk'.trans hK2) (mul_nonneg hLh (pow_nonneg hε 5))))
  have h := abs_three_diff_le (fun k => (1 - (k ^ 2)⁻¹) ^ n * a k) (K := K) (K' := K')
    (B := 4 * Lh * (ε ^ 5 * K)) (μ := 0) fun j hj => ?_
  · rw [mul_zero, add_zero] at h
    exact h.trans (le_of_eq (by ring))
  obtain ⟨p1, p2, p3, p4, -, -⟩ := pair_mem hK4 hKK hK2 hj
  rw [add_zero]
  refine (abs_sub _ _).trans ?_
  exact (add_le_add (key _ (p1.trans p2) p4) (key _ p1 (p2.trans p4))).trans (le_of_eq (by ring))

/-- Forty corrections and more: a geometric series. -/
theorem tail_corrections {K K' q : ℝ} {a : ℝ → ℝ} (n m : ℕ) (hK4 : 4 ≤ K) (hKK : K ≤ K')
    (hK2 : K' ≤ 2 * K) (hH : ∀ k : ℝ, 1 ≤ k → k ≤ K' → |a k| ≤ q ^ m) :
    |three (fun k => (1 - (k ^ 2)⁻¹) ^ n * a k) K' -
        three (fun k => (1 - (k ^ 2)⁻¹) ^ n * a k) K| ≤ 4 * q ^ m := by
  have key : ∀ k : ℝ, 1 ≤ k → k ≤ K' → |(1 - (k ^ 2)⁻¹) ^ n * a k| ≤ q ^ m :=
    fun k hk hk' => (abs_gamma_mul_le hk n _).trans (hH k hk hk')
  have h := abs_three_diff_le (fun k => (1 - (k ^ 2)⁻¹) ^ n * a k) (K := K) (K' := K')
    (B := 2 * q ^ m) (μ := 0) fun j hj => ?_
  · rw [mul_zero, add_zero] at h
    exact h.trans (le_of_eq (by ring))
  obtain ⟨p1, p2, p3, p4, -, -⟩ := pair_mem hK4 hKK hK2 hj
  rw [add_zero, two_mul]
  exact (abs_sub _ _).trans (add_le_add (key _ (p1.trans p2) p4) (key _ p1 (p2.trans p4)))

/-- The contribution of the mean: `three` kills `k⁻²` and the constant cancels between `K` and
`K'`. -/
theorem abs_three_mean_le {K K' ε Lm c₀ c₁ : ℝ} {M : ℝ → ℝ} (hK4 : 4 ≤ K) (hKK : K ≤ K')
    (hK2 : K' ≤ 2 * K) (hLm : 0 ≤ Lm)
    (hM : ∀ k : ℝ, 1 ≤ k → k ≤ K' → |M k - c₀ - c₁ * (k ^ 2)⁻¹| ≤ Lm * ε ^ 2 * (k ^ 4)⁻¹) :
    |three M K' - three M K| ≤ 1024 * Lm * (ε ^ 2 * (K ^ 4)⁻¹) := by
  have hK0 : 0 < K := by linarith
  have e1 : ∀ t : ℝ, t ≠ 0 →
      three M t = three (fun k => M k - c₀ - c₁ * (k ^ 2)⁻¹) t + 9 / 16 * c₀ := by
    intro t ht
    simp only [three, smul_eq_mul]
    field_simp
    ring
  have h := abs_three_diff_le (fun k => M k - c₀ - c₁ * (k ^ 2)⁻¹) (K := K) (K' := K')
    (B := 512 * Lm * (ε ^ 2 * (K ^ 4)⁻¹)) (μ := 0) fun j hj => ?_
  · rw [mul_zero, add_zero] at h
    rw [e1 K' (by linarith), e1 K hK0.ne', add_sub_add_right_eq_sub]
    exact h.trans (le_of_eq (by ring))
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := pair_mem hK4 hKK hK2 hj
  have key : ∀ k : ℝ, K / 4 ≤ k → 1 ≤ k → k ≤ K' →
      |M k - c₀ - c₁ * (k ^ 2)⁻¹| ≤ 256 * Lm * (ε ^ 2 * (K ^ 4)⁻¹) := by
    intro k hk hk1 hk'
    refine (hM k hk1 hk').trans ?_
    calc _ ≤ Lm * ε ^ 2 * (4 ^ 4 * (K ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_left (inv_pow_le_four hK0 hk 4)
            (mul_nonneg hLm (sq_nonneg _))
      _ = _ := by ring
  rw [add_zero]
  refine (abs_sub _ _).trans ?_
  linarith only [key _ (p5.trans p2) (p1.trans p2) p4, key _ p5 p1 (p2.trans p4)]

/-- The series for `three S`, from the sizes of its terms. -/
theorem abs_three_series_le {K K' ε c lam Lp Lt Ld Lf L3 Lh Lo : ℝ} {a : ℝ → ℕ → ℝ}
    {S : ℝ → ℝ} (hK4 : 4 ≤ K) (hKK : K ≤ K') (hK2 : K' ≤ 2 * K) (hε : 0 ≤ ε)
    (hLp : 0 ≤ Lp) (hLt : 0 ≤ Lt) (hLd : 0 ≤ Ld) (hLf : 0 ≤ Lf) (hL3 : 0 ≤ L3)
    (hLh : 0 ≤ Lh) (hLo : 0 ≤ Lo)
    (hsum : ∀ k : ℝ, 1 ≤ k → k ≤ K' →
      HasSum (fun m => (1 - (k ^ 2)⁻¹) ^ (m + 1) * a k (m + 1)) (S k))
    (hP : |three (fun k => (1 - (k ^ 2)⁻¹) * a k 1) K' -
        three (fun k => (1 - (k ^ 2)⁻¹) * a k 1) K| ≤
      Lp * (ε ^ 2 * (K ^ 4)⁻¹ + ε ^ 3 * (K ^ 2)⁻¹ + ε ^ 5 * K))
    (hT : ∀ k k' : ℝ, 1 ≤ k → k ≤ k' → k' ≤ 2 * k → k' ≤ K' →
      |a k 2| ≤ Lt * ε ^ 3 ∧ |a k' 2 - a k 2| ≤ Lt * ε ^ 3 * (k ^ 2)⁻¹)
    (hfour : ∀ j : ℝ, j = 1 ∨ j = 2 ∨ j = 4 → |a (K' / j) 3 - a (K / j) 3 + c * lam| ≤
      Ld * (ε ^ 4 * ((K / j) ^ 2)⁻¹) + Lf * (ε ^ 4 * (K / j)⁻¹ + ε ^ 5 * (K / j)))
    (h3 : ∀ k : ℝ, 1 ≤ k → k ≤ K' → |a k 3| ≤ L3 * ε ^ 4)
    (hH : ∀ k : ℝ, 1 ≤ k → k ≤ K' → ∀ m : ℕ, 4 ≤ m → m < 39 → |a k m| ≤ Lh * ε ^ 5 * k)
    (hO : ∀ k : ℝ, 1 ≤ k → k ≤ K' → ∀ m : ℕ, |a k m| ≤ (Lo * ε * k) ^ (m + 1))
    (hq : Lo * ε * K' ≤ 1 / 2) (hq40 : (Lo * ε * K') ^ 40 ≤ ε ^ 5) :
    |three S K' - three S K + 9 / 16 * (c * lam)| ≤
      (2 * (Lp + 160 * Lt) + 8 * (Ld + Lf + 9 * L3) + 280 * Lh + 8) *
        (ε ^ 2 * (K ^ 4)⁻¹ + ε ^ 3 * (K ^ 2)⁻¹ + ε ^ 4 * K⁻¹ + ε ^ 5 * K) := by
  have hK0 : 0 < K := by linarith
  have X1n : 0 ≤ ε ^ 2 * (K ^ 4)⁻¹ := mul_nonneg (pow_nonneg hε 2) (by positivity)
  have X2n : 0 ≤ ε ^ 3 * (K ^ 2)⁻¹ := mul_nonneg (pow_nonneg hε 3) (by positivity)
  have X3n : 0 ≤ ε ^ 4 * K⁻¹ := mul_nonneg (pow_nonneg hε 4) (by positivity)
  have X4n : 0 ≤ ε ^ 5 * K := mul_nonneg (pow_nonneg hε 5) hK0.le
  have X5 : ε ^ 5 ≤ ε ^ 5 * K := le_mul_of_one_le_right (pow_nonneg hε 5) (by linarith)
  set f : ℕ → ℝ → ℝ := fun m k => (1 - (k ^ 2)⁻¹) ^ (m + 1) * a k (m + 1) with hf
  set d : ℕ → ℝ := fun m => three (f m) K' - three (f m) K with hd
  have hd_sum : HasSum d (three S K' - three S K) := by
    have H : ∀ t : ℝ, 4 ≤ t → t ≤ K' → HasSum (fun m => three (f m) t) (three S t) := by
      intro t ht ht'
      simp only [three, smul_eq_mul]
      exact ((hsum t (by linarith) ht').sub
        ((hsum (t / 2) (by linarith) (by linarith)).mul_left _)).add
        ((hsum (t / 4) (by linarith) (by linarith)).mul_left _)
    exact (H K' (by linarith) le_rfl).sub (H K hK4 hKK)
  have h0 : |d 0| ≤ Lp * (ε ^ 2 * (K ^ 4)⁻¹ + ε ^ 3 * (K ^ 2)⁻¹ + ε ^ 5 * K) := by
    have e : f 0 = fun k => (1 - (k ^ 2)⁻¹) * a k 1 := by
      funext k
      simp only [hf, zero_add, pow_one]
    simp only [hd]
    rw [e]
    exact hP
  have h1 : |d 1| ≤ 160 * Lt * (ε ^ 3 * (K ^ 2)⁻¹) :=
    three_corrections (a := fun k => a k 2) hK4 hKK hK2 hε hLt hT
  have h2 : |d 2 + 9 / 16 * (c * lam)| ≤
      2 * (4 * (Ld + Lf + 9 * L3) * (ε ^ 4 * K⁻¹ + ε ^ 5 * K)) := by
    refine abs_three_diff_le (f 2) fun j hj => ?_
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pair_mem hK4 hKK hK2 hj
    exact four_pair hK0 p1 p2 p6 p5 hε hLd hLf hL3 (h3 _ p1 (p2.trans p4))
      (h3 _ (p1.trans p2) p4) (hfour j hj)
  have h3' : ∀ m, 3 ≤ m → m < 38 → |d m| ≤ 8 * Lh * (ε ^ 5 * K) := fun m hm hm' =>
    high_corrections (a := fun k => a k (m + 1)) (m + 1) hK4 hKK hK2 hε hLh
      fun k hk hk' => hH k hk hk' (m + 1) (by omega) (by omega)
  have q0 : 0 ≤ Lo * ε * K' := mul_nonneg (mul_nonneg hLo hε) (by linarith)
  have ht : ∀ m, 38 ≤ m → |d m| ≤ 4 * (Lo * ε * K') ^ (m + 2) := fun m _ =>
    tail_corrections (a := fun k => a k (m + 1)) (m + 1) (m + 2) hK4 hKK hK2 fun k hk hk' =>
      (hO k hk hk' (m + 1)).trans (pow_le_pow_left₀
        (mul_nonneg (mul_nonneg hLo hε) (by linarith))
        (mul_le_mul_of_nonneg_left hk' (mul_nonneg hLo hε)) _)
  have hS' := hd_sum.add (hasSum_ite_eq (2 : ℕ) (9 / 16 * (c * lam)))
  set E := ε ^ 2 * (K ^ 4)⁻¹ + ε ^ 3 * (K ^ 2)⁻¹ + ε ^ 4 * K⁻¹ + ε ^ 5 * K with hE
  have En : 0 ≤ E := by linarith only [hE, X1n, X2n, X3n, X4n]
  have B := abs_series_le hS' q0 hq (b₀ := (Lp + 160 * Lt) * E)
    (b₂ := 2 * (4 * (Ld + Lf + 9 * L3) * (ε ^ 4 * K⁻¹ + ε ^ 5 * K)))
    (b₃ := 8 * Lh * (ε ^ 5 * K)) (c := 4)
    (fun m hm => by
      rw [ite_eq_right (by omega), add_zero]
      interval_cases m
      · refine h0.trans (le_trans (mul_le_mul_of_nonneg_left
          (show _ ≤ E by linarith only [hE, X3n]) hLp) ?_)
        exact mul_le_mul_of_nonneg_right (by linarith only [hLt]) En
      · refine h1.trans (le_trans (mul_le_mul_of_nonneg_left
          (show _ ≤ E by linarith only [hE, X1n, X3n, X4n])
          (mul_nonneg (by norm_num) hLt)) ?_)
        exact mul_le_mul_of_nonneg_right (by linarith only [hLp]) En)
    (by rwa [ite_eq_left rfl])
    (fun m hm hm' => by
      rw [ite_eq_right (by omega), add_zero]
      exact h3' m hm hm')
    (fun m hm => by
      rw [ite_eq_right (by omega), add_zero]
      exact ht m hm)
  refine B.trans ?_
  have w1 : (Ld + Lf + 9 * L3) * (ε ^ 4 * K⁻¹ + ε ^ 5 * K) ≤ (Ld + Lf + 9 * L3) * E :=
    mul_le_mul_of_nonneg_left (by linarith only [hE, X1n, X2n])
      (by linarith only [hLd, hLf, hL3])
  have w2 : Lh * (ε ^ 5 * K) ≤ Lh * E :=
    mul_le_mul_of_nonneg_left (by linarith only [hE, X1n, X2n, X3n]) hLh
  have w3 : (Lo * ε * K') ^ 40 ≤ E := hq40.trans (by linarith only [hE, X5, X1n, X2n, X3n])
  linarith only [w1, w2, w3]

end PlanarDrift.FlowDiffThree
