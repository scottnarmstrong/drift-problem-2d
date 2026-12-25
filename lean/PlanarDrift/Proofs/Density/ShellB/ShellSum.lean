module

public import PlanarDrift.Proofs.Density.ShellB.Numbers

/-! The numbers in the sum over the shells, §9.3: the last shell, the number of octaves in the
first and in the last term, and the sum of `g_{r_j} log g_{r_j}⁻¹`. -/

public section

open MeasureTheory Set Metric Filter Topology

namespace PlanarDrift.DensShellB

/-! ### The sum of `g log g⁻¹` -/

lemma ten_log_le {x : ℝ} (hx : 100 ≤ x) : 1 + 10 * Real.log x ≤ x := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < x / 16 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num,
    Real.log_pow] at h1
  have h2 := Real.log_two_lt_d9
  norm_num at h1
  linarith

/-- The sum over the shells for `x_j = g_{r_j}⁻¹`, §9.3. -/
lemma sum_log_div_le {x : ℕ → ℝ} (h0 : ∀ j, 100 ≤ x j)
    (h1 : ∀ j, 10 * Real.log (x j) ≤ x (j + 1) - x j)
    (h2 : ∀ j, x (j + 1) - x j ≤ 1 + 10 * Real.log (x j)) (n : ℕ) :
    ∑ j ∈ Finset.range n, (x j)⁻¹ * Real.log (x j) ≤ Real.log (x n) := by
  induction n with
  | zero => simpa using Real.log_nonneg (by linarith [h0 0])
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have a := h0 n
    have b := h0 (n + 1)
    have hl : 0 ≤ Real.log (x n) := Real.log_nonneg (by linarith)
    have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < x (n + 1) / x n by positivity)
    rw [Real.log_div (by linarith) (by linarith), inv_div] at h3
    have h4 : x (n + 1) ≤ 2 * x n := by linarith [h2 n, ten_log_le a]
    have h5 : (x n)⁻¹ * Real.log (x n) ≤ 1 - x n / x (n + 1) := by
      rw [inv_mul_eq_div, one_sub_div (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      have := h1 n
      nlinarith
    linarith

/-! ### The number of octaves -/

/-- A power of two which is at most `4 g⁻²²` has an exponent of order `log g⁻¹`. -/
lemma pow_two_le {g : ℝ} {m : ℕ} (hg : 0 < g) (hL : 1 ≤ Real.log g⁻¹)
    (h : (2 : ℝ) ^ m ≤ 4 * (g ^ 22)⁻¹) : (m : ℝ) ≤ 40 * Real.log g⁻¹ := by
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_inv, Real.log_pow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
  rw [Real.log_inv] at hL ⊢
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  by_contra! h4
  push_cast at h1
  nlinarith

lemma nextPowerTwo_lt {t : ℝ} (ht : 1 ≤ t) : nextPowerTwo t < 2 * t := by
  have h1 := Nat.ceil_lt_add_one (Real.logb_nonneg (b := 2) (by norm_num) ht)
  have h2 := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) h1
  rw [Real.rpow_natCast, Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num)
    (by linarith), Real.rpow_one] at h2
  unfold nextPowerTwo
  linarith

/-- What is used of the lengths of the shells in the proof of (9.22). -/
structure Shells (η Q C : ℝ) : Prop where
  num : ∀ j, Num η Q C j
  pow : ∀ j, ∃ i : ℕ, shellRadius η Q j = 2 ^ i
  ratio_ge : ∀ j, (shellCoupling η Q j ^ 10)⁻¹ * shellRadius η Q j ≤ shellRadius η Q (j + 1)
  ratio_lt : ∀ j, shellRadius η Q (j + 1) < 2 * (shellCoupling η Q j ^ 10)⁻¹ * shellRadius η Q j
  tendsto : Tendsto (shellRadius η Q) atTop atTop

lemma exists_shells (hG : Density.ShellLengths.Stmt) : ∃ C γ : ℝ, 0 < γ ∧ ∀ η Q : ℝ,
    0 < η → 0 < Q → coupling η Q 1 ≤ γ → Shells η Q C := by
  obtain ⟨C, γ, -, hγ, hN⟩ := exists_num hG
  obtain ⟨_, γ', hγ', hG⟩ := hG
  refine ⟨C, min γ γ', by positivity, fun η Q hη hQ hc => ?_⟩
  have H := hN η Q hη hQ (hc.trans (min_le_left _ _))
  obtain ⟨h1, -, h2⟩ := hG η Q hη hQ (hc.trans (min_le_right _ _))
  refine ⟨H, fun j => ?_, fun j => ?_, fun j => ?_, h1⟩ <;>
    obtain ⟨a1, -, a2, a3, -⟩ := h2 j _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  · exact a1
  · rwa [rpow_neg_ten (H j).pos] at a2
  · rwa [rpow_neg_ten (H j).pos] at a3

variable {η Q C : ℝ}

lemma Shells.mono (S : Shells η Q C) : Monotone (shellRadius η Q) :=
  monotone_nat_of_le_succ fun j => (S.num j).radius_le

/-- The sum of `g log g⁻¹` over the shells `j < n`, §9.3. -/
lemma Shells.sum_le (S : Shells η Q C) (n : ℕ) :
    ∑ j ∈ Finset.range n, shellCoupling η Q j * Real.log (shellCoupling η Q j)⁻¹ ≤
      Real.log (shellCoupling η Q n)⁻¹ := by
  have hx : ∀ j, 100 ≤ (shellCoupling η Q j)⁻¹ := fun j => by
    rw [le_inv_comm₀ (by norm_num) (S.num j).pos]; linarith [(S.num j).small]
  have hstep : ∀ j, (shellCoupling η Q (j + 1))⁻¹ - (shellCoupling η Q j)⁻¹ =
      Real.log (shellRadius η Q (j + 1)) - Real.log (shellRadius η Q j) := fun j => by
    rw [shellCoupling, shellCoupling, coupling_inv (S.num _).radius_ge,
      coupling_inv (S.num _).radius_ge]
    ring
  have hr : ∀ j, 0 < shellRadius η Q j := fun j => zero_lt_one.trans_le (S.num j).radius_ge
  have h := sum_log_div_le (x := fun j => (shellCoupling η Q j)⁻¹) hx (fun j => ?_) (fun j => ?_) n
  · simpa only [inv_inv] using h
  · have hg := (S.num j).pos
    have h1 := Real.log_le_log (by have := hr j; positivity) (S.ratio_ge j)
    rw [Real.log_mul (by positivity) (hr j).ne', ← inv_pow, Real.log_pow] at h1
    rw [hstep]
    push_cast at h1
    linarith
  · have hg := (S.num j).pos
    have h1 := Real.log_le_log (hr _) (S.ratio_lt j).le
    rw [Real.log_mul (by positivity) (hr j).ne', Real.log_mul (by norm_num) (by positivity),
      ← inv_pow, Real.log_pow] at h1
    rw [hstep]
    push_cast at h1
    linarith [Real.log_two_lt_d9]

/-- The first shell which is not contained in `B_r`, §9.3. -/
lemma Shells.exists_last (S : Shells η Q C) (r : ℝ) : ∃ n : ℕ,
    r < (shellCoupling η Q n ^ 2)⁻¹ * shellRadius η Q (n + 1) ∧
      ∀ j < n, (shellCoupling η Q j ^ 2)⁻¹ * shellRadius η Q (j + 1) ≤ r := by
  classical
  have h : ∃ n : ℕ, r < (shellCoupling η Q n ^ 2)⁻¹ * shellRadius η Q (n + 1) := by
    obtain ⟨n, hn⟩ := (S.tendsto.eventually_gt_atTop r).exists
    refine ⟨n, hn.trans_le ((S.num n).radius_le.trans ?_)⟩
    have hg := (S.num n).pos
    exact le_mul_of_one_le_left (zero_le_one.trans (S.num _).radius_ge)
      ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ hg.le (by linarith [(S.num n).small])))
  exact ⟨Nat.find h, Nat.find_spec h, fun j hj => not_lt.1 (Nat.find_min h hj)⟩

/-- `r_0 ≤ 4 g_r⁻²²`, for every `r`. -/
lemma Shells.zero_le (hη : 0 < η) (hQ : 0 < Q) (h1 : coupling η Q 1 ≤ 1) (r : ℝ) :
    shellRadius η Q 0 ≤ 4 * (coupling η Q r ^ 22)⁻¹ := by
  have hg := coupling_pos hη hQ 1
  have hr := coupling_pos hη hQ r
  have h2 : shellRadius η Q 0 < 2 * (coupling η Q 1 ^ 10)⁻¹ := by
    have h3 := nextPowerTwo_lt (t := coupling η Q 1 ^ (-10 : ℝ))
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg h1 (by norm_num))
    rw [rpow_neg_ten hg] at h3
    simpa only [shellRadius, rpow_neg_ten hg] using h3
  have h4 := coupling_le_one' hη hQ r
  have h5 : coupling η Q r ^ 22 ≤ coupling η Q 1 ^ 10 :=
    (pow_le_pow_of_le_one hr.le (h4.trans h1) (by norm_num)).trans
      (pow_le_pow_left₀ hr.le h4 10)
  have h6 := inv_anti₀ (by positivity) h5
  have h7 : 0 < (coupling η Q r ^ 22)⁻¹ := by positivity
  linarith

/-- `r ≤ 2 g_r⁻¹² r_n` if `r_n ≤ r` and the shell `n` is not contained in `B_r`, §9.3. -/
lemma Shells.le_last (S : Shells η Q C) (hη : 0 < η) (hQ : 0 < Q) {n : ℕ} {r : ℝ}
    (hn : r < (shellCoupling η Q n ^ 2)⁻¹ * shellRadius η Q (n + 1)) (h : shellRadius η Q n ≤ r) :
    r ≤ 2 * (coupling η Q r ^ 12)⁻¹ * shellRadius η Q n := by
  have hg := (S.num n).pos
  have hr := coupling_pos hη hQ r
  have h1 : coupling η Q r ≤ shellCoupling η Q n := coupling_anti hη hQ h
  have h2 := inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le h1 12)
  have h0 := zero_le_one.trans (S.num n).radius_ge
  calc r ≤ (shellCoupling η Q n ^ 2)⁻¹ *
        (2 * (shellCoupling η Q n ^ 10)⁻¹ * shellRadius η Q n) :=
        hn.le.trans (mul_le_mul_of_nonneg_left (S.ratio_lt n).le (by positivity))
    _ = 2 * (shellCoupling η Q n ^ 12)⁻¹ * shellRadius η Q n := by field_simp
    _ ≤ _ := by gcongr

/-- The condition of Proposition 9.7 for the shells in `B_r`, §9.3. -/
lemma Shells.shell_condition (S : Shells η Q C) (hη : 0 < η) (hQ : 0 < Q) {j : ℕ} {r R : ℝ}
    (hj : (shellCoupling η Q j ^ 2)⁻¹ * shellRadius η Q (j + 1) ≤ r) (hrR : r ≤ R)
    (h1 : coupling η Q R ≤ 1) (hr : r ≤ coupling η Q R ^ 5 * R) (hR : 0 ≤ R) :
    shellCoupling η Q j ^ (-5 : ℝ) * shellRadius η Q (j + 1) ≤ R := by
  have hg := (S.num j).pos
  have hG := coupling_pos hη hQ R
  have hrj := (S.num (j + 1)).radius_ge
  have h2 : shellRadius η Q (j + 1) ≤ r := by
    refine le_trans (le_mul_of_one_le_left (by linarith) ((one_le_inv₀ (by positivity)).2
      (pow_le_one₀ hg.le (by linarith [(S.num j).small])))) hj
  have h3 : coupling η Q R ≤ shellCoupling η Q j :=
    coupling_anti hη hQ (((S.num j).radius_le.trans h2).trans hrR)
  have h4 := inv_anti₀ (by positivity) (pow_le_pow_left₀ hG.le h3 3)
  have h5 : 0 ≤ r := by linarith
  rw [rpow_neg_five hg]
  calc _ = (shellCoupling η Q j ^ 3)⁻¹ *
        ((shellCoupling η Q j ^ 2)⁻¹ * shellRadius η Q (j + 1)) := by field_simp
    _ ≤ (coupling η Q R ^ 3)⁻¹ * (coupling η Q R ^ 5 * R) := by
        exact mul_le_mul h4 (hj.trans hr) (by positivity) (by positivity)
    _ = coupling η Q R ^ 2 * R := by field_simp
    _ ≤ 1 * R := by gcongr; exact pow_le_one₀ hG.le h1
    _ = R := one_mul R

end PlanarDrift.DensShellB
