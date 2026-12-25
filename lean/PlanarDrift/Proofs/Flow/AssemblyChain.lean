module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The dyadic chain in the proof of Proposition 4.3, §7.8: two functions `a`, `q` of the length
which
are controlled at small lengths, and over every step from `t` to `t' ∈ [t, 2t]`, are controlled at
all lengths. Here `X t = x₀ + log t` is `1/g_t`, and `4π a² / q` is `1/ĝ`. The differential
inequalities of the paper are replaced by differences, and the continuity argument by induction
over the scales. -/

public section

open Set Real

namespace PlanarDrift.FlowChain

lemma log_two_bounds : (0.69 : ℝ) < log 2 ∧ log 2 < 0.7 :=
  ⟨(by norm_num : (0.69 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9,
    Real.log_two_lt_d9.trans (by norm_num)⟩

/-- Bernoulli's inequality for the ratio of `x` and `x + l`. -/
private lemma div_add_rpow_le {x l p : ℝ} (hx : 0 ≤ x) (hy : 0 < x + l) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : (x / (x + l)) ^ p ≤ 1 - p * (l / (x + l)) := by
  have h := rpow_one_add_le_one_add_mul_self (s := -(l / (x + l))) (p := p)
    (neg_le_neg ((div_le_one hy).2 (by linarith only [hx]))) hp0 hp1
  have e : 1 + -(l / (x + l)) = x / (x + l) := by field_simp; ring
  rw [e] at h
  linarith only [h]

/-- One step of the sum of `X^{-8/5}`. -/
lemma step_diffusivity {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-(8 / 5) : ℝ) ≤ 10 * (x ^ (-(3 / 5) : ℝ) - (x + log 2) ^ (-(3 / 5) : ℝ)) := by
  obtain ⟨hl, hl'⟩ := log_two_bounds
  set y := x + log 2 with hy
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := by linarith only [hy, hx, hl]
  have hyx : y ≤ 2 * x := by linarith only [hy, hx, hl']
  set w := (3 / 5 : ℝ) * (log 2 / y) with hw
  have hw0 : 0 < w := by positivity
  have h1 : (x / y) ^ (3 / 5 : ℝ) ≤ 1 - w :=
    div_add_rpow_le hx0.le hy0 (by norm_num) (by norm_num)
  have h2 : 1 + w ≤ (x / y) ^ (-(3 / 5) : ℝ) := by
    rw [Real.rpow_neg (by positivity)]
    have hp : 0 < (x / y) ^ (3 / 5 : ℝ) := by positivity
    rw [le_inv_comm₀ (by positivity) hp]
    refine h1.trans ?_
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg w]
  have h3 : y ^ (-(3 / 5) : ℝ) * (1 + w) ≤ x ^ (-(3 / 5) : ℝ) := by
    calc _ ≤ y ^ (-(3 / 5) : ℝ) * (x / y) ^ (-(3 / 5) : ℝ) := by gcongr
      _ = _ := by rw [← Real.mul_rpow hy0.le (by positivity), mul_div_cancel₀ _ hy0.ne']
  have h4 : y ^ (-(3 / 5) : ℝ) / y = y ^ (-(8 / 5) : ℝ) := by
    rw [← Real.rpow_sub_one hy0.ne']; norm_num
  have h5 : (1 / 4 : ℝ) * x ^ (-(8 / 5) : ℝ) ≤ y ^ (-(8 / 5) : ℝ) := by
    have h6 : (2 * x) ^ (-(8 / 5) : ℝ) ≤ y ^ (-(8 / 5) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hy0 hyx (by norm_num)
    rw [Real.mul_rpow (by norm_num) hx0.le] at h6
    refine le_trans ?_ h6
    gcongr
    calc (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) := by rw [Real.rpow_neg (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h7 : y ^ (-(3 / 5) : ℝ) * w = 3 / 5 * log 2 * y ^ (-(8 / 5) : ℝ) := by
    rw [← h4, hw]; ring
  have h8 : 0 < x ^ (-(8 / 5) : ℝ) := by positivity
  have h9 : 3 / 5 * log 2 * y ^ (-(8 / 5) : ℝ) ≤ x ^ (-(3 / 5) : ℝ) - y ^ (-(3 / 5) : ℝ) := by
    rw [← h7]; linarith only [h3]
  have h10 : (0.6 * 0.69 : ℝ) * (1 / 4 * x ^ (-(8 / 5) : ℝ)) ≤
      3 / 5 * log 2 * y ^ (-(8 / 5) : ℝ) := by
    refine mul_le_mul (by linarith only [hl]) h5 (by positivity) (by positivity)
  linarith only [h8, h9, h10]

/-- One step of the sum of `X^{-1/10}`. -/
lemma step_coupling {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-(1 / 10) : ℝ) ≤ 2 * ((x + log 2) ^ (9 / 10 : ℝ) - x ^ (9 / 10 : ℝ)) := by
  obtain ⟨hl, hl'⟩ := log_two_bounds
  set y := x + log 2 with hy
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := by linarith only [hy, hx, hl]
  have hyx : y ≤ 2 * x := by linarith only [hy, hx, hl']
  have h1 : (x / y) ^ (9 / 10 : ℝ) ≤ 1 - 9 / 10 * (log 2 / y) :=
    div_add_rpow_le hx0.le hy0 (by norm_num) (by norm_num)
  have h3 : x ^ (9 / 10 : ℝ) ≤ y ^ (9 / 10 : ℝ) * (1 - 9 / 10 * (log 2 / y)) := by
    calc x ^ (9 / 10 : ℝ) = y ^ (9 / 10 : ℝ) * (x / y) ^ (9 / 10 : ℝ) := by
          rw [← Real.mul_rpow hy0.le (by positivity), mul_div_cancel₀ _ hy0.ne']
      _ ≤ _ := by gcongr
  have h4 : y ^ (9 / 10 : ℝ) / y = y ^ (-(1 / 10) : ℝ) := by
    rw [← Real.rpow_sub_one hy0.ne']; norm_num
  have h5 : (0.9 : ℝ) * x ^ (-(1 / 10) : ℝ) ≤ y ^ (-(1 / 10) : ℝ) := by
    have h6 : (2 * x) ^ (-(1 / 10) : ℝ) ≤ y ^ (-(1 / 10) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hy0 hyx (by norm_num)
    rw [Real.mul_rpow (by norm_num) hx0.le] at h6
    refine le_trans ?_ h6
    gcongr
    have h8 : (0.9 : ℝ) ^ (10 : ℕ) ≤ ((2 : ℝ) ^ (-(1 / 10) : ℝ)) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 10) : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h8
  have h7 : y ^ (9 / 10 : ℝ) * (9 / 10 * (log 2 / y)) = 9 / 10 * log 2 * y ^ (-(1 / 10) : ℝ) := by
    rw [← h4]; ring
  have h8 : 0 < x ^ (-(1 / 10) : ℝ) := by positivity
  have h10 : (0.9 * 0.69 : ℝ) * (0.9 * x ^ (-(1 / 10) : ℝ)) ≤
      9 / 10 * log 2 * y ^ (-(1 / 10) : ℝ) :=
    mul_le_mul (by linarith only [hl]) h5 (by positivity) (by positivity)
  linarith only [h3, h7, h8, h10]

/-- The hypotheses of the chain: the bounds at the length one, at small lengths, and over a step. -/
structure Data (C₁ x₀ T : ℝ) (a q : ℝ → ℝ) : Prop where
  one_a : |a 1 - 1| ≤ C₁ * x₀⁻¹
  one_q : |q 1 - 4 * π * x₀⁻¹| ≤ C₁ * x₀ ^ (-(3 / 2) : ℝ)
  short : ∀ t, 1 ≤ t → t ^ 3 ≤ 8 * (x₀ + log t) →
    |q t - q 1| ≤ (x₀ + log t) ^ (-(7 / 5) : ℝ) ∧ |a t - a 1| ≤ (x₀ + log t) ^ (-(9 / 10) : ℝ)
  step : ∀ t t', 1 ≤ t → x₀ + log t ≤ t ^ 3 → t ≤ T → t ≤ t' → t' ≤ 2 * t →
    (∀ s ∈ Icc 1 t, a s ∈ Icc (1 / 2 : ℝ) 2) →
    |a t' - a t| ≤ (x₀ + log t) ^ (-(8 / 5) : ℝ) ∧
    (q t / (4 * π * a t ^ 2) ∈ Icc ((x₀ + log t)⁻¹ / 2) (2 * (x₀ + log t)⁻¹) →
      |(q t' / (4 * π * a t' ^ 2))⁻¹ - (q t / (4 * π * a t ^ 2))⁻¹ - log (t' / t)| ≤
        (x₀ + log t) ^ (-(1 / 10) : ℝ))

variable {C₁ x₀ T : ℝ} {a q : ℝ → ℝ}

lemma half {t : ℝ} (hx : 1 ≤ x₀) (ht : 1 ≤ t) (h : ¬t ^ 3 ≤ 8 * (x₀ + log t)) :
    1 ≤ t / 2 ∧ x₀ + log (t / 2) ≤ (t / 2) ^ 3 ∧ x₀ + log t = x₀ + log (t / 2) + log 2 := by
  have hl := log_nonneg ht
  have h2 : 2 ≤ t := by
    by_contra h3
    push Not at h h3
    have : t ^ 3 ≤ 2 ^ 3 := by gcongr
    linarith only [h, this, hx, hl]
  have e : log (t / 2) = log t - log 2 := log_div (by positivity) two_ne_zero
  have := log_two_bounds.1
  push Not at h
  refine ⟨by linarith only [h2], ?_, by rw [e]; ring⟩
  rw [e]
  linarith only [h, this, hx, hl]

/-- `u³ - c log u` increases from the point where `u³ = c`. -/
private lemma cube_sub_log_mono {c s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (hc : 0 ≤ c)
    (h : c ≤ s ^ 3) : s ^ 3 - c * log s ≤ t ^ 3 - c * log t := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ht0 : 0 < t := hs0.trans_le hst
  have hρ1 : 1 ≤ t / s := (one_le_div hs0).2 hst
  have h1 : log t - log s ≤ t / s - 1 := by
    rw [← log_div ht0.ne' hs0.ne']
    exact log_le_sub_one_of_pos (div_pos ht0 hs0)
  have h2 : t / s - 1 ≤ (t / s) ^ 3 - 1 := sub_le_sub_right (le_self_pow₀ hρ1 (by norm_num)) 1
  have h3 : ((t / s) ^ 3 - 1) * c ≤ ((t / s) ^ 3 - 1) * s ^ 3 :=
    mul_le_mul_of_nonneg_left h (sub_nonneg.2 (one_le_pow₀ hρ1))
  have h4 : c * (log t - log s) ≤ c * ((t / s) ^ 3 - 1) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) hc
  have h5 : t ^ 3 = (t / s) ^ 3 * s ^ 3 := by rw [← mul_pow, div_mul_cancel₀ t hs0.ne']
  linarith only [h3, h4, h5]

lemma long_mono {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (h : x₀ + log s ≤ s ^ 3) :
    x₀ + log t ≤ t ^ 3 := by
  have := cube_sub_log_mono hs hst zero_le_one (one_le_pow₀ hs)
  linarith only [h, this]

/-- An induction over the scales: a property which holds for the small lengths, and for `t` if it
holds for `t/2` and all shorter lengths, holds for all lengths. -/
lemma scales {p : ℝ → Prop} (hx : 1 ≤ x₀) (h0 : ∀ t, 1 ≤ t → t ^ 3 ≤ 8 * (x₀ + log t) → p t)
    (h1 : ∀ t, 1 ≤ t → ¬t ^ 3 ≤ 8 * (x₀ + log t) → (∀ s ∈ Icc 1 (t / 2), p s) → p t) :
    ∀ t, 1 ≤ t → p t := by
  have key : ∀ n : ℕ, ∀ t, 1 ≤ t → t ≤ 2 ^ n → p t := by
    intro n
    induction n with
    | zero =>
      intro t ht ht'
      have : t = 1 := le_antisymm (by simpa using ht') ht
      subst this
      exact h0 1 le_rfl (by simp; linarith)
    | succ n ih =>
      intro t ht ht'
      by_cases h : t ^ 3 ≤ 8 * (x₀ + log t)
      · exact h0 t ht h
      · refine h1 t ht h fun s hs => ih s hs.1 (hs.2.trans ?_)
        rw [pow_succ] at ht'
        linarith
  intro t ht
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
  exact key n t ht hn.le

lemma rpow_anti {x y p : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hp : p ≤ 0) : y ^ p ≤ x ^ p :=
  Real.rpow_le_rpow_of_nonpos (by linarith) hxy hp

/-- The bound of `|a_t - a_1|`, in the form which can be summed. -/
lemma diffusivity_one (h : Data C₁ x₀ T a q) (hx : 1 ≤ x₀) (hC : 0 ≤ C₁)
    (hsmall : (C₁ + 11) * x₀ ^ (-(3 / 5) : ℝ) ≤ 1 / 4) : ∀ t, 1 ≤ t → t ≤ T →
      |a t - a 1| ≤ x₀ ^ (-(3 / 5) : ℝ) +
        10 * (x₀ ^ (-(3 / 5) : ℝ) - (x₀ + log t) ^ (-(3 / 5) : ℝ)) ∧ a t ∈ Icc (1 / 2 : ℝ) 2 := by
  have hx0 : 0 < x₀ := zero_lt_one.trans_le hx
  have fin : ∀ t, 1 ≤ t → |a t - a 1| ≤ x₀ ^ (-(3 / 5) : ℝ) +
      10 * (x₀ ^ (-(3 / 5) : ℝ) - (x₀ + log t) ^ (-(3 / 5) : ℝ)) → a t ∈ Icc (1 / 2 : ℝ) 2 := by
    intro t ht h1
    have h2 : 0 ≤ (x₀ + log t) ^ (-(3 / 5) : ℝ) :=
      Real.rpow_nonneg (add_nonneg hx0.le (log_nonneg ht)) _
    have h3 : x₀⁻¹ ≤ x₀ ^ (-(3 / 5) : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have h4 : C₁ * x₀⁻¹ ≤ C₁ * x₀ ^ (-(3 / 5) : ℝ) := by gcongr
    have h5 := abs_le.1 h1
    have h6 := abs_le.1 (h.one_a.trans h4)
    constructor <;> linarith only [h2, h5.1, h5.2, h6.1, h6.2, hsmall]
  refine scales hx (fun t ht hS _ => ?_) fun t ht hS ih hT => ?_
  · have hl := log_nonneg ht
    have h1 := (h.short t ht hS).2
    have h2 : (x₀ + log t) ^ (-(9 / 10) : ℝ) ≤ x₀ ^ (-(3 / 5) : ℝ) :=
      (rpow_anti hx (le_add_of_nonneg_right hl) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
    have h3 : (x₀ + log t) ^ (-(3 / 5) : ℝ) ≤ x₀ ^ (-(3 / 5) : ℝ) :=
      rpow_anti hx (le_add_of_nonneg_right hl) (by norm_num)
    have h4 : |a t - a 1| ≤ x₀ ^ (-(3 / 5) : ℝ) +
        10 * (x₀ ^ (-(3 / 5) : ℝ) - (x₀ + log t) ^ (-(3 / 5) : ℝ)) := by
      linarith only [h1, h2, h3]
    exact ⟨h4, fin t ht h4⟩
  · obtain ⟨h1, h2, h3⟩ := half hx ht hS
    have hT' : t / 2 ≤ T := by linarith only [hT, ht]
    have i1 := (ih (t / 2) ⟨h1, le_rfl⟩ hT').1
    have i2 := (h.step (t / 2) t h1 h2 hT' (by linarith only [ht]) (by linarith only)
      fun s hs => (ih s hs (hs.2.trans hT')).2).1
    have i3 := step_diffusivity (le_add_of_le_of_nonneg hx (log_nonneg h1))
    rw [← h3] at i3
    have h4 : |a t - a 1| ≤ x₀ ^ (-(3 / 5) : ℝ) +
        10 * (x₀ ^ (-(3 / 5) : ℝ) - (x₀ + log t) ^ (-(3 / 5) : ℝ)) := by
      have := abs_sub_le (a t) (a (t / 2)) (a 1)
      linarith only [this, i1, i2, i3]
    exact ⟨h4, fin t ht h4⟩

/-- (4.2). -/
lemma diffusivity (h : Data C₁ x₀ T a q) (hx : 1 ≤ x₀)
    (ha : ∀ t, 1 ≤ t → t ≤ T → a t ∈ Icc (1 / 2 : ℝ) 2) {s : ℝ} (hs : 1 ≤ s) :
    ∀ t, 1 ≤ t → s ≤ t → t ≤ T → |a t - a s| ≤ 2 * (x₀ + log s) ^ (-(3 / 5) : ℝ) +
        10 * ((x₀ + log s) ^ (-(3 / 5) : ℝ) - (x₀ + log t) ^ (-(3 / 5) : ℝ)) := by
  have hls := log_nonneg hs
  have hX : 1 ≤ x₀ + log s := le_add_of_le_of_nonneg hx hls
  have mono : ∀ t, s ≤ t → (x₀ + log t) ^ (-(3 / 5) : ℝ) ≤ (x₀ + log s) ^ (-(3 / 5) : ℝ) :=
    fun t ht => rpow_anti hX
      (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hs) ht)) (by norm_num)
  have pos : 0 < (x₀ + log s) ^ (-(3 / 5) : ℝ) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le hX) _
  have exp : ∀ p : ℝ, p ≤ -(3 / 5) → (x₀ + log s) ^ p ≤ (x₀ + log s) ^ (-(3 / 5) : ℝ) :=
    fun p hp => Real.rpow_le_rpow_of_exponent_le hX hp
  refine scales hx (fun t ht hS hst _ => ?_) fun t ht hS ih hst hT => ?_
  · have hs' : s ^ 3 ≤ 8 * (x₀ + log s) := by
      by_contra h1
      push Not at h1
      have := cube_sub_log_mono (c := 8) hs hst (by norm_num) (by linarith only [h1, hX])
      linarith only [h1, this, hS]
    have h1 := (h.short t ht hS).2
    have h2 := (h.short s hs hs').2
    have h3 : (x₀ + log t) ^ (-(9 / 10) : ℝ) ≤ (x₀ + log s) ^ (-(9 / 10) : ℝ) :=
      rpow_anti hX (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hs) hst)) (by norm_num)
    have h4 := exp (-(9 / 10)) (by norm_num)
    have h5 := abs_sub_le (a t) (a 1) (a s)
    rw [abs_sub_comm (a 1)] at h5
    linarith only [h1, h2, h3, h4, h5, mono t hst]
  · obtain ⟨h1, h2, h3⟩ := half hx ht hS
    have hT' : t / 2 ≤ T := by linarith only [hT, ht]
    by_cases hc : s ≤ t / 2
    · have i1 := ih (t / 2) ⟨h1, le_rfl⟩ hc hT'
      have i2 := (h.step (t / 2) t h1 h2 hT' (by linarith only [ht]) (by linarith only)
        fun s hs => ha s hs.1 (hs.2.trans hT')).1
      have i3 := step_diffusivity (le_add_of_le_of_nonneg hx (log_nonneg h1))
      rw [← h3] at i3
      have := abs_sub_le (a t) (a (t / 2)) (a s)
      linarith only [this, i1, i2, i3]
    · push Not at hc
      have i2 := (h.step s t hs (long_mono h1 hc.le h2) (hst.trans hT) hst
        (by linarith only [hc]) fun s' hs' => ha s' hs'.1 (hs'.2.trans (hst.trans hT))).1
      linarith only [i2, pos, mono t hst, exp (-(8 / 5)) (by norm_num)]

/-- (7.33): the values at the small lengths. -/
lemma start (h : Data C₁ x₀ T a q) (hx : 1 ≤ x₀) (hC : 0 ≤ C₁)
    (hsmall : (C₁ + 1) * x₀ ^ (-(2 / 5) : ℝ) ≤ 1 / 4) {t : ℝ} (ht : 1 ≤ t)
    (hS : t ^ 3 ≤ 8 * (x₀ + log t)) :
    |(q t / (4 * π * a t ^ 2))⁻¹ - (x₀ + log t)| ≤
      (5 * (C₁ + 1) + 2) * (x₀ + log t) ^ (9 / 10 : ℝ) := by
  have hx0 : 0 < x₀ := zero_lt_one.trans_le hx
  have hl := log_nonneg ht
  have hpi := Real.pi_gt_three
  set X := x₀ + log t with hX
  have hxX : x₀ ≤ X := le_add_of_nonneg_right hl
  have hX1 : 1 ≤ X := hx.trans hxX
  have hX0 : 0 < X := hx0.trans_le hxX
  obtain ⟨h1, h2⟩ := h.short t ht hS
  set κ := x₀ ^ (-(2 / 5) : ℝ) with hκ
  have hκ0 : 0 < κ := by positivity
  have hx75 : x₀ ^ (-(7 / 5) : ℝ) = x₀⁻¹ * κ := by
    rw [hκ, ← Real.rpow_neg_one, ← Real.rpow_add hx0]; norm_num
  have a1 : |a t - 1| ≤ (C₁ + 1) * κ := by
    have e1 : X ^ (-(9 / 10) : ℝ) ≤ κ := (rpow_anti hx hxX (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
    have e2 : x₀⁻¹ ≤ κ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have e3 : C₁ * x₀⁻¹ ≤ C₁ * κ := by gcongr
    linarith only [abs_sub_le (a t) (a 1) 1, h.one_a, h2, e1, e2, e3]
  have q1 : |q t - 4 * π * x₀⁻¹| ≤ (C₁ + 1) * (x₀⁻¹ * κ) := by
    have e1 : X ^ (-(7 / 5) : ℝ) ≤ x₀⁻¹ * κ := by
      rw [← hx75]; exact rpow_anti hx hxX (by norm_num)
    have e2 : x₀ ^ (-(3 / 2) : ℝ) ≤ x₀⁻¹ * κ := by
      rw [← hx75]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have e3 : C₁ * x₀ ^ (-(3 / 2) : ℝ) ≤ C₁ * (x₀⁻¹ * κ) := by gcongr
    linarith only [abs_sub_le (q t) (q 1) (4 * π * x₀⁻¹), h.one_q, h1, e1, e3]
  set ε := (C₁ + 1) * κ with hε
  have hε0 : 0 < ε := by positivity
  have hε4 : ε ≤ 1 / 4 := hsmall
  set e₁ := x₀ * q t / (4 * π) - 1 with he₁
  have b1 : |e₁| ≤ ε := by
    have e : e₁ = x₀ / (4 * π) * (q t - 4 * π * x₀⁻¹) := by rw [he₁]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ x₀ / (4 * π) * ((C₁ + 1) * (x₀⁻¹ * κ)) := by gcongr
      _ = ε / (4 * π) := by rw [hε]; field_simp
      _ ≤ ε := div_le_self hε0.le (by linarith only [hpi])
  have eq : q t = 4 * π * (1 + e₁) / x₀ := by rw [he₁]; field_simp; ring
  have b2 := abs_le.1 b1
  have b3 := abs_le.1 a1
  have pos : 0 < 1 + e₁ := by linarith only [b2.1, hε4]
  have ea : a t = 1 + (a t - 1) := by ring
  set e₂ := a t - 1 with he₂
  have hu : (q t / (4 * π * a t ^ 2))⁻¹ = x₀ * ((1 + e₂) ^ 2 / (1 + e₁)) := by
    rw [eq, ea, inv_div]
    field_simp
  have b4 : |(1 + e₂) ^ 2 / (1 + e₁) - 1| ≤ 5 * ε := by
    have e : (1 + e₂) ^ 2 / (1 + e₁) - 1 = (2 * e₂ + e₂ ^ 2 - e₁) / (1 + e₁) := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos pos, div_le_iff₀ pos]
    have sq₂ : e₂ ^ 2 ≤ ε * (1 / 4) := by
      rw [sq, ← abs_mul_abs_self]
      exact mul_le_mul a1 (a1.trans hε4) (abs_nonneg _) hε0.le
    have : |2 * e₂ + e₂ ^ 2 - e₁| ≤ 3.25 * ε := by
      rw [abs_le]
      constructor <;> linarith only [b2.1, b2.2, b3.1, b3.2, sq₂, sq_nonneg e₂, hε0]
    have h34 : ε * (3 / 4) ≤ ε * (1 + e₁) :=
      mul_le_mul_of_nonneg_left (by linarith only [b2.1, hε4]) hε0.le
    linarith only [this, h34, hε0]
  have b5 : |(q t / (4 * π * a t ^ 2))⁻¹ - x₀| ≤ 5 * (C₁ + 1) * x₀ ^ (3 / 5 : ℝ) := by
    have e : (q t / (4 * π * a t ^ 2))⁻¹ - x₀ = x₀ * ((1 + e₂) ^ 2 / (1 + e₁) - 1) := by
      rw [hu]; ring
    have e' : x₀ ^ (3 / 5 : ℝ) = x₀ * κ := by
      rw [hκ]; nth_rewrite 2 [← Real.rpow_one x₀]; rw [← Real.rpow_add hx0]; norm_num
    rw [e, abs_mul, abs_of_pos hx0, e']
    calc _ ≤ x₀ * (5 * ε) := by gcongr
      _ = _ := by rw [hε]; ring
  have b6 : log t ≤ 2 * X ^ (3 / 5 : ℝ) := by
    have e1 : t ≤ 2 * X ^ (1 / 3 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      rw [mul_pow, ← Real.rpow_natCast (X ^ (1 / 3 : ℝ)), ← Real.rpow_mul hX0.le]
      norm_num
      linarith only [hS]
    have e2 : X ^ (1 / 3 : ℝ) ≤ X ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    linarith only [log_le_sub_one_of_pos (zero_lt_one.trans_le ht), e1, e2]
  have b7 : x₀ ^ (3 / 5 : ℝ) ≤ X ^ (3 / 5 : ℝ) := Real.rpow_le_rpow hx0.le hxX (by norm_num)
  have b8 : X ^ (3 / 5 : ℝ) ≤ X ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have b9 : 5 * (C₁ + 1) * x₀ ^ (3 / 5 : ℝ) ≤ 5 * (C₁ + 1) * X ^ (3 / 5 : ℝ) := by gcongr
  have b10 : |(q t / (4 * π * a t ^ 2))⁻¹ - X| ≤ |(q t / (4 * π * a t ^ 2))⁻¹ - x₀| + log t := by
    have := abs_sub_le (q t / (4 * π * a t ^ 2))⁻¹ x₀ X
    rwa [show x₀ - X = -log t by rw [hX]; ring, abs_neg, abs_of_nonneg hl] at this
  calc _ ≤ (5 * (C₁ + 1) + 2) * X ^ (3 / 5 : ℝ) := by linarith only [b10, b5, b9, b6]
    _ ≤ _ := by gcongr

/-- (4.1). -/
lemma values (h : Data C₁ x₀ T a q) (hx : 1 ≤ x₀) (hC : 0 ≤ C₁)
    (hsmall : (C₁ + 1) * x₀ ^ (-(2 / 5) : ℝ) ≤ 1 / 4)
    (hsmall' : (5 * (C₁ + 1) + 2) * x₀ ^ (-(1 / 10) : ℝ) ≤ 1 / 2)
    (ha : ∀ t, 1 ≤ t → t ≤ T → a t ∈ Icc (1 / 2 : ℝ) 2) : ∀ t, 1 ≤ t → t ≤ T →
      |(q t / (4 * π * a t ^ 2))⁻¹ - (x₀ + log t)| ≤
        (5 * (C₁ + 1) + 2) * (x₀ + log t) ^ (9 / 10 : ℝ) := by
  refine scales hx (fun t ht hS _ => start h hx hC hsmall ht hS) fun t ht hS ih hT => ?_
  obtain ⟨h1, h2, h3⟩ := half hx ht hS
  have hT' : t / 2 ≤ T := by linarith only [hT, ht]
  have i1 := ih (t / 2) ⟨h1, le_rfl⟩ hT'
  have hX1 : 1 ≤ x₀ + log (t / 2) := le_add_of_le_of_nonneg hx (log_nonneg h1)
  have i3 := step_coupling hX1
  rw [← h3] at i3
  have e1 : log (t / (t / 2)) = log 2 := by congr 1; field_simp
  have i2 := (h.step (t / 2) t h1 h2 hT' (by linarith only [ht]) (by linarith only)
    fun s hs => ha s hs.1 (hs.2.trans hT')).2
  rw [e1] at i2
  set X := x₀ + log (t / 2) with hX
  set M := 5 * (C₁ + 1) + 2 with hM
  set u := (q (t / 2) / (4 * π * a (t / 2) ^ 2))⁻¹ with hu
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have e2 : M * X ^ (9 / 10 : ℝ) ≤ X / 2 := by
    have e3 : X ^ (9 / 10 : ℝ) = X * X ^ (-(1 / 10) : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one X]; rw [← Real.rpow_add hX0]; norm_num
    have e4 : X ^ (-(1 / 10) : ℝ) ≤ x₀ ^ (-(1 / 10) : ℝ) :=
      rpow_anti hx (le_add_of_nonneg_right (log_nonneg h1)) (by norm_num)
    have e5 : M * X ^ (-(1 / 10) : ℝ) ≤ 1 / 2 := le_trans (by gcongr) hsmall'
    rw [e3, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left e5 hX0.le).trans_eq (mul_one_div X 2)
  have i4 := abs_le.1 (i1.trans e2)
  have hu1 : X / 2 ≤ u := by linarith only [i4.1]
  have hu2 : u ≤ 2 * X := by linarith only [i4.2, hX0]
  have hu0 : 0 < u := by linarith only [hu1, hX0]
  have e6 : q (t / 2) / (4 * π * a (t / 2) ^ 2) = u⁻¹ := by rw [hu, inv_inv]
  have i5 := i2 (by
    rw [e6]
    constructor
    · rw [show X⁻¹ / 2 = (2 * X)⁻¹ by rw [mul_inv]; ring]
      exact inv_anti₀ hu0 hu2
    · rw [show 2 * X⁻¹ = (X / 2)⁻¹ by rw [inv_div]; ring]
      exact inv_anti₀ (by positivity) hu1)
  have hMM : 2 ≤ M := by linarith only [hM, hC]
  have e7 : 0 ≤ (x₀ + log t) ^ (9 / 10 : ℝ) - X ^ (9 / 10 : ℝ) := by
    have : 0 ≤ X ^ (-(1 / 10) : ℝ) := by positivity
    linarith only [this, i3]
  have i7 := mul_le_mul_of_nonneg_right hMM e7
  rw [h3] at i7 i3 ⊢
  have i6 := abs_add_le ((q t / (4 * π * a t ^ 2))⁻¹ - u - log 2) (u - X)
  rw [show (q t / (4 * π * a t ^ 2))⁻¹ - u - log 2 + (u - X) =
    (q t / (4 * π * a t ^ 2))⁻¹ - (X + log 2) by ring] at i6
  linarith only [i6, i5, i1, i3, i7]

end PlanarDrift.FlowChain
