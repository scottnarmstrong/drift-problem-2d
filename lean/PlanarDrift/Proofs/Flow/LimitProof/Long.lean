module

public import PlanarDrift.Defs.FlowThree
public import PlanarDrift.Proofs.Flow.AssemblyChain

/-! The real-variable part of Proposition 4.4 (`Flow.Limit.Stmt`, §4.2, proof §7.9), first half:
a function `a` of the length, the numbers `g_t = (x₀ + log t)⁻¹`, so that
`1/g_{2t} = 1/g_t + log 2`, what is known of `a` on the three ranges of lengths, and the long range:
the sum over the lengths `2ⁿ r` and the passage from `three ā` to `ā`. No probability is used
here. -/

public section

open Filter Topology Set Real

namespace PlanarDrift.FlowLimit

/-- What is known of `a = ā` and its limit: the bounds, the rate from `Flow.Running`, the steps from
`Flow.Step`, the combination of three lengths from `Flow.StepThree`, the middle range from
`Flow.Middle`, and the small lengths from `BC.SmallLengths`. -/
structure Hyps (x₀ C₃ C_R C₀ ahom : ℝ) (a : ℝ → ℝ) : Prop where
  large : 8 ≤ x₀
  bound : ∀ t, 1 ≤ t → a t ∈ Icc (1 / 2 : ℝ) 2
  lim : Tendsto a atTop (𝓝 ahom)
  rate : ∀ s t, 1 ≤ s → s ≤ t → |a t - a s| ≤ C_R * (x₀ + log s)⁻¹ ^ (3 / 5 : ℝ)
  step : ∀ t t', 1 ≤ t → x₀ + log t ≤ t ^ 3 → t ≤ t' → t' ≤ 2 * t →
    |a t' - a t| ≤ (x₀ + log t)⁻¹ ^ (8 / 5 : ℝ)
  three_step : ∀ t t', 1 ≤ t → x₀ + log t ≤ t ^ 3 → t ≤ t' → t' ≤ 2 * t →
    |three a t' - three a t + 9 / 8 * a t * (x₀ + log t)⁻¹ ^ 2 * log (t' / t)| ≤
      C₃ * (x₀ + log t)⁻¹ ^ (21 / 10 : ℝ)
  middle : ∀ r r', x₀ ^ (1 / 16 : ℝ) ≤ r → r ≤ r' → r' ≤ 2 * (x₀ + log r') ^ (1 / 3 : ℝ) →
    |a r' - a r| ≤ (x₀ + log r')⁻¹ ^ (11 / 10 : ℝ)
  small : ∀ r, 1 ≤ r → r ≤ x₀ ^ (1 / 16 : ℝ) → |a r - 1| ≤ C₀ / x₀

variable {x₀ C₃ C_R C₀ ahom : ℝ} {a : ℝ → ℝ}

/-- `g_t → 0`. -/
private lemma tendsto_g (x₀ : ℝ) : Tendsto (fun t => (x₀ + log t)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_log_atTop)

lemma ahom_mem (h : Hyps x₀ C₃ C_R C₀ ahom a) : ahom ∈ Icc (1 / 2 : ℝ) 2 :=
  isClosed_Icc.mem_of_tendsto h.lim
    (by filter_upwards [eventually_ge_atTop 1] with t ht using h.bound t ht)

/-- The rate of convergence which `Flow.Running` gives. -/
private lemma rate_lim (h : Hyps x₀ C₃ C_R C₀ ahom a) {s : ℝ} (hs : 1 ≤ s) :
    |a s - ahom| ≤ C_R * (x₀ + log s)⁻¹ ^ (3 / 5 : ℝ) := by
  rw [abs_sub_comm]
  refine le_of_tendsto ((h.lim.sub_const (a s)).abs) ?_
  filter_upwards [eventually_ge_atTop s] with t ht using h.rate s t hs ht

/-- The condition of the steps holds for all `t ≥ 2 x₀^{1/3}`. -/
lemma long_of {x₀ t : ℝ} (hx : 8 ≤ x₀) (ht : 2 * x₀ ^ (1 / 3 : ℝ) ≤ t) :
    1 ≤ t ∧ x₀ + log t ≤ t ^ 3 := by
  have h1 : 1 ≤ x₀ ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith only [hx]) (by norm_num)
  have h2 : (x₀ ^ (1 / 3 : ℝ)) ^ 3 = x₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hx])]
    norm_num
  have h3 : (2 * x₀ ^ (1 / 3 : ℝ)) ^ 3 ≤ t ^ 3 := by gcongr
  rw [mul_pow, h2] at h3
  have h4 : 2 ≤ t := by linarith only [h1, ht]
  have h5 : log t ≤ t - 1 := log_le_sub_one_of_pos (by linarith only [h4])
  have h6 : 4 * t ≤ t ^ 3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two h4 2))
      (by linarith only [h4])
  exact ⟨by linarith only [h4], by linarith only [hx, h3, h5, h6]⟩

/-- One dyadic step of the combination of three lengths, with `ā_t` replaced by `ahom`. -/
private lemma dyadic (h : Hyps x₀ C₃ C_R C₀ ahom a) {s : ℝ} (hs : 1 ≤ s)
    (hlong : x₀ + log s ≤ s ^ 3) {u v w : ℝ} (hu : u = (x₀ + log s)⁻¹)
    (hv : v = (x₀ + log (2 * s))⁻¹) (hw : u ≤ w) :
    |three a (2 * s) - three a s + 9 / 8 * ahom * (u - v)| ≤
      3 * (|C₃| + 9 / 8 * (|C_R| + 2)) * w ^ (1 / 10 : ℝ) * (u - v) := by
  have hx := h.large
  have hl := log_nonneg hs
  obtain ⟨l1, l2⟩ := FlowChain.log_two_bounds
  set X := x₀ + log s with hX
  have hX1 : 1 ≤ X := by linarith only [hX, hx, hl]
  have hX0 : 0 < X := by linarith only [hX1]
  have e2 : x₀ + log (2 * s) = X + log 2 := by
    rw [log_mul two_ne_zero (zero_lt_one.trans_le hs).ne', hX]; ring
  rw [e2] at hv
  have hu0 : 0 < u := by rw [hu]; positivity
  have hv0 : 0 < v := by rw [hv]; exact inv_pos.2 (by linarith only [hX0, l1])
  have hu1 : u ≤ 1 := by rw [hu]; exact inv_le_one_of_one_le₀ hX1
  have huv : u - v = log 2 * u * v := by
    rw [hu, hv]
    have : X + log 2 ≠ 0 := by linarith only [hX0, l1]
    field_simp
    ring
  have hvu : v ≤ u := by rw [hu, hv]; exact inv_anti₀ hX0 (by linarith only [l1])
  have huv2 : u ≤ 2 * v := by
    rw [hu, hv, show 2 * (X + log 2)⁻¹ = ((X + log 2) / 2)⁻¹ by rw [inv_div]; ring]
    exact inv_anti₀ (by linarith only [hX0, l1]) (by linarith only [hX1, l2])
  have h3 := h.three_step s (2 * s) hs hlong (by linarith only [hs]) le_rfl
  rw [← hX, ← hu, mul_div_cancel_right₀ _ (zero_lt_one.trans_le hs).ne'] at h3
  have hr := rate_lim h hs
  rw [← hX, ← hu] at hr
  have ham := ahom_mem h
  set P := u ^ (21 / 10 : ℝ) with hP
  have hP0 : 0 ≤ P := by positivity
  have p1 : u ^ (3 / 5 : ℝ) * u ^ 2 ≤ P := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
  have p2 : u ^ 3 ≤ P := by
    rw [← Real.rpow_natCast u 3]
    exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
  -- the difference between `a_s u²` and `ahom u v`
  have d1 : |a s * u ^ 2 - ahom * (u * v)| ≤ (|C_R| + 2) * P := by
    have e : a s * u ^ 2 - ahom * (u * v) = (a s - ahom) * u ^ 2 + ahom * u * (u - v) := by
      ring
    have c1 : |(a s - ahom) * u ^ 2| ≤ |C_R| * P := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
      calc _ ≤ |C_R| * u ^ (3 / 5 : ℝ) * u ^ 2 := by
            gcongr
            exact hr.trans (by gcongr; exact le_abs_self _)
        _ = |C_R| * (u ^ (3 / 5 : ℝ) * u ^ 2) := by ring
        _ ≤ _ := by gcongr
    have c2 : |ahom * u * (u - v)| ≤ 2 * P := by
      have c3 : u - v ≤ u ^ 2 := by
        rw [huv, sq]
        calc log 2 * u * v ≤ 1 * u * u := by gcongr; linarith only [l2]
          _ = _ := by ring
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith only [ham.1]) hu0.le)
        (sub_nonneg.2 hvu))]
      calc _ ≤ 2 * u * u ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right ham.2 hu0.le) c3 (sub_nonneg.2 hvu)
              (by positivity)
        _ = 2 * u ^ 3 := by ring
        _ ≤ _ := by gcongr
    rw [e]
    exact (abs_add_le _ _).trans (by linarith only [c1, c2])
  -- `u^{21/10}` against the telescoping difference
  have p3 : P ≤ 3 * w ^ (1 / 10 : ℝ) * (u - v) := by
    have c1 : u ^ 2 ≤ 3 * (u - v) := by
      have : u ^ 2 ≤ u * (2 * v) := by rw [sq]; gcongr
      have h0 : 0 ≤ u * v := by positivity
      rw [huv]
      linarith only [this, mul_le_mul_of_nonneg_right (by linarith only [l1] : 2 ≤ 3 * log 2) h0]
    have c2 : P = u ^ (1 / 10 : ℝ) * u ^ 2 := by
      rw [hP, ← Real.rpow_natCast u 2, ← Real.rpow_add hu0]; norm_num
    have c3 : u ^ (1 / 10 : ℝ) ≤ w ^ (1 / 10 : ℝ) := Real.rpow_le_rpow hu0.le hw (by norm_num)
    have c4 : 0 ≤ w ^ (1 / 10 : ℝ) := Real.rpow_nonneg (hu0.le.trans hw) _
    rw [c2]
    calc _ ≤ w ^ (1 / 10 : ℝ) * (3 * (u - v)) := by gcongr
      _ = _ := by ring
  have e : three a (2 * s) - three a s + 9 / 8 * ahom * (u - v) =
      (three a (2 * s) - three a s + 9 / 8 * a s * u ^ 2 * log 2) -
        9 / 8 * log 2 * (a s * u ^ 2 - ahom * (u * v)) := by
    rw [huv]; ring
  have d2 : |9 / 8 * log 2 * (a s * u ^ 2 - ahom * (u * v))| ≤ 9 / 8 * ((|C_R| + 2) * P) := by
    rw [abs_mul, abs_of_nonneg (by linarith only [l1] : (0 : ℝ) ≤ 9 / 8 * log 2)]
    exact mul_le_mul (by linarith only [l2]) d1 (abs_nonneg _) (by norm_num)
  have d3 : |three a (2 * s) - three a s + 9 / 8 * a s * u ^ 2 * log 2| ≤ |C₃| * P :=
    h3.trans (by gcongr; exact le_abs_self _)
  rw [e]
  refine (abs_sub _ _).trans ?_
  calc _ ≤ (|C₃| + 9 / 8 * (|C_R| + 2)) * P := by linarith only [d2, d3]
    _ ≤ (|C₃| + 9 / 8 * (|C_R| + 2)) * (3 * w ^ (1 / 10 : ℝ) * (u - v)) := by gcongr
    _ = _ := by ring

/-- The constant of the long range. -/
noncomputable def longConst (C₃ C_R : ℝ) : ℝ := 5 + 6 * (|C₃| + 9 / 8 * (|C_R| + 2))

lemma longConst_nonneg (C₃ C_R : ℝ) : 0 ≤ longConst C₃ C_R := by unfold longConst; positivity

/-- The long range `r ≥ 8 x₀^{1/3}`: the sum over the lengths `2ⁿ r`, and the passage from
`three ā` to `ā`. -/
lemma long_range (h : Hyps x₀ C₃ C_R C₀ ahom a) {r : ℝ}
    (hr : 8 * x₀ ^ (1 / 3 : ℝ) ≤ r) :
    |a r - ahom - 2 * ahom * (x₀ + log r)⁻¹| ≤
      longConst C₃ C_R * (x₀ + log r)⁻¹ ^ (11 / 10 : ℝ) := by
  have hx := h.large
  have h4 : 2 * x₀ ^ (1 / 3 : ℝ) ≤ r / 4 := by linarith only [hr]
  have hρ : 1 ≤ x₀ ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith only [hx]) (by norm_num)
  have hr8 : 8 ≤ r := by linarith only [hr, hρ]
  have hr1 : 1 ≤ r := by linarith only [hr8]
  have hl := log_nonneg hr1
  set X := x₀ + log r with hX
  have hX1 : 1 ≤ X := by linarith only [hX, hx, hl]
  set u := X⁻¹ with hu
  have hu0 : 0 < u := by rw [hu]; exact inv_pos.2 (by linarith only [hX1])
  have hu1 : u ≤ 1 := by rw [hu]; exact inv_le_one_of_one_le₀ hX1
  set K := |C₃| + 9 / 8 * (|C_R| + 2) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  -- the finite sums
  have mono : ∀ n : ℕ, r ≤ 2 ^ n * r := fun n =>
    le_mul_of_one_le_left (by linarith only [hr1]) (one_le_pow₀ one_le_two)
  have sum : ∀ n : ℕ, |three a (2 ^ n * r) - three a r +
      9 / 8 * ahom * (u - (x₀ + log (2 ^ n * r))⁻¹)| ≤
      3 * K * u ^ (1 / 10 : ℝ) * (u - (x₀ + log (2 ^ n * r))⁻¹) := by
    intro n
    induction n with
    | zero => simp [← hX, ← hu]
    | succ n ih =>
      set s := 2 ^ n * r with hs
      have es : 2 ^ (n + 1) * r = 2 * s := by rw [hs, pow_succ]; ring
      rw [es]
      have hrs : r ≤ s := mono n
      have hs2 : 2 * x₀ ^ (1 / 3 : ℝ) ≤ s := by linarith only [h4, hrs, hr1]
      obtain ⟨s1, s2⟩ := long_of hx hs2
      have hsu : (x₀ + log s)⁻¹ ≤ u := by
        rw [hu]
        have := log_le_log (by linarith only [hr8]) hrs
        exact inv_anti₀ (by linarith only [hX, hX1]) (by linarith only [hX, this])
      have d := dyadic h s1 s2 rfl rfl hsu
      rw [← hK] at d
      have e : three a (2 * s) - three a r + 9 / 8 * ahom * (u - (x₀ + log (2 * s))⁻¹) =
          (three a s - three a r + 9 / 8 * ahom * (u - (x₀ + log s)⁻¹)) +
          (three a (2 * s) - three a s +
            9 / 8 * ahom * ((x₀ + log s)⁻¹ - (x₀ + log (2 * s))⁻¹)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add ih d).trans (le_of_eq ?_))
      ring
  -- the limit
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * r) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      (by linarith only [hr1])
  have hd : ∀ d : ℝ, 0 < d → Tendsto (fun n : ℕ => a (2 ^ n * r / d)) atTop (𝓝 ahom) :=
    fun d hd => h.lim.comp (h2.atTop_div_const hd)
  have h3 : Tendsto (fun n : ℕ => three a (2 ^ n * r)) atTop (𝓝 (9 / 16 * ahom)) := by
    have := ((h.lim.comp h2).sub ((hd 2 two_pos).const_mul (1 / 2))).add
      ((hd 4 (by norm_num)).const_mul (1 / 16))
    rw [show 9 / 16 * ahom = ahom - 1 / 2 * ahom + 1 / 16 * ahom by ring]
    refine this.congr fun n => ?_
    simp [three, smul_eq_mul]
  have hg : Tendsto (fun n : ℕ => (x₀ + log (2 ^ n * r))⁻¹) atTop (𝓝 0) := (tendsto_g x₀).comp h2
  have hlim : |9 / 16 * ahom - three a r + 9 / 8 * ahom * (u - 0)| ≤
      3 * K * u ^ (1 / 10 : ℝ) * (u - 0) :=
    le_of_tendsto_of_tendsto'
      (((h3.sub_const _).add ((hg.const_sub u).const_mul (9 / 8 * ahom))).abs)
      ((hg.const_sub u).const_mul _) sum
  rw [sub_zero] at hlim
  have e11 : u ^ (1 / 10 : ℝ) * u = u ^ (11 / 10 : ℝ) := by
    rw [← Real.rpow_add_one hu0.ne']; norm_num
  rw [mul_assoc (3 * K), e11] at hlim
  -- from `three ā` to `ā`
  have hhalf : x₀ + log r ≤ 2 * (x₀ + log (r / 4)) := by
    have e : log (r / 4) = log r - 2 * log 2 := by
      rw [log_div (by linarith) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
    have := FlowChain.log_two_bounds.2
    linarith only [e, this, hx, hl]
  have g4 : ∀ t, r / 4 ≤ t → (x₀ + log t)⁻¹ ^ (8 / 5 : ℝ) ≤ 4 * u ^ (8 / 5 : ℝ) := by
    intro t ht
    have t1 : 1 ≤ t := by linarith only [ht, hr8]
    have tl := log_nonneg t1
    have l4 := log_le_log (by linarith only [hr8] : 0 < r / 4) ht
    have c1 : (x₀ + log t)⁻¹ ≤ 2 * u := by
      rw [hu, show 2 * X⁻¹ = (X / 2)⁻¹ by rw [inv_div]; ring]
      exact inv_anti₀ (by linarith only [hX1]) (by linarith only [hhalf, hX, l4])
    calc _ ≤ (2 * u) ^ (8 / 5 : ℝ) :=
          Real.rpow_le_rpow (inv_nonneg.2 (by linarith only [tl, hx])) c1 (by norm_num)
      _ = 2 ^ (8 / 5 : ℝ) * u ^ (8 / 5 : ℝ) := Real.mul_rpow (by norm_num) hu0.le
      _ ≤ 4 * u ^ (8 / 5 : ℝ) := by
        gcongr
        calc (2 : ℝ) ^ (8 / 5 : ℝ) ≤ 2 ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
  have step1 : ∀ t, 2 * x₀ ^ (1 / 3 : ℝ) ≤ t → r / 4 ≤ t → |a (2 * t) - a t| ≤
      4 * u ^ (8 / 5 : ℝ) := fun t ht ht' => by
    obtain ⟨t1, t2⟩ := long_of hx ht
    exact (h.step t (2 * t) t1 t2 (by linarith only [t1]) le_rfl).trans (g4 t ht')
  have s1 := step1 (r / 4) h4 le_rfl
  have s2 := step1 (r / 2) (by linarith only [h4, hr1]) (by linarith only [hr1])
  rw [show 2 * (r / 4) = r / 2 by ring] at s1
  rw [show 2 * (r / 2) = r by ring] at s2
  have t1 : |three a r - 9 / 16 * a r| ≤ 5 / 2 * u ^ (8 / 5 : ℝ) := by
    have e : three a r - 9 / 16 * a r =
        1 / 2 * (a r - a (r / 2)) - 1 / 16 * ((a r - a (r / 2)) + (a (r / 2) - a (r / 4))) := by
      simp only [three, smul_eq_mul]; ring
    have b1 := abs_le.1 s1
    have b2 := abs_le.1 s2
    have : 0 ≤ u ^ (8 / 5 : ℝ) := by positivity
    rw [e, abs_le]
    constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, this]
  have h85 : u ^ (8 / 5 : ℝ) ≤ u ^ (11 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
  have h11 : 0 ≤ u ^ (11 / 10 : ℝ) := by positivity
  have b1 := abs_le.1 t1
  have b2 := abs_le.1 hlim
  have hKu : 0 ≤ K * u ^ (11 / 10 : ℝ) := mul_nonneg hK0 h11
  rw [longConst, ← hK, abs_le]
  constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, h85, h11, hKu]

end PlanarDrift.FlowLimit
