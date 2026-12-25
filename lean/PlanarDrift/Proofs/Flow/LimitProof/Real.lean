module

public import PlanarDrift.Proofs.Flow.LimitProof.Long

/-! The real-variable part of Proposition 4.4 (`Flow.Limit.Stmt`, §4.2, proof §7.9), second half:
the middle range and the small lengths, and the gluing of the three ranges. The long range is in
`LimitProof/Long.lean`. -/

public section

open Filter Topology Set Real

namespace PlanarDrift.FlowLimit

variable {x₀ C₃ C_R C₀ ahom : ℝ} {a : ℝ → ℝ}

/-- The middle range `x₀^{1/16} ≤ r ≤ 8 x₀^{1/3}`: `Flow.Middle` up to `2 x₀^{1/3}` and two steps,
compared with the long range at `8 x₀^{1/3}`. -/
private lemma middle_range (h : Hyps x₀ C₃ C_R C₀ ahom a) {r : ℝ}
    (hr : x₀ ^ (1 / 16 : ℝ) ≤ r) (hr' : r ≤ 8 * x₀ ^ (1 / 3 : ℝ)) :
    |a r - ahom - 2 * ahom * (x₀ + log r)⁻¹| ≤
      (longConst C₃ C_R + 21) * x₀⁻¹ ^ (11 / 10 : ℝ) := by
  have hx := h.large
  have hx0 : 0 < x₀ := by linarith
  have hκ : 1 ≤ x₀ ^ (1 / 16 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hr1 : 1 ≤ r := hκ.trans hr
  have hl := log_nonneg hr1
  set ρ := 2 * x₀ ^ (1 / 3 : ℝ) with hρ
  have hρ3 : 1 ≤ x₀ ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hρ2 : 2 ≤ ρ := by linarith
  have hlρ := log_nonneg (by linarith : 1 ≤ ρ)
  set γ := x₀⁻¹ with hγ
  have hγ0 : 0 < γ := by rw [hγ]; exact inv_pos.2 hx0
  have hγ1 : γ ≤ 1 := by rw [hγ]; exact inv_le_one_of_one_le₀ (by linarith)
  have gle : ∀ t, 1 ≤ t → (x₀ + log t)⁻¹ ≤ γ := fun t ht =>
    inv_anti₀ hx0 (by linarith [log_nonneg ht])
  have gpow : ∀ t, 1 ≤ t → ∀ p : ℝ, 0 ≤ p → (x₀ + log t)⁻¹ ^ p ≤ γ ^ p := fun t ht p hp =>
    Real.rpow_le_rpow (inv_nonneg.2 (by linarith [log_nonneg ht])) (gle t ht) hp
  set M := γ ^ (11 / 10 : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have h85 : γ ^ (8 / 5 : ℝ) ≤ M := Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 (by norm_num)
  have stepρ : ∀ t t', ρ ≤ t → t ≤ t' → t' ≤ 2 * t → |a t' - a t| ≤ M := by
    intro t t' ht htt ht2
    obtain ⟨t1, t2⟩ := long_of (t := t) hx (by rwa [← hρ])
    exact (h.step t t' t1 t2 htt ht2).trans ((gpow t t1 _ (by norm_num)).trans h85)
  -- the comparison of `a r` with `a (4ρ)`
  have mid : |a r - a (4 * ρ)| ≤ 5 * M := by
    have top : |a (4 * ρ) - a ρ| ≤ 2 * M := by
      have c1 := stepρ ρ (2 * ρ) le_rfl (by linarith) le_rfl
      have c2 := stepρ (2 * ρ) (4 * ρ) (by linarith) (by linarith) (by linarith)
      have := abs_sub_le (a (4 * ρ)) (a (2 * ρ)) (a ρ)
      linarith
    have low : |a r - a ρ| ≤ 2 * M := by
      rcases le_or_gt r ρ with c | c
      · have hκρ : x₀ ^ (1 / 16 : ℝ) ≤ ρ := by
          have : x₀ ^ (1 / 16 : ℝ) ≤ x₀ ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith
        have c1 : ρ ≤ 2 * (x₀ + log ρ) ^ (1 / 3 : ℝ) := by
          rw [hρ]
          gcongr
          rw [← hρ]; linarith
        have c2 := h.middle r ρ hr c c1
        rw [abs_sub_comm]
        exact c2.trans ((gpow ρ (by linarith) _ (by norm_num)).trans (by linarith))
      · rcases le_or_gt r (2 * ρ) with c' | c'
        · linarith [stepρ ρ r le_rfl c.le c']
        · have c1 := stepρ ρ (2 * ρ) le_rfl (by linarith) le_rfl
          have c2 := stepρ (2 * ρ) r (by linarith) c'.le (by linarith)
          have := abs_sub_le (a r) (a (2 * ρ)) (a ρ)
          linarith
    have := abs_sub_le (a r) (a ρ) (a (4 * ρ))
    rw [abs_sub_comm (a ρ)] at this
    linarith
  -- the long range at `4ρ`
  have e4 : 4 * ρ = 8 * x₀ ^ (1 / 3 : ℝ) := by rw [hρ]; ring
  have h4ρ : 1 ≤ 4 * ρ := by linarith
  have lr := long_range h (r := 4 * ρ) e4.ge
  have hL0 := longConst_nonneg C₃ C_R
  have lr' := lr.trans (mul_le_mul_of_nonneg_left (gpow (4 * ρ) h4ρ _ (by norm_num)) hL0)
  rw [← hM] at lr'
  -- the two numbers `g`
  have gg : |(x₀ + log (4 * ρ))⁻¹ - (x₀ + log r)⁻¹| ≤ 4 * M := by
    set v := (x₀ + log (4 * ρ))⁻¹ with hv
    set w := (x₀ + log r)⁻¹ with hw
    have hl4 := log_nonneg h4ρ
    have hv0 : 0 < v := by rw [hv]; exact inv_pos.2 (by linarith)
    have hw0 : 0 < w := by rw [hw]; exact inv_pos.2 (by linarith)
    have hle : log r ≤ log (4 * ρ) := log_le_log (by linarith) (by rwa [e4])
    have hvw : v ≤ w := inv_anti₀ (by linarith) (by linarith)
    have e : w - v = w * v * (log (4 * ρ) - log r) := by
      have a1 : x₀ + log r ≠ 0 := by linarith
      have a2 : x₀ + log (4 * ρ) ≠ 0 := by linarith
      rw [hv, hw]; field_simp; ring
    have l8 : log (4 * ρ) ≤ 4 * x₀ ^ (9 / 10 : ℝ) := by
      have c1 : log (4 * ρ) = 3 * log 2 + log x₀ / 3 := by
        rw [e4, log_mul (by norm_num) (by positivity), log_rpow hx0,
          show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
        push_cast; ring
      have c2 := log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 9 / 10)
      have c3 : 1 ≤ x₀ ^ (9 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have := FlowChain.log_two_bounds.2
      linarith
    have e11 : γ * γ * x₀ ^ (9 / 10 : ℝ) = M := by
      have c1 : x₀ ^ (9 / 10 : ℝ) = γ ^ (-(9 / 10) : ℝ) := by
        rw [hγ, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le, inv_inv]
      rw [c1, hM, ← sq, ← Real.rpow_natCast γ 2, ← Real.rpow_add hγ0]
      norm_num
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hvw), e]
    have c1 : log (4 * ρ) - log r ≤ 4 * x₀ ^ (9 / 10 : ℝ) := by linarith
    calc _ ≤ γ * γ * (4 * x₀ ^ (9 / 10 : ℝ)) :=
          mul_le_mul (mul_le_mul (gle r hr1) (gle (4 * ρ) h4ρ) hv0.le hγ0.le) c1
            (sub_nonneg.2 hle) (by positivity)
      _ = 4 * (γ * γ * x₀ ^ (9 / 10 : ℝ)) := by ring
      _ = 4 * M := by rw [e11]
  have ham := ahom_mem h
  have p : |2 * ahom * ((x₀ + log (4 * ρ))⁻¹ - (x₀ + log r)⁻¹)| ≤ 16 * M := by
    rw [abs_mul, abs_of_nonneg (by linarith [ham.1] : (0 : ℝ) ≤ 2 * ahom)]
    calc _ ≤ 4 * (4 * M) := by
          gcongr
          linarith [ham.2]
      _ = _ := by ring
  have e : a r - ahom - 2 * ahom * (x₀ + log r)⁻¹ = (a r - a (4 * ρ)) +
      (a (4 * ρ) - ahom - 2 * ahom * (x₀ + log (4 * ρ))⁻¹) +
      2 * ahom * ((x₀ + log (4 * ρ))⁻¹ - (x₀ + log r)⁻¹) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (((add_le_add (abs_add_le _ _) le_rfl).trans
    (add_le_add (add_le_add mid lr') p)).trans (le_of_eq ?_))
  ring

/-- Proposition 4.4 for functions of the length: the two bounds, with a constant which depends only
on
`C₃`, `C_R`, `C₀`. -/
theorem limit_bounds (C₃ C_R C₀ : ℝ) : ∃ C : ℝ, ∀ (x₀ ahom : ℝ) (a : ℝ → ℝ),
    Hyps x₀ C₃ C_R C₀ ahom a →
      (∀ r, 1 ≤ r → |a r - ahom| ≤ C * (x₀ + log r)⁻¹) ∧
      ∀ r, 1 ≤ r → x₀ ^ (1 / 16 : ℝ) ≤ r →
        |a r - ahom - 2 * ahom * (x₀ + log r)⁻¹| ≤ C * (x₀ + log r)⁻¹ ^ (11 / 10 : ℝ) := by
  set C₂ := 4 * (longConst C₃ C_R + 21) with hC₂
  set C := 2 * (2 * |C₀| + 4 + C₂) with hC
  refine ⟨C, fun x₀ ahom a h => ?_⟩
  have hx := h.large
  have hx0 : 0 < x₀ := by linarith
  have hκ : 1 ≤ x₀ ^ (1 / 16 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hL0 := longConst_nonneg C₃ C_R
  have hLC : longConst C₃ C_R ≤ C₂ := by rw [hC₂]; linarith
  have hC20 : 0 ≤ C₂ := hL0.trans hLC
  have hC2C : C₂ ≤ C := by rw [hC]; linarith [abs_nonneg C₀]
  have hC40 : 4 + C₂ ≤ C := by rw [hC]; linarith [abs_nonneg C₀]
  have hρ3 : 1 ≤ x₀ ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have l8 : log (8 * x₀ ^ (1 / 3 : ℝ)) ≤ x₀ := by
    have c1 : log (8 * x₀ ^ (1 / 3 : ℝ)) = 3 * log 2 + log x₀ / 3 := by
      rw [log_mul (by norm_num) (by positivity), log_rpow hx0,
        show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
      push_cast; ring
    have c2 := log_le_sub_one_of_pos hx0
    have := FlowChain.log_two_bounds.2
    linarith
  -- `g₀ ≤ 2 g_r` in the middle and small ranges
  have low : ∀ r, 1 ≤ r → r ≤ 8 * x₀ ^ (1 / 3 : ℝ) → x₀⁻¹ ≤ 2 * (x₀ + log r)⁻¹ := by
    intro r hr hr'
    have c1 := (log_le_log (by linarith) hr').trans l8
    have c2 := log_nonneg hr
    rw [show 2 * (x₀ + log r)⁻¹ = ((x₀ + log r) / 2)⁻¹ by rw [inv_div]; ring]
    exact inv_anti₀ (by linarith) (by linarith)
  have second : ∀ r, 1 ≤ r → x₀ ^ (1 / 16 : ℝ) ≤ r →
      |a r - ahom - 2 * ahom * (x₀ + log r)⁻¹| ≤ C₂ * (x₀ + log r)⁻¹ ^ (11 / 10 : ℝ) := by
    intro r hr hr'
    have hl := log_nonneg hr
    have hu0 : 0 < (x₀ + log r)⁻¹ := inv_pos.2 (by linarith)
    have hu11 : 0 ≤ (x₀ + log r)⁻¹ ^ (11 / 10 : ℝ) := Real.rpow_nonneg hu0.le _
    rcases le_total (8 * x₀ ^ (1 / 3 : ℝ)) r with c | c
    · exact (long_range h c).trans (by gcongr)
    · refine (middle_range h hr' c).trans ?_
      have c1 : x₀⁻¹ ^ (11 / 10 : ℝ) ≤ 4 * (x₀ + log r)⁻¹ ^ (11 / 10 : ℝ) := by
        calc _ ≤ (2 * (x₀ + log r)⁻¹) ^ (11 / 10 : ℝ) :=
              Real.rpow_le_rpow (inv_nonneg.2 hx0.le) (low r hr c) (by norm_num)
          _ = 2 ^ (11 / 10 : ℝ) * (x₀ + log r)⁻¹ ^ (11 / 10 : ℝ) :=
              Real.mul_rpow (by norm_num) hu0.le
          _ ≤ _ := by
            gcongr
            calc (2 : ℝ) ^ (11 / 10 : ℝ) ≤ 2 ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 4 := by norm_num
      rw [hC₂, mul_comm 4, mul_assoc]
      exact mul_le_mul_of_nonneg_left c1 (by linarith)
  have ham := ahom_mem h
  have first : ∀ r, 1 ≤ r → x₀ ^ (1 / 16 : ℝ) ≤ r →
      |a r - ahom| ≤ (4 + C₂) * (x₀ + log r)⁻¹ := by
    intro r hr hr'
    have hl := log_nonneg hr
    set u := (x₀ + log r)⁻¹ with hu
    have hu0 : 0 < u := by rw [hu]; exact inv_pos.2 (by linarith)
    have hu1 : u ≤ 1 := by rw [hu]; exact inv_le_one_of_one_le₀ (by linarith)
    have c1 : u ^ (11 / 10 : ℝ) ≤ u := by
      have := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num : (1 : ℝ) ≤ 11 / 10)
      rwa [Real.rpow_one] at this
    have c2 := (second r hr hr').trans (mul_le_mul_of_nonneg_left c1 hC20)
    have c3 : |2 * ahom * u| ≤ 4 * u := by
      rw [abs_of_nonneg (mul_nonneg (by linarith [ham.1]) hu0.le)]
      gcongr
      linarith [ham.2]
    have c4 := abs_add_le (a r - ahom - 2 * ahom * u) (2 * ahom * u)
    rw [sub_add_cancel] at c4
    linarith
  refine ⟨fun r hr => ?_, fun r hr hr' => (second r hr hr').trans ?_⟩
  swap
  · exact mul_le_mul_of_nonneg_right hC2C
      (Real.rpow_nonneg (inv_nonneg.2 (by linarith [log_nonneg hr])) _)
  have hl := log_nonneg hr
  have hu0 : 0 ≤ (x₀ + log r)⁻¹ := inv_nonneg.2 (by linarith)
  rcases le_total (x₀ ^ (1 / 16 : ℝ)) r with c | c
  · exact (first r hr c).trans (mul_le_mul_of_nonneg_right hC40 hu0)
  · have k1 := first _ hκ le_rfl
    have k2 := h.small _ hκ le_rfl
    have k3 := h.small r hr c
    have k4 : (x₀ + log (x₀ ^ (1 / 16 : ℝ)))⁻¹ ≤ x₀⁻¹ :=
      inv_anti₀ hx0 (by linarith [log_nonneg hκ])
    have k5 : C₀ / x₀ ≤ |C₀| * x₀⁻¹ := by
      rw [div_eq_mul_inv]
      gcongr
      exact le_abs_self _
    have k6 : x₀⁻¹ ≤ 2 * (x₀ + log r)⁻¹ := by
      refine low r hr (c.trans ?_)
      have : x₀ ^ (1 / 16 : ℝ) ≤ x₀ ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have k7 := k1.trans (mul_le_mul_of_nonneg_left k4 (by linarith : (0 : ℝ) ≤ 4 + C₂))
    have t1 := abs_sub_le (a r) 1 (a (x₀ ^ (1 / 16 : ℝ)))
    have t2 := abs_sub_le (a r) (a (x₀ ^ (1 / 16 : ℝ))) ahom
    rw [abs_sub_comm 1] at t1
    have t3 : |a r - ahom| ≤ (2 * |C₀| + 4 + C₂) * x₀⁻¹ := by linarith
    refine t3.trans ?_
    calc _ ≤ (2 * |C₀| + 4 + C₂) * (2 * (x₀ + log r)⁻¹) :=
          mul_le_mul_of_nonneg_left k6 (by positivity)
      _ = _ := by rw [hC]; ring

end PlanarDrift.FlowLimit
