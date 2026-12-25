module

public import PlanarDrift.Proofs.Model.Resolvent.Kernel

/-! `Resolvent.Solves` for bounded functions, with the bounds in terms of an exponential weight
(§1.4, §7.8). The gradient `p` of `u = A q` is bounded; `q` contains `η b·p`, and the step
is a contraction in the supremum norm with the weight. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Res

variable {η Λ : ℝ} {b : Plane → Plane}

theorem exp_weight_le {κ : ℝ} (hκ : 0 ≤ κ) (x y z : Plane) :
    Real.exp (κ * ‖y - z‖) ≤ Real.exp (κ * ‖x - z‖) * Real.exp (κ * ‖x - y‖) := by
  rw [← Real.exp_add, ← mul_add]
  gcongr
  rw [add_comm, norm_sub_rev x y]
  exact norm_sub_le_norm_sub_add_norm_sub y x z

/-- `∇A q` in the supremum norm with a weight. -/
theorem norm_gconv_le_weight {κ : ℝ} (hΛ : 0 < Λ) (hκ : 0 ≤ κ)
    (hi : Integrable fun v => ‖∇ (yukawa Λ) v‖ * Real.exp (κ * ‖v‖))
    (hI : ∫ v, ‖∇ (yukawa Λ) v‖ * Real.exp (κ * ‖v‖) ≤ 2 / √Λ) {q : Plane → ℝ} {Q D : ℝ}
    (hq : IsBdd Q q) (hD0 : 0 ≤ D) (z : Plane) (hD : ∀ y, |q y| ≤ D * Real.exp (κ * ‖y - z‖))
    (x : Plane) : ‖gconv Λ q x‖ ≤ D * (2 / √Λ) * Real.exp (κ * ‖x - z‖) := by
  have h1 := (gconv_facts hΛ hq x).1
  have h2 := (hi.comp_sub_left x).const_mul (D * Real.exp (κ * ‖x - z‖))
  calc ‖gconv Λ q x‖ ≤ ∫ y, ‖q y • ∇ (yukawa Λ) (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, D * Real.exp (κ * ‖x - z‖) *
        (‖∇ (yukawa Λ) (x - y)‖ * Real.exp (κ * ‖x - y‖)) := by
        refine integral_mono h1.norm h2 fun y => ?_
        rw [norm_smul, Real.norm_eq_abs]
        calc _ ≤ D * (Real.exp (κ * ‖x - z‖) * Real.exp (κ * ‖x - y‖)) *
              ‖∇ (yukawa Λ) (x - y)‖ := by
              refine mul_le_mul_of_nonneg_right ((hD y).trans ?_) (norm_nonneg _)
              exact mul_le_mul_of_nonneg_left (exp_weight_le hκ x y z) hD0
          _ = _ := by ring
    _ = D * Real.exp (κ * ‖x - z‖) * ∫ v, ‖∇ (yukawa Λ) v‖ * Real.exp (κ * ‖v‖) := by
        rw [integral_const_mul, integral_sub_left_eq_self
          (fun v => ‖∇ (yukawa Λ) v‖ * Real.exp (κ * ‖v‖)) volume x]
    _ ≤ D * Real.exp (κ * ‖x - z‖) * (2 / √Λ) :=
        mul_le_mul_of_nonneg_left hI (mul_nonneg hD0 (Real.exp_pos _).le)
    _ = _ := by ring

theorem resolventMean_eq {r : ℝ} (f : Plane → ℝ) (x : Plane) :
    resolventMean η b r f x = (r ^ 2)⁻¹ * greenOp η b (r ^ 2)⁻¹ f x := by
  rw [resolventMean, resolventLaw, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, greenOp]

theorem resolventMean_eq_greenOp {r : ℝ} (f : Plane → ℝ) :
    resolventMean η b r f = greenOp η b (r ^ 2)⁻¹ fun y => (r ^ 2)⁻¹ * f y := by
  funext x
  rw [resolventMean_eq, greenOp, greenOp, integral_const_mul]

/-- The hypotheses on the constants: exponential moments, and the mass of `∇A` with a weight. -/
structure IsRate (η r : ℝ) (b : Plane → Plane) (C c : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  c_pos : 0 < c
  moment : ∀ x, ∫⁻ y, ENNReal.ofReal (Real.exp (c * ‖y - x‖ / r)) ∂(resolventLaw η b r x) ≤
    ENNReal.ofReal C
  grad : ∀ (Λ κ : ℝ), 0 < Λ → 0 ≤ κ → κ ≤ c * √Λ →
    Integrable (fun v => ‖∇ (yukawa Λ) v‖ * Real.exp (κ * ‖v‖)) ∧
      ∫ v, ‖∇ (yukawa Λ) v‖ * Real.exp (κ * ‖v‖) ≤ 2 / √Λ

variable {r C c : ℝ}

theorem IsRate.mono (h : IsRate η r b C c) {c' : ℝ} (hr : 0 < r) (hc' : 0 < c') (hcc : c' ≤ c) :
    IsRate η r b C c' where
  C_nonneg := h.C_nonneg
  c_pos := hc'
  moment x := (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (by gcongr)).trans (h.moment x)
  grad Λ κ hΛ hκ hκc := h.grad Λ κ hΛ hκ (hκc.trans (by gcongr))

/-- Integrability and the bound of `P_r f`, for a function of exponential growth. -/
theorem abs_resolventMean_le (hr : 0 < r) (h : IsRate η r b C c) {f : Plane → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : 0 ≤ B) (z : Plane)
    (hfB : ∀ x, |f x| ≤ B * Real.exp (c * ‖x - z‖ / r)) (x : Plane) :
    Integrable f (resolventLaw η b r x) ∧
      |resolventMean η b r f x| ≤ C * B * Real.exp (c * ‖x - z‖ / r) := by
  have hc := h.c_pos
  have hC := h.C_nonneg
  have hw : Measurable fun y : Plane => Real.exp (c * ‖y - x‖ / r) := by fun_prop
  have h1 : Integrable (fun y => Real.exp (c * ‖y - x‖ / r)) (resolventLaw η b r x) := by
    refine ⟨hw.aestronglyMeasurable, ?_⟩
    refine lt_of_eq_of_lt (lintegral_congr fun y => ?_)
      ((h.moment x).trans_lt ENNReal.ofReal_lt_top)
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2 : ∫ y, Real.exp (c * ‖y - x‖ / r) ∂(resolventLaw η b r x) ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => (Real.exp_pos _).le)
      hw.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC (h.moment x)
  have h3 : ∀ y, ‖f y‖ ≤ B * Real.exp (c * ‖x - z‖ / r) * Real.exp (c * ‖y - x‖ / r) := by
    intro y
    refine (hfB y).trans ?_
    rw [mul_assoc]
    have := exp_weight_le (κ := c / r) (by positivity) x y z
    rw [norm_sub_rev x y] at this
    simp only [div_mul_eq_mul_div] at this
    exact mul_le_mul_of_nonneg_left this hB
  have h4 := h1.const_mul (B * Real.exp (c * ‖x - z‖ / r))
  refine ⟨h4.mono' hf.aestronglyMeasurable (.of_forall h3), ?_⟩
  refine (norm_integral_le_of_norm_le h4 (.of_forall h3)).trans ?_
  rw [integral_const_mul]
  calc _ ≤ B * Real.exp (c * ‖x - z‖ / r) * C :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hB (Real.exp_pos _).le)
    _ = _ := by ring

/-- The bound of the gradient for bounded functions. -/
theorem norm_gradient_le (hr : 0 < r) (hD : IsData η (r ^ 2)⁻¹ b) (h : IsRate η r b C c)
    {A : ℝ} (hA : η * r ≤ A) {f : Plane → ℝ} {F B : ℝ} (hf : IsBdd F f) (hB : 0 ≤ B) (z : Plane)
    (hfB : ∀ x, |f x| ≤ B * Real.exp (c * ‖x - z‖ / r)) (x : Plane) :
    ‖∇ (resolventMean η b r f) x‖ ≤
      4 * (1 + 16 * A ^ 2 * C) / r * B * Real.exp (c * ‖x - z‖ / r) := by
  have hc := h.c_pos
  have hC := h.C_nonneg
  have hη := hD.eta_nonneg
  obtain ⟨q, Q, hq, e, hqe⟩ := greenOp_conv hD (hf.const_mul (r ^ 2)⁻¹)
  have hBase := hD.isBase
  obtain ⟨P, hP⟩ := (greenOp_facts hD (hf.const_mul (r ^ 2)⁻¹)).2.1
  rw [← resolventMean_eq_greenOp] at e hqe hP
  set u := resolventMean η b r f with hu
  set Λ := (r ^ 2)⁻¹ + 16 * η ^ 2 with hΛd
  have hΛ : 0 < Λ := hBase.pos
  have hs : 0 < √Λ := Real.sqrt_pos.2 hΛ
  have hrs : 1 / r ≤ √Λ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [one_div, inv_pow, hΛd]
    exact le_add_of_nonneg_right (by positivity)
  set κ := c / r with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκe : ∀ y : Plane, c * ‖y - z‖ / r = κ * ‖y - z‖ := fun y => by rw [hκ]; ring
  obtain ⟨hi, hI⟩ := h.grad Λ κ hΛ hκ0 (by rw [hκ, div_eq_mul_one_div]; gcongr)
  have hgr : ∇ u = gconv Λ q := by rw [e, gradient_conv hΛ hq]
  set a := ((r ^ 2)⁻¹ + 16 * η ^ 2 * C) * B with ha
  have ha0 : 0 ≤ a := by positivity
  have h2s : 0 ≤ 2 / √Λ := div_nonneg zero_le_two hs.le
  have hr2 : 0 ≤ (r ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg r)
  have h16 : 0 ≤ 16 * η ^ 2 := mul_nonneg (by norm_num) (sq_nonneg η)
  have hηs : η * (2 / √Λ) ≤ 1 / 2 := by
    have := hBase.eta_le
    calc η * (2 / √Λ) ≤ √Λ / 4 * (2 / √Λ) := mul_le_mul_of_nonneg_right this h2s
      _ = _ := by field_simp; norm_num
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0)
  have hstep : ∀ N : ℝ, 0 ≤ N → (∀ y, ‖∇ u y‖ ≤ N * Real.exp (κ * ‖y - z‖)) → ∀ y,
      ‖∇ u y‖ ≤ (a * (2 / √Λ) + N / 2) * Real.exp (κ * ‖y - z‖) := by
    intro N hN hy y
    rw [hgr]
    refine (norm_gconv_le_weight hΛ hκ0 hi hI hq (D := a + η * N)
      (add_nonneg ha0 (mul_nonneg hη hN)) z
      (fun y => ?_) y).trans ?_
    · have h1 := (abs_resolventMean_le hr h hf.meas hB z hfB y).2
      have h2 := hfB y
      rw [hκe] at h1 h2
      set E := Real.exp (κ * ‖y - z‖)
      have h3 : |⟪b y, ∇ u y⟫| ≤ N * E := (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hD.norm_le y)).trans (hy y))
      rw [hqe y]
      calc _ ≤ |(r ^ 2)⁻¹ * f y| + |η * ⟪b y, ∇ u y⟫| + |16 * η ^ 2 * u y| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ = (r ^ 2)⁻¹ * |f y| + η * |⟪b y, ∇ u y⟫| + 16 * η ^ 2 * |u y| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hη, abs_of_nonneg hr2,
              abs_of_nonneg h16]
        _ ≤ (r ^ 2)⁻¹ * (B * E) + η * (N * E) + 16 * η ^ 2 * (C * B * E) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2 hr2)
              (mul_le_mul_of_nonneg_left h3 hη)) (mul_le_mul_of_nonneg_left h1 h16)
        _ = _ := by rw [ha]; ring
    · refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc (a + η * N) * (2 / √Λ) = a * (2 / √Λ) + N * (η * (2 / √Λ)) := by ring
        _ ≤ a * (2 / √Λ) + N * (1 / 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hηs hN)
        _ = _ := by ring
  have hA0 : 0 ≤ 2 * (a * (2 / √Λ)) := mul_nonneg zero_le_two (mul_nonneg ha0 h2s)
  have hall : ∀ n : ℕ, ∀ y, ‖∇ u y‖ ≤
      (2 * (a * (2 / √Λ)) + P * (1 / 2) ^ n) * Real.exp (κ * ‖y - z‖) := by
    intro n
    induction n with
    | zero =>
      intro y
      have h1 : 1 ≤ Real.exp (κ * ‖y - z‖) := Real.one_le_exp (by positivity)
      calc _ ≤ P * 1 := by rw [mul_one]; exact hP y
        _ ≤ P * Real.exp (κ * ‖y - z‖) := mul_le_mul_of_nonneg_left h1 hP0
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            rw [pow_zero, mul_one]
            exact le_add_of_nonneg_left hA0
    | succ n ih =>
      intro y
      have h0 : 0 ≤ P * (1 / 2 : ℝ) ^ n := mul_nonneg hP0 (pow_nonneg (by norm_num) n)
      refine (hstep _ (add_nonneg hA0 h0) ih y).trans (le_of_eq ?_)
      rw [pow_succ]
      ring
  have hlim : ‖∇ u x‖ ≤ (2 * (a * (2 / √Λ)) + P * 0) * Real.exp (κ * ‖x - z‖) := by
    have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact ge_of_tendsto' (((ht.const_mul P).const_add _).mul_const _) fun n => hall n x
  rw [mul_zero, add_zero] at hlim
  rw [hκe]
  refine hlim.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have h1 : 2 / √Λ ≤ 2 * r := by
    rw [div_le_iff₀ hs]
    calc (2 : ℝ) = 2 * r * (1 / r) := by rw [mul_one_div, mul_div_cancel_right₀ _ hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hrs (mul_nonneg zero_le_two hr.le)
  have h2 : a ≤ (1 + 16 * A ^ 2 * C) / r ^ 2 * B := by
    rw [ha]
    refine mul_le_mul_of_nonneg_right ?_ hB
    have h3 : (η * r) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (mul_nonneg hη hr.le) hA 2
    calc (r ^ 2)⁻¹ + 16 * η ^ 2 * C = (1 + 16 * (η * r) ^ 2 * C) / r ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3 (by norm_num)) hC)) (sq_nonneg r)
  calc 2 * (a * (2 / √Λ)) ≤ 2 * ((1 + 16 * A ^ 2 * C) / r ^ 2 * B * (2 * r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 h2s (ha0.trans h2)) zero_le_two
    _ = _ := by field_simp; ring

end PlanarDrift.Res
