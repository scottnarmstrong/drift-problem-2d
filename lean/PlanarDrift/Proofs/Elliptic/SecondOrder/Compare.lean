module

public import PlanarDrift.Proofs.Elliptic.SmallA.Resolve

/-! Tools for `BC.SecondOrder` (§7.9): the identity `P_r f = v - r²η P_r (b·∇v)`,
`v = G_r * f`, used twice for a bounded function `f` with `|f(y)| ≤ |y-x|`. The remainder is of
third order in the drift. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.SecondOrder

open SmallA

variable {η r : ℝ} {b : Plane → Plane}

/-- The convolution `G_r * f`, written with the kernel of `(r⁻²-Δ)⁻¹`. -/
noncomputable def conv (r : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, yukawa (r ^ 2)⁻¹ (x - y) * ((r ^ 2)⁻¹ * f y)

theorem conv_eq (r : ℝ) (f : Plane → ℝ) (x : Plane) :
    conv r f x = ∫ y, smoothing r (x - y) * f y :=
  integral_congr_ae (.of_forall fun y => by simp only [smoothing]; ring)

/-- The facts of `Bg.YukawaConv` for `G_r * f`. -/
theorem conv_facts (hr : 0 < r) {f : Plane → ℝ} {M : ℝ} (hf : Measurable f)
    (hM : ∀ x, |f x| ≤ M) : Continuous (∇ (conv r f)) ∧
      (∀ y, ‖∇ (conv r f) y‖ ≤ (r ^ 2)⁻¹ * M * (Real.pi / 2 / √(r ^ 2)⁻¹)) ∧
      ∀ y, ∇ (conv r f) y = ∫ z, ((r ^ 2)⁻¹ * f (y - z)) • ∇ (yukawa (r ^ 2)⁻¹) z := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  obtain ⟨h1, -, h2, h3, -⟩ := (Bg.YukawaConv.proof _ hθ).1 (fun y => (r ^ 2)⁻¹ * f y)
    (conv r f) ((r ^ 2)⁻¹ * M) (hf.const_mul _).aestronglyMeasurable (.of_forall fun y => by
      rw [abs_mul, abs_of_pos hθ]; exact mul_le_mul_of_nonneg_left (hM y) hθ.le) fun _ => rfl
  refine ⟨(InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (h1.continuous_fderiv one_ne_zero), h3, fun y => ?_⟩
  rw [h2 y, ← integral_sub_left_eq_self _ volume y]
  simp only [sub_sub_cancel]

/-- The gradient of `G_r * f` for a function of linear growth. -/
theorem exists_gradient_conv_le : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
    ∀ (f : Plane → ℝ) (x : Plane) (M a d : ℝ), Measurable f → (∀ y, |f y| ≤ M) → 0 ≤ a → 0 ≤ d →
    (∀ y, |f y| ≤ a + d * ‖y - x‖) →
      ∀ y, ‖∇ (conv r f) y‖ ≤ 2 * a / r + d * C + 2 * d / r * ‖y - x‖ := by
  obtain ⟨C, hC, h2⟩ := exists_moments
  refine ⟨C, hC, fun r hr f x M a d hf hM ha hd hfx y => ?_⟩
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  obtain ⟨-, hi2, hm2⟩ := h2 r hr
  have hK := (Kernels.integrable_gradient_yukawa hθ).norm
  have hK1 := Kernels.integral_norm_gradient_yukawa_le hθ
  rw [sqrt_inv_sq hr, div_inv_eq_mul] at hK1
  have hK2 : ∫ z : Plane, ‖∇ (yukawa (r ^ 2)⁻¹) z‖ ≤ 2 * r :=
    hK1.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) hr.le)
  rw [(conv_facts hr hf hM).2.2 y]
  calc _ ≤ ∫ z, (r ^ 2)⁻¹ * (d * (‖z‖ * ‖∇ (yukawa (r ^ 2)⁻¹) z‖) +
        (a + d * ‖y - x‖) * ‖∇ (yukawa (r ^ 2)⁻¹) z‖) := by
        refine norm_integral_le_of_norm_le (((hi2.const_mul _).add (hK.const_mul _)).const_mul _)
          (.of_forall fun z => ?_)
        have h3 : |f (y - z)| ≤ d * ‖z‖ + (a + d * ‖y - x‖) := by
          have h4 : ‖y - z - x‖ ≤ ‖z‖ + ‖y - x‖ := by
            rw [show y - z - x = -z + (y - x) by abel]
            exact (norm_add_le _ _).trans (by rw [norm_neg])
          have h5 := mul_le_mul_of_nonneg_left h4 hd
          linarith [hfx (y - z)]
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hθ, ← mul_assoc d, ← add_mul,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) hθ.le
    _ ≤ (r ^ 2)⁻¹ * (d * (C * r ^ 2) + (a + d * ‖y - x‖) * (2 * r)) := by
        rw [integral_const_mul, integral_add (hi2.const_mul _) (hK.const_mul _),
          integral_const_mul, integral_const_mul]
        gcongr
    _ = _ := by field_simp; ring

theorem conv_def (r : ℝ) (f : Plane → ℝ) (x : Plane) :
    conv r f x = ∫ y, yukawa (r ^ 2)⁻¹ (x - y) * ((r ^ 2)⁻¹ * f y) := by rw [conv]

/-- The identity `P_r f = G_r * f - r²η P_r (b·∇(G_r * f))`. -/
theorem mean_eq (hS : Resolvent.Solves.Stmt) (hU : Resolvent.Unique.Stmt) (hη : 0 ≤ η)
    (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {f : Plane → ℝ} {M : ℝ}
    (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) (x : Plane) : resolventMean η b r f x =
      conv r f x - r ^ 2 * η * resolventMean η b r (fun y => ⟪b y, ∇ (conv r f) y⟫) x :=
  resolventMean_eq hS hU hη hr hb hb1 (v := conv r f) hf hM (conv_def r f) x

private theorem second_step {r η P v p u w C : ℝ} (hr : 0 < r) (h1 : P = v - r ^ 2 * η * p)
    (h2 : p = u - r ^ 2 * η * w) (h3 : |w| ≤ C / r) :
    |P - v + r ^ 2 * η * u| ≤ C * (η ^ 2 * r ^ 3) := by
  have h4 : P - v + r ^ 2 * η * u = (r ^ 2 * η) ^ 2 * w := by rw [h1, h2]; ring
  rw [h4, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans (le_of_eq ?_)
  field_simp

/-- The resolvent of a function of linear growth. -/
theorem exists_mean_linear_le (hL : Resolvent.Law.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ 1 → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → ∀ (g : Plane → ℝ) (x : Plane) (a d : ℝ), 0 ≤ d →
    (∀ y, |g y| ≤ a + d * ‖y - x‖) → |resolventMean η b r g x| ≤ a + d * (C * r) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_law_moments hL
  refine ⟨C₁, hC₁, fun η r b hη hr hA hb hb1 g x a d hd hg => ?_⟩
  obtain ⟨hP, hi1, -, hm1⟩ := h1 η r b hη hr hA hb hb1 x
  rw [resolventMean, ← Real.norm_eq_abs]
  calc _ ≤ ∫ y, (a + d * ‖y - x‖) ∂(resolventLaw η b r x) :=
        norm_integral_le_of_norm_le ((integrable_const _).add (hi1.const_mul _)) (.of_forall hg)
    _ = a + d * ∫ y, ‖y - x‖ ∂(resolventLaw η b r x) := by
        rw [integral_add (integrable_const _) (hi1.const_mul _), integral_const_mul]
        simp
    _ ≤ _ := by gcongr

/-- The function `b·∇(G_r * f)`. -/
noncomputable def step (b : Plane → Plane) (r : ℝ) (f : Plane → ℝ) (y : Plane) : ℝ :=
  ⟪b y, ∇ (conv r f) y⟫

theorem step_def (b : Plane → Plane) (r : ℝ) (f : Plane → ℝ) (y : Plane) :
    step b r f y = ⟪b y, ∇ (conv r f) y⟫ := by rw [step]

theorem abs_step_le (hb1 : ∀ x, ‖b x‖ ≤ 1) (r : ℝ) (f : Plane → ℝ) (y : Plane) :
    |step b r f y| ≤ ‖∇ (conv r f) y‖ := by
  rw [step_def]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb1 y))

theorem step_facts (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {f : Plane → ℝ}
    {M : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) :
    Measurable (step b r f) ∧ ∃ M', ∀ y, |step b r f y| ≤ M' := by
  obtain ⟨g1, g2, -⟩ := conv_facts hr hf hM
  refine ⟨?_, _, fun y => (abs_step_le hb1 r f y).trans (g2 y)⟩
  have h : step b r f = fun y => ⟪b y, ∇ (conv r f) y⟫ := funext (step_def b r f)
  rw [h]
  exact (continuous_inner (𝕜 := ℝ)).measurable.comp (hb.prodMk g1.measurable)

theorem mean_step (hS : Resolvent.Solves.Stmt) (hU : Resolvent.Unique.Stmt) (hη : 0 ≤ η)
    (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {f : Plane → ℝ} {M : ℝ}
    (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) (x : Plane) : resolventMean η b r f x =
      conv r f x - r ^ 2 * η * resolventMean η b r (step b r f) x := by
  rw [mean_eq hS hU hη hr hb hb1 hf hM x, funext (step_def b r f)]

/-- The part of second order for a bounded function `f`. -/
theorem exists_bounded_second (hL : Resolvent.Law.Stmt) (hS : Resolvent.Solves.Stmt)
    (hU : Resolvent.Unique.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ 1 → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → ∀ (f : Plane → ℝ) (x : Plane) (M : ℝ), Measurable f → (∀ y, |f y| ≤ M) →
    (∀ y, |f y| ≤ ‖y - x‖) →
      |resolventMean η b r f x - conv r f x + r ^ 2 * η * conv r (step b r f) x| ≤
        C * (η ^ 2 * r ^ 3) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_mean_linear_le hL
  obtain ⟨C₂, hC₂, h2⟩ := exists_gradient_conv_le
  refine ⟨4 * C₂ + 4 * C₁, by positivity, fun η r b hη hr hA hb hb1 f x M hf hM hfx => ?_⟩
  obtain ⟨hhm, M', hhM⟩ := step_facts hr hb hb1 hf hM
  have hhx (y : Plane) : |step b r f y| ≤ C₂ + 2 / r * ‖y - x‖ := by
    have h3 := (abs_step_le hb1 r f y).trans (h2 r hr f x M 0 1 hf hM le_rfl zero_le_one
      (fun y => by rw [zero_add, one_mul]; exact hfx y) y)
    refine h3.trans (le_of_eq ?_)
    ring
  have hkx (y : Plane) : |step b r (step b r f) y| ≤
      2 * C₂ / r + 2 / r * C₂ + 2 * (2 / r) / r * ‖y - x‖ :=
    (abs_step_le hb1 r _ y).trans
      (h2 r hr (step b r f) x M' C₂ (2 / r) hhm hhM hC₂.le (by positivity) hhx y)
  refine second_step hr (mean_step hS hU hη hr hb hb1 hf hM x)
    (mean_step hS hU hη hr hb hb1 hhm hhM x) ?_
  refine (h1 η r b hη hr hA hb hb1 _ x _ _ (by positivity) hkx).trans (le_of_eq ?_)
  field_simp
  ring

end PlanarDrift.SecondOrder
