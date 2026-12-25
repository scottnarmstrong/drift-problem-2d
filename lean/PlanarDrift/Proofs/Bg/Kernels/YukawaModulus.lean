module

public import PlanarDrift.Proofs.Bg.Kernels.YukawaBasic
public import Mathlib.MeasureTheory.Function.L2Space
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! `Bg.YukawaModulus` (§5.1). A function with a singularity of order `p` at the origin
and a derivative of order `p + 1` satisfies `|F x - F y| ≤ C |x-y|^a (|x|^{-(a+p)} + |y|^{-(a+p)})`
with exponential weights; the squares of the right side are integrated. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.Kernels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial weight of the modulus of continuity. -/
noncomputable def modWeight (q : ℝ) (x : Plane) : ℝ := ‖x‖ ^ (-q) * Real.exp (-(‖x‖ / 8))

theorem modWeight_nonneg (q : ℝ) (x : Plane) : 0 ≤ modWeight q x := by
  unfold modWeight; positivity

private theorem holder_aux {F : Plane → E} {C p a : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (ha : 0 < a)
    (ha1 : a ≤ 1) (hd : ∀ x ≠ 0, DifferentiableAt ℝ F x)
    (h0 : ∀ x ≠ 0, ‖F x‖ ≤ C * (‖x‖ ^ (-p) * Real.exp (-(‖x‖ / 4))))
    (h1 : ∀ x ≠ 0, ‖fderiv ℝ F x‖ ≤ C * (‖x‖ ^ (-(p + 1)) * Real.exp (-(‖x‖ / 4))))
    {x y : Plane} (hx : x ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) :
    ‖F x - F y‖ ≤ (4 * C + C * 2 ^ (p + 1)) * (‖x - y‖ ^ a * modWeight (a + p) x) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy : y ≠ 0 := norm_pos_iff.1 (hr.trans_le hxy)
  set r := ‖x‖ with hrdef
  set d := ‖x - y‖ with hddef
  have hd0 : 0 ≤ d := norm_nonneg _
  have hW : modWeight (a + p) x = r ^ (-p) * r ^ (-a) * Real.exp (-(r / 8)) := by
    unfold modWeight
    rw [neg_add, Real.rpow_add hr, mul_comm (‖x‖ ^ (-a))]
  have hpos : 0 ≤ d ^ a * modWeight (a + p) x := mul_nonneg (by positivity) (modWeight_nonneg _ _)
  have hmono : ∀ {s : ℝ}, 0 < s → ∀ {q z : ℝ}, 0 ≤ q → s ≤ z →
      z ^ (-q) * Real.exp (-(z / 4)) ≤ s ^ (-q) * Real.exp (-(s / 4)) := by
    intro s hs q z hq hz
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hs hz (by linarith))
      (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
  rcases le_or_gt (r / 2) d with h | h
  · have e1 : ‖F x - F y‖ ≤ 2 * C * (r ^ (-p) * Real.exp (-(r / 4))) := by
      have := norm_sub_le (F x) (F y)
      have h3 := (h0 y hy).trans (mul_le_mul_of_nonneg_left (hmono hr hp hxy) hC)
      linarith [h0 x hx]
    have e2 : 1 ≤ 2 * (d ^ a * r ^ (-a)) := by
      have h2 : 1 ≤ (2 * d / r) ^ a :=
        Real.one_le_rpow ((one_le_div hr).2 (by linarith)) ha.le
      rw [Real.div_rpow (by positivity) hr.le, Real.mul_rpow zero_le_two hd0, div_eq_mul_inv,
        ← Real.rpow_neg hr.le] at h2
      have h4 : (2 : ℝ) ^ a ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two ha1
      calc (1 : ℝ) ≤ 2 ^ a * (d ^ a * r ^ (-a)) := by rw [← mul_assoc]; exact h2
        _ ≤ _ := by gcongr
    have e3 : Real.exp (-(r / 4)) ≤ Real.exp (-(r / 8)) := Real.exp_le_exp.2 (by linarith)
    have e4 : 0 ≤ C * 2 ^ (p + 1) * (d ^ a * modWeight (a + p) x) := by positivity
    calc _ ≤ 2 * C * (r ^ (-p) * Real.exp (-(r / 4))) := e1
      _ ≤ 2 * C * (r ^ (-p) * Real.exp (-(r / 8))) * 1 := by rw [mul_one]; gcongr
      _ ≤ 2 * C * (r ^ (-p) * Real.exp (-(r / 8))) * (2 * (d ^ a * r ^ (-a))) := by gcongr
      _ = 4 * C * (d ^ a * modWeight (a + p) x) := by rw [hW]; ring
      _ ≤ _ := by linarith
  · have hz : ∀ z ∈ ball x (r / 2), r / 2 ≤ ‖z‖ := by
      intro z hz
      rw [mem_ball, dist_comm, dist_eq_norm] at hz
      have := norm_sub_norm_le x z
      linarith
    have hz0 : ∀ z ∈ ball x (r / 2), z ≠ 0 := fun z h =>
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hz z h))
    have e1 := (convex_ball x (r / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
      (C := C * ((r / 2) ^ (-(p + 1)) * Real.exp (-(r / 2 / 4)))) (fun z h => hd z (hz0 z h))
      (fun z h => (h1 z (hz0 z h)).trans (mul_le_mul_of_nonneg_left
        (hmono (by positivity) (by linarith) (hz z h)) hC))
      (show y ∈ ball x (r / 2) by rwa [mem_ball, dist_comm, dist_eq_norm])
      (mem_ball_self (by positivity))
    have e2 : d ≤ d ^ a * r ^ (1 - a) := by
      rcases hd0.eq_or_lt with h2 | h2
      · rw [← h2]; positivity
      · calc d = d ^ a * d ^ (1 - a) := by rw [← Real.rpow_add h2]; simp
          _ ≤ _ := by
            gcongr
            linarith
    have e3 : (r / 2) ^ (-(p + 1)) = 2 ^ (p + 1) * (r ^ (-p) * r⁻¹) := by
      rw [Real.div_rpow hr.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, neg_add,
        Real.rpow_add hr, Real.rpow_neg_one, mul_comm]
    have e4 : r⁻¹ * r ^ (1 - a) = r ^ (-a) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]; congr 1; ring
    have e5 : 0 ≤ 4 * C * (d ^ a * modWeight (a + p) x) := by positivity
    calc _ ≤ C * ((r / 2) ^ (-(p + 1)) * Real.exp (-(r / 2 / 4))) * d := e1
      _ ≤ C * ((r / 2) ^ (-(p + 1)) * Real.exp (-(r / 2 / 4))) * (d ^ a * r ^ (1 - a)) := by gcongr
      _ = C * 2 ^ (p + 1) * (d ^ a * modWeight (a + p) x) := by
        rw [hW, e3, ← e4, show r / 2 / 4 = r / 8 by ring]; ring
      _ ≤ _ := by linarith

theorem norm_sub_le_modWeight {F : Plane → E} {C p a : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (ha : 0 < a)
    (ha1 : a ≤ 1) (hd : ∀ x ≠ 0, DifferentiableAt ℝ F x)
    (h0 : ∀ x ≠ 0, ‖F x‖ ≤ C * (‖x‖ ^ (-p) * Real.exp (-(‖x‖ / 4))))
    (h1 : ∀ x ≠ 0, ‖fderiv ℝ F x‖ ≤ C * (‖x‖ ^ (-(p + 1)) * Real.exp (-(‖x‖ / 4))))
    {x y : Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖F x - F y‖ ≤ (4 * C + C * 2 ^ (p + 1)) *
      (‖x - y‖ ^ a * (modWeight (a + p) x + modWeight (a + p) y)) := by
  have w1 := modWeight_nonneg (a + p) x
  have w2 := modWeight_nonneg (a + p) y
  rcases le_total ‖x‖ ‖y‖ with h | h
  · refine (holder_aux hC hp ha ha1 hd h0 h1 hx h).trans ?_
    gcongr; linarith
  · rw [norm_sub_rev, norm_sub_rev x]
    refine (holder_aux hC hp ha ha1 hd h0 h1 hy h).trans ?_
    gcongr; linarith

theorem integrable_modWeight {q : ℝ} (hq : q < 2) : Integrable (modWeight q) := by
  refine (integrable_norm_rpow_mul_exp hq (c := 1 / 8) (by norm_num)).congr (.of_forall fun x => ?_)
  simp only [modWeight]; congr 2; ring

theorem integrable_modWeight_sq {q : ℝ} (hq : q < 1) :
    Integrable fun x => modWeight q x ^ 2 := by
  refine (integrable_norm_rpow_mul_exp (a := 2 * q) (by linarith) (c := 1 / 4)
    (by norm_num)).congr (.of_forall fun x => ?_)
  simp only [modWeight]
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x), ← Real.exp_nat_mul]
  congr 2 <;> push_cast <;> ring

/-! ### The kernel and its gradient -/

theorem differentiableAt_yukawa {θ : ℝ} (hθ : 0 < θ) {x : Plane} (hx : x ≠ 0) :
    DifferentiableAt ℝ (yukawa θ) x :=
  ((contDiffOn_yukawa hθ).contDiffAt (isOpen_compl_zero.mem_nhds hx)).differentiableAt (by simp)

theorem differentiableAt_gradient_yukawa {θ : ℝ} (hθ : 0 < θ) {x : Plane} (hx : x ≠ 0) :
    DifferentiableAt ℝ (∇ (yukawa θ)) x := by
  have h := ((contDiffOn_yukawa hθ).contDiffAt (isOpen_compl_zero.mem_nhds hx)).fderiv_right
    (m := 1) (by norm_cast)
  exact (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.differentiableAt.comp x
    (h.differentiableAt one_ne_zero)

theorem norm_fderiv_gradient (f : Plane → ℝ) (x : Plane) :
    ‖fderiv ℝ (∇ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  have h : ‖iteratedFDeriv ℝ 1 (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ :=
    norm_iteratedFDeriv_fderiv
  rw [← norm_iteratedFDeriv_one, ← h]
  exact (InnerProductSpace.toDual ℝ Plane).symm.norm_iteratedFDeriv_comp_left (fderiv ℝ f) x 1

theorem exists_yukawa_modulus : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Plane,
    Integrable (fun x => (yukawa 1 (x + h) - yukawa 1 x) ^ 2) ∧
      ∫ x, (yukawa 1 (x + h) - yukawa 1 x) ^ 2 ≤ (C * ‖h‖ ^ (0.995 : ℝ)) ^ 2 := by
  obtain ⟨C1, hC1, h1⟩ := exists_iteratedFDeriv_yukawa_le le_rfl
  have hp := Real.pi_pos
  set C0 := (4 * Real.pi)⁻¹ * 28 * (1 + 1 / (0.001 : ℝ)) with hC0
  have hC0' : 0 < C0 := by positivity
  have key : ∀ x y : Plane, x ≠ 0 → y ≠ 0 → ‖yukawa 1 x - yukawa 1 y‖ ≤ _ := fun x y hx hy =>
    norm_sub_le_modWeight (F := yukawa 1) (C := C0 + C1) (p := 0.001) (a := 0.995) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (fun x hx => differentiableAt_yukawa one_pos hx)
      (fun x hx => by
        have := yukawa_le_rpow (a := 0.001) (by norm_num) (by norm_num) one_pos hx
        rw [Real.sqrt_one, one_mul] at this
        rw [Real.norm_of_nonneg (yukawa_nonneg _ _)]
        refine this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
      (fun x hx => by
        have h2 := h1 1 x one_pos hx
        have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
        rw [Real.sqrt_one, one_mul, pow_one, norm_iteratedFDeriv_one] at h2
        have h3 : ‖x‖ ^ (0.001 : ℝ) ≤ Real.exp (‖x‖ / 4) := by
          calc _ ≤ Real.exp ‖x‖ ^ (0.001 : ℝ) := by
                gcongr; linarith [Real.add_one_le_exp ‖x‖]
            _ ≤ _ := by rw [← Real.exp_mul]; exact Real.exp_le_exp.2 (by linarith)
        have h4 : ‖x‖⁻¹ = ‖x‖ ^ (-(0.001 + 1) : ℝ) * ‖x‖ ^ (0.001 : ℝ) := by
          rw [← Real.rpow_add hr, ← Real.rpow_neg_one]; norm_num
        calc _ ≤ C1 * (‖x‖⁻¹ * Real.exp (-(‖x‖ / 2))) := h2.trans_eq (by ring)
          _ ≤ C1 * (‖x‖ ^ (-(0.001 + 1) : ℝ) * Real.exp (‖x‖ / 4) * Real.exp (-(‖x‖ / 2))) := by
            rw [h4]; gcongr
          _ = C1 * (‖x‖ ^ (-(0.001 + 1) : ℝ) * Real.exp (-(‖x‖ / 4))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 3; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hx hy
  set D := 4 * (C0 + C1) + (C0 + C1) * 2 ^ ((0.001 : ℝ) + 1)
  have hD : 0 ≤ D := by positivity
  set W := modWeight (0.995 + 0.001)
  have iW : Integrable fun x => W x ^ 2 := integrable_modWeight_sq (by norm_num)
  have pW : 0 ≤ ∫ x, W x ^ 2 := integral_nonneg fun x => sq_nonneg _
  refine ⟨D * √(4 * ∫ x, W x ^ 2), by positivity, fun h => ?_⟩
  have m := memLp_yukawa one_pos (p := 2) (by norm_num) (by norm_num)
  have iG : Integrable (fun x => (yukawa 1 (x + h) - yukawa 1 x) ^ 2) :=
    ((m.comp_measurePreserving (measurePreserving_add_right volume h)).sub m).integrable_sq
  refine ⟨iG, ?_⟩
  have i2 := ((iW.comp_add_right h).add iW).const_mul (D ^ 2 * (‖h‖ ^ (0.995 : ℝ)) ^ 2 * 2)
  have hle : ∫ x, (yukawa 1 (x + h) - yukawa 1 x) ^ 2 ≤
      ∫ x, D ^ 2 * (‖h‖ ^ (0.995 : ℝ)) ^ 2 * 2 * (W (x + h) ^ 2 + W x ^ 2) := by
    refine integral_mono_ae iG i2 ?_
    have hq := (measurePreserving_add_right (volume : Measure Plane) h).quasiMeasurePreserving
    filter_upwards [ae_ne_zero, hq.ae ae_ne_zero] with x hx hxh
    have h3 := key (x + h) x hxh hx
    rw [add_sub_cancel_left, Real.norm_eq_abs] at h3
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    refine h4.trans ?_
    have h5 : (W (x + h) + W x) ^ 2 ≤ 2 * (W (x + h) ^ 2 + W x ^ 2) := add_sq_le
    calc (D * (‖h‖ ^ (0.995 : ℝ) * (W (x + h) + W x))) ^ 2 =
          D ^ 2 * (‖h‖ ^ (0.995 : ℝ)) ^ 2 * (W (x + h) + W x) ^ 2 := by ring
      _ ≤ D ^ 2 * (‖h‖ ^ (0.995 : ℝ)) ^ 2 * (2 * (W (x + h) ^ 2 + W x ^ 2)) := by gcongr
      _ = _ := by ring
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_add (iW.comp_add_right h) iW,
    integral_add_right_eq_self (fun x => W x ^ 2) h, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem exists_gradient_yukawa_modulus : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Plane,
    Integrable (fun x => ∇ (yukawa 1) (x + h) - ∇ (yukawa 1) x) ∧
      ∫ x, ‖∇ (yukawa 1) (x + h) - ∇ (yukawa 1) x‖ ≤ C * ‖h‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C1, hC1, h1⟩ := exists_iteratedFDeriv_yukawa_le le_rfl
  obtain ⟨C2, hC2, h2⟩ := exists_iteratedFDeriv_yukawa_le one_le_two
  have key : ∀ x y : Plane, x ≠ 0 → y ≠ 0 → ‖∇ (yukawa 1) x - ∇ (yukawa 1) y‖ ≤ _ :=
    fun x y hx hy =>
    norm_sub_le_modWeight (F := ∇ (yukawa 1)) (C := C1 + C2) (p := 1) (a := 1 / 2) (by positivity)
      (by norm_num) (by norm_num) (by norm_num)
      (fun x hx => differentiableAt_gradient_yukawa one_pos hx)
      (fun x hx => by
        have h3 := h1 1 x one_pos hx
        rw [Real.sqrt_one, one_mul, pow_one, ← Basic.norm_gradient_eq_iteratedFDeriv] at h3
        have h4 : Real.exp (-(‖x‖ / 2)) ≤ Real.exp (-(‖x‖ / 4)) :=
          Real.exp_le_exp.2 (by linarith [norm_nonneg x])
        rw [Real.rpow_neg_one]
        calc _ ≤ C1 * (‖x‖⁻¹ * Real.exp (-(‖x‖ / 2))) := h3.trans_eq (by ring)
          _ ≤ (C1 + C2) * (‖x‖⁻¹ * Real.exp (-(‖x‖ / 4))) := by gcongr; linarith)
      (fun x hx => by
        have h3 := h2 1 x one_pos hx
        rw [Real.sqrt_one, one_mul, ← norm_fderiv_gradient] at h3
        have h4 : Real.exp (-(‖x‖ / 2)) ≤ Real.exp (-(‖x‖ / 4)) :=
          Real.exp_le_exp.2 (by linarith [norm_nonneg x])
        rw [show (-(1 + 1) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
          Real.rpow_natCast]
        calc _ ≤ C2 * ((‖x‖ ^ 2)⁻¹ * Real.exp (-(‖x‖ / 2))) := h3.trans_eq (by ring)
          _ ≤ (C1 + C2) * ((‖x‖ ^ 2)⁻¹ * Real.exp (-(‖x‖ / 4))) := by gcongr; linarith) hx hy
  set D := 4 * (C1 + C2) + (C1 + C2) * 2 ^ ((1 : ℝ) + 1)
  have hD : 0 ≤ D := by positivity
  set W := modWeight (1 / 2 + 1)
  have iW : Integrable W := integrable_modWeight (by norm_num)
  have pW : 0 ≤ ∫ x, W x := integral_nonneg fun x => modWeight_nonneg _ x
  refine ⟨D * (2 * ∫ x, W x), by positivity, fun h => ?_⟩
  have m := integrable_gradient_yukawa one_pos
  have iG : Integrable (fun x => ∇ (yukawa 1) (x + h) - ∇ (yukawa 1) x) :=
    (m.comp_add_right h).sub m
  refine ⟨iG, ?_⟩
  have i2 := ((iW.comp_add_right h).add iW).const_mul (D * ‖h‖ ^ (1 / 2 : ℝ))
  have hle : ∫ x, ‖∇ (yukawa 1) (x + h) - ∇ (yukawa 1) x‖ ≤
      ∫ x, D * ‖h‖ ^ (1 / 2 : ℝ) * (W (x + h) + W x) := by
    refine integral_mono_ae iG.norm i2 ?_
    have hq := (measurePreserving_add_right (volume : Measure Plane) h).quasiMeasurePreserving
    filter_upwards [ae_ne_zero, hq.ae ae_ne_zero] with x hx hxh
    have h3 := key (x + h) x hxh hx
    rw [add_sub_cancel_left] at h3
    exact h3.trans_eq (by ring)
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_add (iW.comp_add_right h) iW,
    integral_add_right_eq_self W h]
  ring

end Kernels

theorem Bg.YukawaModulus.proof : Bg.YukawaModulus.Stmt := by
  obtain ⟨C, hC, h1⟩ := Kernels.exists_yukawa_modulus
  obtain ⟨D, hD, h2⟩ := Kernels.exists_gradient_yukawa_modulus
  refine ⟨C + D, fun h => ⟨(h1 h).1, (h1 h).2.trans ?_, (h2 h).1, (h2 h).2.trans ?_⟩⟩
  · gcongr; linarith
  · gcongr; linarith

end PlanarDrift
