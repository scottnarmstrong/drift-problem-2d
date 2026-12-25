module

public import PlanarDrift.Proofs.Flow.LatticeCube.Compare
public import PlanarDrift.Proofs.Flow.LatticeCube.Profile

/-! Pointwise bounds for the difference of `|∇G|² x·∇G / 2` at two values of `θ` and for its
gradient (§7.6), from the bounds for `∇G` in `CouplingB.slope_facts`. For
`Flow.LatticeCube.Stmt`. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.LatticeCube

open Kernels CouplingB

private theorem inner_id_bound {G : Plane → Plane} {x : Plane} {p q : ℝ}
    (hG : DifferentiableAt ℝ G x) (hp : ‖G x‖ ≤ p) (hq : ‖fderiv ℝ G x‖ ≤ q) :
    DifferentiableAt ℝ (fun y => ⟪y, G y⟫) x ∧ |⟪x, G x⟫| ≤ ‖x‖ * p ∧
      ‖fderiv ℝ (fun y => ⟪y, G y⟫) x‖ ≤ p + ‖x‖ * q := by
  have h := (hasFDerivAt_id x).inner ℝ hG.hasFDerivAt
  have hp0 := (norm_nonneg _).trans hp
  have hq0 := (norm_nonneg _).trans hq
  refine ⟨h.differentiableAt, (abs_real_inner_le_norm _ _).trans (by gcongr), ?_⟩
  have h' : HasFDerivAt (fun y => ⟪y, G y⟫) _ x := h
  rw [h'.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change |⟪x, fderiv ℝ G x v⟫ + ⟪v, G x⟫| ≤ _
  have h1 : |⟪x, fderiv ℝ G x v⟫| ≤ ‖x‖ * (q * ‖v‖) :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact (fderiv ℝ G x).le_of_opNorm_le hq v)
  have h2 : |⟪v, G x⟫| ≤ ‖v‖ * p := (abs_real_inner_le_norm _ _).trans (by gcongr)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ‖x‖ * (q * ‖v‖) + ‖v‖ * p := add_le_add h1 h2
    _ = _ := by ring

private theorem norm_sq_bound {G : Plane → Plane} {x : Plane} {p q : ℝ}
    (hG : DifferentiableAt ℝ G x) (hp : ‖G x‖ ≤ p) (hq : ‖fderiv ℝ G x‖ ≤ q) :
    DifferentiableAt ℝ (fun y => ‖G y‖ ^ 2) x ∧ |‖G x‖ ^ 2| ≤ p ^ 2 ∧
      ‖fderiv ℝ (fun y => ‖G y‖ ^ 2) x‖ ≤ 2 * p * q := by
  have h := hG.hasFDerivAt.norm_sq
  have hp0 := (norm_nonneg _).trans hp
  have hq0 := (norm_nonneg _).trans hq
  refine ⟨h.differentiableAt, by rw [abs_of_nonneg (by positivity)]; gcongr, ?_⟩
  rw [h.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : (2 • (innerSL ℝ (G x)).comp (fderiv ℝ G x)) v = 2 * ⟪G x, fderiv ℝ G x v⟫ := by
    simp [two_mul]
  rw [e, norm_mul, Real.norm_two, Real.norm_eq_abs]
  calc _ ≤ 2 * (p * (q * ‖v‖)) := by
        gcongr
        exact (abs_real_inner_le_norm _ _).trans
          (by gcongr; exact (fderiv ℝ G x).le_of_opNorm_le hq v)
    _ = _ := by ring

private theorem mul_bound {u v : Plane → ℝ} {x : Plane} {p q p' q' : ℝ}
    (hu : DifferentiableAt ℝ u x ∧ |u x| ≤ p ∧ ‖fderiv ℝ u x‖ ≤ q)
    (hv : DifferentiableAt ℝ v x ∧ |v x| ≤ p' ∧ ‖fderiv ℝ v x‖ ≤ q') :
    DifferentiableAt ℝ (fun y => u y * v y) x ∧ |u x * v x| ≤ p * p' ∧
      ‖fderiv ℝ (fun y => u y * v y) x‖ ≤ p * q' + p' * q := by
  have hp0 := (abs_nonneg _).trans hu.2.1
  have hp0' := (abs_nonneg _).trans hv.2.1
  refine ⟨hu.1.mul hv.1, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul hu.2.1 hv.2.1 (abs_nonneg _) hp0
  · rw [fderiv_fun_mul hu.1 hv.1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hu.2.1 hv.2.2 (norm_nonneg _) hp0)
      (mul_le_mul hv.2.1 hu.2.2 (norm_nonneg _) hp0')

private theorem add_bound {u v : Plane → ℝ} {x : Plane} {p q p' q' : ℝ}
    (hu : DifferentiableAt ℝ u x ∧ |u x| ≤ p ∧ ‖fderiv ℝ u x‖ ≤ q)
    (hv : DifferentiableAt ℝ v x ∧ |v x| ≤ p' ∧ ‖fderiv ℝ v x‖ ≤ q') :
    DifferentiableAt ℝ (fun y => u y + v y) x ∧ |u x + v x| ≤ p + p' ∧
      ‖fderiv ℝ (fun y => u y + v y) x‖ ≤ q + q' := by
  refine ⟨hu.1.add hv.1, (abs_add_le _ _).trans (add_le_add hu.2.1 hv.2.1), ?_⟩
  rw [fderiv_fun_add hu.1 hv.1]
  exact (norm_add_le _ _).trans (add_le_add hu.2.2 hv.2.2)

theorem cubic_eq_inner (θ : ℝ) (x : Plane) :
    cubic θ x = 1 / 2 * ‖∇ (yukawa θ) x‖ ^ 2 * ⟪x, ∇ (yukawa θ) x⟫ := by
  rw [cubic, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
  simp [mul_comm]

/-- The difference of `|∇G|² x·∇G / 2` at `a` and at `b` has the bounds of §7.6. -/
theorem exists_cubic_sub_bound : ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 < a → a ≤ b →
    IsSlopeLike (C * (b - a)) (√a) fun x => cubic a x - cubic b x := by
  obtain ⟨C, hC, h⟩ := slope_facts
  obtain ⟨C', hC', h'⟩ := exists_slopeDiff_le
  refine ⟨C * C' * 4 + 4 * C ^ 3, by positivity, fun a b ha hab x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h a b x ha hab hx
  have hb := ha.trans_le hab
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hsub : 0 ≤ b - a := sub_nonneg.2 hab
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have d0 := h' 0 a b x ha hab hx
  have d1 := h' 1 a b x ha hab hx
  rw [mul_assoc ‖x‖⁻¹] at d0 d1
  rw [mul_assoc ‖x‖⁻¹]
  set w := (1 + 2 / √(√a * ‖x‖)) * Real.exp (-(√a * ‖x‖ / 2)) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : (1 + Real.posLog (√a * ‖x‖)⁻¹) * Real.exp (-(√a * ‖x‖ / 2)) ≤ w :=
    mul_le_mul_of_nonneg_right (one_add_posLog_inv_le (by positivity)) (Real.exp_pos _).le
  have hexp : Real.exp (-(√a * ‖x‖ / 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  replace h1 := h1.trans (mul_le_of_le_one_right (by positivity) hexp)
  replace h2 := h2.trans (mul_le_of_le_one_right (by positivity) hexp)
  replace h3 := h3.trans (mul_le_of_le_one_right (by positivity) hexp)
  replace h4 := h4.trans (mul_le_of_le_one_right (by positivity) hexp)
  replace h5 := h5.trans (mul_le_mul_of_nonneg_left hw1 (by positivity))
  replace h6 := h6.trans (mul_le_mul_of_nonneg_left hw1 (by positivity))
  have gA := differentiableAt_gradient_yukawa ha hx
  have gB := differentiableAt_gradient_yukawa hb hx
  have k1 := inner_id_bound gA h1 h3
  have k2 := inner_id_bound (q := C * (b - a) * w)
    (G := fun y => ∇ (yukawa a) y - ∇ (yukawa b) y) (gA.sub gB) h5
    (by rw [fderiv_fun_sub gA gB]; exact h6)
  have k3 := norm_sq_bound gB h2 h4
  have hh : DifferentiableAt ℝ (fun _ : Plane => (1 / 2 : ℝ)) x ∧ |(1 / 2 : ℝ)| ≤ 1 / 2 ∧
      ‖fderiv ℝ (fun _ : Plane => (1 / 2 : ℝ)) x‖ ≤ 0 :=
    ⟨differentiableAt_const _, by norm_num, by simp⟩
  have k := mul_bound hh (add_bound (mul_bound (add_bound d0 d1) k1) (mul_bound k3 k2))
  have e : (fun x => cubic a x - cubic b x) = fun y => 1 / 2 *
      ((slopeDiff 0 a b y + slopeDiff 1 a b y) * ⟪y, ∇ (yukawa a) y⟫ +
        ‖∇ (yukawa b) y‖ ^ 2 * ⟪y, ∇ (yukawa a) y - ∇ (yukawa b) y⟫) := by
    funext y
    have e1 : slopeDiff 0 a b y + slopeDiff 1 a b y =
        ‖∇ (yukawa a) y‖ ^ 2 - ‖∇ (yukawa b) y‖ ^ 2 := by
      simp only [slopeDiff, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      ring
    rw [e1, cubic_eq_inner, cubic_eq_inner, inner_sub_right]
    ring
  rw [e]
  refine ⟨k.1, k.2.1.trans ?_, k.2.2.trans ?_⟩
  · have : 0 ≤ (b - a) * w := by positivity
    calc _ = (C * C' + C ^ 3 / 2) * ((b - a) * w) := by field_simp; ring
      _ ≤ (C * C' * 4 + 4 * C ^ 3) * ((b - a) * w) := mul_le_mul_of_nonneg_right
          (by linarith [mul_pos hC hC', pow_pos hC 3]) this
      _ = _ := by ring
  · have : 0 ≤ (b - a) * (‖x‖⁻¹ * w) := by positivity
    calc _ = (C * C' * 3 + 2 * C ^ 3) * ((b - a) * (‖x‖⁻¹ * w)) := by field_simp; ring
      _ ≤ (C * C' * 4 + 4 * C ^ 3) * ((b - a) * (‖x‖⁻¹ * w)) := mul_le_mul_of_nonneg_right
          (by linarith [mul_pos hC hC', pow_pos hC 3]) this
      _ = _ := by ring

end PlanarDrift.LatticeCube
