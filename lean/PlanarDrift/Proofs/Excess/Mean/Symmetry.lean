module

public import PlanarDrift.Proofs.Excess.Mean.Equation
public import PlanarDrift.Proofs.Excess.Mean.Means

/-! The symmetries used in (P3) and (P1), §12.4: the quarter turn and one reflection, and the
behaviour of `ξ`, `∇Φ` and the gauge under them and under shifts. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.FluxDefect (volume_line)

namespace PlanarDrift

namespace ExcMean

/-! ### The two symmetries -/

/-- The quarter turn. -/
noncomputable def quarter : Plane ≃ₗᵢ[ℝ] Plane where
  toFun := rot
  invFun x := -rot x
  map_add' x y := by
    ext i; fin_cases i <;> simp [rot, add_comm]
  map_smul' c x := by
    ext i; fin_cases i <;> simp [rot]
  left_inv x := by
    ext i; fin_cases i <;> simp [rot]
  right_inv x := by
    ext i; fin_cases i <;> simp [rot]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [rot, Fin.sum_univ_two, add_comm]

lemma quarter_apply (x : Plane) : quarter x = rot x := by
  rfl

/-- The reflection `(x₁, x₂) ↦ (x₁, -x₂)`. -/
noncomputable def flip : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := WithLp.toLp 2 ![x 0, -x 1]
  invFun x := WithLp.toLp 2 ![x 0, -x 1]
  map_add' x y := by
    ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by
    ext i; fin_cases i <;> simp
  left_inv x := by
    ext i; fin_cases i <;> simp
  right_inv x := by
    ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two]

lemma flip_apply_zero (x : Plane) : flip x 0 = x 0 := by
  have : flip x = WithLp.toLp 2 ![x 0, -x 1] := by rfl
  rw [this]; simp

lemma flip_apply_one (x : Plane) : flip x 1 = -x 1 := by
  have : flip x = WithLp.toLp 2 ![x 0, -x 1] := by rfl
  rw [this]; simp

lemma quarter_zero (x : Plane) : quarter x 0 = -x 1 := by simp [quarter_apply, rot]

lemma quarter_one (x : Plane) : quarter x 1 = x 0 := by simp [quarter_apply, rot]

lemma quarter_square : quarter '' openSquare 0 2 = openSquare 0 2 := by
  ext y
  rw [LinearIsometryEquiv.image_eq_preimage_symm]
  have h : quarter (quarter.symm y) = y := quarter.apply_symm_apply y
  have h0 : y 0 = -(quarter.symm y) 1 := by rw [← quarter_zero (quarter.symm y), h]
  have h1 : y 1 = (quarter.symm y) 0 := by rw [← quarter_one (quarter.symm y), h]
  simp only [mem_preimage, openSquare, mem_ofPred_eq, Fin.forall_fin_two, PiLp.zero_apply,
    sub_zero, h0, h1, abs_neg]
  exact and_comm

lemma flip_square : flip '' openSquare 0 2 = openSquare 0 2 := by
  ext y
  rw [LinearIsometryEquiv.image_eq_preimage_symm]
  have h : flip (flip.symm y) = y := flip.apply_symm_apply y
  have h0 : y 0 = (flip.symm y) 0 := by rw [← flip_apply_zero (flip.symm y), h]
  have h1 : y 1 = -(flip.symm y) 1 := by rw [← flip_apply_one (flip.symm y), h]
  simp only [mem_preimage, openSquare, mem_ofPred_eq, Fin.forall_fin_two, PiLp.zero_apply,
    sub_zero, h0, h1, abs_neg]

lemma rot_quarter (v : Plane) : rot (quarter v) = (1 : ℝ) • quarter (rot v) := by
  rw [one_smul, quarter_apply, quarter_apply]

lemma rot_flip (v : Plane) : rot (flip v) = (-1 : ℝ) • flip (rot v) := by
  ext i
  fin_cases i <;> simp [rot, flip_apply_zero, flip_apply_one]

/-! ### The unit cell is preserved up to a translation and a null set -/

/-- A measure preserving affine map which maps the unit cell to itself up to a null set. -/
lemma measurePreserving_cell_of {g : Plane → Plane} (hg : MeasurePreserving g volume volume)
    (h : ∀ᵐ x, (g x ∈ unitCell ↔ x ∈ unitCell)) :
    MeasurePreserving g cellMeasure cellMeasure := by
  have h1 := hg.restrict_preimage BgMean.measurableSet_unitCell
  have h2 : (g ⁻¹' unitCell : Set Plane) =ᵐ[volume] unitCell :=
    Filter.eventuallyEqSet_iff.2 h
  rw [Measure.restrict_congr_set h2] at h1
  rwa [cellMeasure_def]

lemma quarter_cell :
    MeasurePreserving (fun x => quarter x + latticePoint ![1, 0]) cellMeasure cellMeasure := by
  refine measurePreserving_cell_of ?_ ?_
  · exact (measurePreserving_add_right volume (latticePoint ![1, 0])).comp
      quarter.measurePreserving
  · have h0 : ∀ᵐ x : Plane, x 1 ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (volume_line 1 0)
    have h1 : ∀ᵐ x : Plane, x 1 ≠ 1 := measure_eq_zero_iff_ae_notMem.1 (volume_line 1 1)
    filter_upwards [h0, h1] with x hx0 hx1
    have e0 : (quarter x + latticePoint ![1, 0]) 0 = 1 - x 1 := by
      simp [quarter_zero, latticePoint]; ring
    have e1 : (quarter x + latticePoint ![1, 0]) 1 = x 0 := by
      simp [quarter_one, latticePoint]
    simp only [unitCell, mem_ofPred_eq, Fin.forall_fin_two, e0, e1]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨c, lt_of_le_of_ne (by linarith) (Ne.symm hx0) |>.le, lt_of_le_of_ne (by linarith) hx1⟩
    · rintro ⟨c, a, b⟩
      have a' : 0 < x 1 := lt_of_le_of_ne a (Ne.symm hx0)
      exact ⟨⟨by linarith, by linarith⟩, c⟩

lemma flip_cell :
    MeasurePreserving (fun x => flip x + latticePoint ![0, 1]) cellMeasure cellMeasure := by
  refine measurePreserving_cell_of ?_ ?_
  · exact (measurePreserving_add_right volume (latticePoint ![0, 1])).comp
      flip.measurePreserving
  · have h0 : ∀ᵐ x : Plane, x 1 ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (volume_line 1 0)
    have h1 : ∀ᵐ x : Plane, x 1 ≠ 1 := measure_eq_zero_iff_ae_notMem.1 (volume_line 1 1)
    filter_upwards [h0, h1] with x hx0 hx1
    have e0 : (flip x + latticePoint ![0, 1]) 0 = x 0 := by
      simp [flip_apply_zero, latticePoint]
    have e1 : (flip x + latticePoint ![0, 1]) 1 = 1 - x 1 := by
      simp [flip_apply_one, latticePoint]; ring
    simp only [unitCell, mem_ofPred_eq, Fin.forall_fin_two, e0, e1]
    constructor
    · rintro ⟨c, a, b⟩
      have b' : 0 < x 1 := by
        refine lt_of_le_of_ne (by linarith) (Ne.symm hx0)
      exact ⟨c, b'.le, lt_of_le_of_ne (by linarith) hx1⟩
    · rintro ⟨c, a, b⟩
      have a' : 0 < x 1 := lt_of_le_of_ne a (Ne.symm hx0)
      exact ⟨c, by linarith, by linarith⟩

/-! ### The fields of a transformed drift -/

lemma gradient_comp_iso {g : Plane → ℝ} (O : Plane ≃ₗᵢ[ℝ] Plane) {x : Plane}
    (h : DifferentiableAt ℝ g (O x)) : ∇ (fun y => g (O y)) x = O.symm (∇ g (O x)) := by
  refine ext_inner_right ℝ fun v => ?_
  have h1 : HasFDerivAt (fun y => g (O y))
      ((fderiv ℝ g (O x)).comp (O.toContinuousLinearEquiv : Plane →L[ℝ] Plane)) x :=
    h.hasFDerivAt.comp x O.toContinuousLinearEquiv.hasFDerivAt
  rw [inner_gradient', h1.fderiv, ← O.inner_map_map (O.symm (∇ g (O x))) v,
    O.apply_symm_apply, inner_gradient']
  rfl

lemma gradient_translate (g : Plane → ℝ) (z x : Plane) :
    ∇ (fun y => g (y + z)) x = ∇ g (x + z) := by
  unfold gradient
  rw [fderiv_comp_add_right]

lemma resolventLaw_conj (hA : Resolvent.Affine.Stmt) {η r : ℝ} (hr : 0 < r) (b : Drift)
    (O : Plane ≃ₗᵢ[ℝ] Plane) (x : Plane) :
    resolventLaw η b r (O x) = (resolventLaw η (Drift.conj O b) r x).map O := by
  have h := (hA η r 1 b (fun y => O.symm (b (O y))) O 0 hr one_pos (Drift.measurable_coe b)
    (Drift.norm_value_le b) (by funext y; simp)).2 x
  simp only [one_smul, zero_add, one_mul, div_one] at h
  rw [h, resolventLaw_congr (Drift.conj_ae_eq b O)]

lemma meanShift_conj (hA : Resolvent.Affine.Stmt) {η r : ℝ} (hr : 0 < r) (b : Drift)
    (O : Plane ≃ₗᵢ[ℝ] Plane) (p x : Plane) :
    meanShift η (Drift.conj O b) r p x = meanShift η b r (O p) (O x) := by
  unfold meanShift
  rw [resolventLaw_conj hA hr b O x,
    integral_map O.continuous.measurable.aemeasurable
      (continuous_const.inner (continuous_id.sub continuous_const)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [← map_sub, O.inner_map_map]

lemma positionGrad_conj (hA : Resolvent.Affine.Stmt) (hreg : Excess.MeanShiftRegular.Stmt)
    {η r : ℝ} (hη : 0 < η) (hr : 0 < r) (b : Drift) (O : Plane ≃ₗᵢ[ℝ] Plane) (p x : Plane) :
    positionGrad η (Drift.conj O b) r p x = O.symm (positionGrad η b r (O p) (O x)) := by
  obtain ⟨⟨K, hK⟩, -⟩ := hreg η r hη hr
  have e : meanShift η (Drift.conj O b) r p = fun y => meanShift η b r (O p) (O y) :=
    funext fun y => meanShift_conj hA hr b O p y
  have hd := (hK b (O p)).1.differentiable one_ne_zero (O x)
  rw [positionGrad, positionGrad, e, gradient_comp_iso O hd, map_add, O.symm_apply_apply]

lemma positionGrad_shift (hreg : Excess.MeanShiftRegular.Stmt) {η r : ℝ} (hη : 0 < η)
    (hr : 0 < r) (b : Drift) (p z x : Plane) :
    positionGrad η (Drift.shift z b) r p x = positionGrad η b r p (x + z) := by
  have e : meanShift η (Drift.shift z b) r p = fun y => meanShift η b r p (y + z) :=
    funext fun y => (hreg η r hη hr).2.2.2 b p z y
  rw [positionGrad, positionGrad, e, gradient_translate]

lemma gauge_conj (hG : Gauge.Affine.Stmt) {η r σ : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (b : Drift)
    (O : Plane ≃ₗᵢ[ℝ] Plane) (hO : ∀ v, rot (O v) = σ • O (rot v)) (x : Plane) :
    density η (Drift.conj O b) r x = density η b r (O x) ∧
      residual η (Drift.conj O b) r x = O.symm (residual η b r (O x)) ∧
      stream η (Drift.conj O b) r x = σ * stream η b r (O x) := by
  have h := hG η r 1 σ b (fun y => O.symm (b (O y))) O 0 hη hr one_pos (Drift.measurable_coe b)
    (Drift.norm_value_le b) (by funext y; simp) hO x
  simp only [one_smul, zero_add, one_mul, div_one] at h
  have hc := Drift.conj_ae_eq b O
  rw [density_congr hc, residual_congr hc, stream_congr hc]
  exact h

lemma gauge_shift (hG : Gauge.Affine.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (b : Drift)
    (z x : Plane) :
    density η (Drift.shift z b) r x = density η b r (x + z) ∧
      residual η (Drift.shift z b) r x = residual η b r (x + z) ∧
      stream η (Drift.shift z b) r x = stream η b r (x + z) := by
  have h := hG η r 1 1 b (fun y => b (z + y)) (LinearIsometryEquiv.refl ℝ Plane) z hη hr
    one_pos (Drift.measurable_coe b) (Drift.norm_value_le b)
    (by funext y; simp [LinearIsometryEquiv.eq_symm_apply]) (by simp) x
  simp only [LinearIsometryEquiv.coe_refl, id_eq, one_smul, one_mul, div_one] at h
  have hc : (Drift.shift z b : Plane → Plane) =ᵐ[volume] fun y => b (z + y) := by
    refine (Drift.shift_ae_eq b z).trans (ae_of_all _ fun y => ?_)
    simp only [add_comm y z]
  rw [density_congr hc, residual_congr hc, stream_congr hc, add_comm x z]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.trans ?_, h3⟩
  simp [LinearIsometryEquiv.symm_apply_eq]

end ExcMean

end PlanarDrift
