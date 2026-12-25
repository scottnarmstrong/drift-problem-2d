module

public import PlanarDrift.Defs.Residual
public import PlanarDrift.Statements.Model.Gauge
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Model.SetupResolvent

/-! "By (P1) we may assume that the square, in units of `r`, is contained in `B₁`", §11.5, §11.5. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- The residual of a shifted drift. -/
lemma residual_shift (hA : Gauge.Affine.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (z : Plane)
    (b : Drift) (y : Plane) :
    residual η (Drift.shift z b) r y = residual η b r (y + z) := by
  have h := (hA η r 1 1 b _ (LinearIsometryEquiv.refl ℝ Plane) z hη hr one_pos
    b.measurable_coe b.norm_value_le rfl (fun p => by simp) y).2.1
  have e : (Drift.shift z b : Plane → Plane) =ᵐ[volume]
      fun y => (LinearIsometryEquiv.refl ℝ Plane).symm
        (b (z + (1 : ℝ) • (LinearIsometryEquiv.refl ℝ Plane) y)) := by
    filter_upwards [Drift.shift_ae_eq (b := b) z] with x hx
    rw [hx, one_smul, add_comm]
    rfl
  rw [residual_congr e]
  simp only [one_mul, div_one, one_smul] at h ⊢
  rw [h, add_comm]
  rfl

/-- The probability of a shifted event, for outer measures. -/
lemma measure_shift_le {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q) (z : Fin 2 → ℤ)
    (B : Set Drift) : μ (Drift.shift (latticePoint z) ⁻¹' B) ≤ μ B := by
  have h := Measure.le_map_apply (μ := μ)
    (Drift.continuous_shift (latticePoint z)).measurable.aemeasurable B
  rwa [hμ.stationary z] at h

lemma exists_near_lattice (x : Plane) : ∃ z : Fin 2 → ℤ, ∀ i, |x i - z i| ≤ 1 / 2 :=
  ⟨fun i => round (x i), fun _ => abs_sub_round _⟩

/-- The square with centre `x` and side `r ≥ 3`, after the shift by `z`, is in the disk `B_r`. -/
lemma norm_sub_lattice_le {r : ℝ} (hr : 3 ≤ r) {x y : Plane} {z : Fin 2 → ℤ}
    (hz : ∀ i, |x i - z i| ≤ 1 / 2) (hy : y ∈ openSquare x r) :
    ‖r⁻¹ • (y - latticePoint z)‖ ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have h : ∀ i, |(y - latticePoint z) i| ≤ (r + 1) / 2 := by
    intro i
    have h1 := (abs_lt.1 (hy i))
    have h2 := (abs_le.1 (hz i))
    have e : (y - latticePoint z) i = y i - z i := rfl
    rw [e, abs_le]
    constructor <;> linarith
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0, mul_one,
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨hr0.le, ?_⟩
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  simp only [Real.norm_eq_abs]
  nlinarith

/-- The residual in the square, from the residual of the shifted drift in units of `r`. -/
lemma smul_residual_eq (hA : Gauge.Affine.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    (z y : Plane) (b : Drift) :
    r • residual η b r y =
      rescale 0 r (r • residual η (Drift.shift z b) r) (r⁻¹ • (y - z)) := by
  simp only [rescale, Pi.smul_apply, zero_add]
  rw [residual_shift hA hη hr, smul_inv_smul₀ hr.ne', sub_add_cancel]

/-- The normalized Hölder norm in the square from bounds in the unit disk. -/
lemma residualNorm_le (hA : Gauge.Affine.Stmt) {η r B : ℝ} (hη : 0 ≤ η) (hr : 3 ≤ r)
    (hB : 0 ≤ B) {x : Plane} {z : Fin 2 → ℤ} (hz : ∀ i, |x i - z i| ≤ 1 / 2) (b : Drift)
    (h : ∀ u u' : Plane, ‖u‖ ≤ 1 → ‖u'‖ ≤ 1 →
      ‖rescale 0 r (r • residual η (Drift.shift (latticePoint z) b) r) u‖ ≤ B ∧
      ‖rescale 0 r (r • residual η (Drift.shift (latticePoint z) b) r) u -
          rescale 0 r (r • residual η (Drift.shift (latticePoint z) b) r) u'‖ ≤
        B * ‖u - u'‖ ^ (99 / 100 : ℝ)) :
    residualNorm η r x b ≤ ENNReal.ofReal (2 * B) := by
  have hr0 : 0 < r := by linarith
  have e := fun y => smul_residual_eq hA hη hr0 (latticePoint z) y b
  rw [two_mul, ENNReal.ofReal_add hB hB, residualNorm, holderNorm]
  refine add_le_add (iSup₂_le fun y hy => ?_) ?_
  · rw [e, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (h _ _ (norm_sub_lattice_le hr hz hy) (norm_sub_lattice_le hr hz hy)).1
  · have hr1 : 0 < r ^ (99 / 100 : ℝ) := by positivity
    have key : (⨆ y ∈ openSquare x r, ⨆ y' ∈ openSquare x r,
        ‖r • residual η b r y - r • residual η b r y'‖ₑ / ‖y - y'‖ₑ ^ (99 / 100 : ℝ)) ≤
        ENNReal.ofReal (B / r ^ (99 / 100 : ℝ)) := by
      refine iSup₂_le fun y hy => iSup₂_le fun y' hy' => ?_
      rcases eq_or_ne y y' with rfl | hne
      · simp
      have hd : 0 < ‖y - y'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have h1 := (h _ _ (norm_sub_lattice_le hr hz hy) (norm_sub_lattice_le hr hz hy')).2
      have e2 : r⁻¹ • (y - latticePoint z) - r⁻¹ • (y' - latticePoint z) = r⁻¹ • (y - y') := by
        rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [← e, ← e, e2, norm_smul, norm_inv,
        Real.norm_of_nonneg hr0.le, Real.mul_rpow (by positivity) hd.le,
        Real.inv_rpow hr0.le] at h1
      rw [← ofReal_norm, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_pos hd, ← ENNReal.ofReal_div_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 (h1.trans_eq ?_))
      field_simp
    calc _ ≤ ENNReal.ofReal (r ^ (99 / 100 : ℝ)) *
          ENNReal.ofReal (B / r ^ (99 / 100 : ℝ)) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hr1.le]
          congr 1
          field_simp

end PlanarDrift
