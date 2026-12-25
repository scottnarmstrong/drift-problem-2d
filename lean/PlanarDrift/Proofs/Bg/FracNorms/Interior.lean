module

public import PlanarDrift.Proofs.Bg.FracNorms.InteriorCore
public import PlanarDrift.Proofs.Bg.FracNorms.Oscillation
public import PlanarDrift.Proofs.Bg.FracNorms.Rate

/-! Target `Bg.InteriorHalf`, node `b.interior.half` (§8.2 in the interior): the gradient of a
solution of `-Δw = g` in the norm of order `s < 1/2` of the concentric square of half the side. The
increments of order `|h|^{1/2}` give the rate `3^{-i/2}` for the distances from the averages. The
general square is reduced to the unit square. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace FracNorms

open Spaces

/-- The integral over the square of side two in terms of the normalized norm. -/
private lemma ofReal_integral_two {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : Plane → F} (hf : MemLp f 2 (volume.restrict (openSquare 0 2))) :
    ENNReal.ofReal (∫ x in openSquare 0 2, ‖f x‖ ^ 2) = 4 * avgNorm 2 0 2 f ^ 2 := by
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
  rw [← ofReal_average_norm_sq two_pos hf, setAverage_eq, volume_real_square two_pos, smul_eq_mul,
    h4, ← ENNReal.ofReal_mul (by norm_num)]
  simp only [real_inner_self_eq_norm_sq]
  congr 1
  ring

private lemma avgNorm_sub_congr (hC : Bg.Cells.Stmt) {q r : Plane → Plane}
    (h : ∀ x ∈ openSquare 0 1, q x = r x) (i : ℕ) :
    avgNorm 2 0 1 (fun x => r x - cellMean 0 1 i r x) =
      avgNorm 2 0 1 fun x => q x - cellMean 0 1 i q x := by
  have e : cellMean 0 1 i r = cellMean 0 1 i q := by
    funext x
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [setAverage_eq, setAverage_eq, setIntegral_congr_fun (measurableSet_cell i k) fun y hy =>
      (h y (cell_subset hC one_pos i k hy)).symm]
  rw [avgNorm, avgNorm, Norms.squareMeasure_one, e]
  refine eLpNorm_congr_ae (ae_restrict_of_forall_mem
    (Norms.isOpen_openSquare 0 1).measurableSet fun x hx => ?_)
  simp only [h x hx]

/-- The case of the unit square. -/
private lemma interiorHalf_unit (hC : Bg.Cells.Stmt) {s : ℝ} (hs2 : s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g w : Plane → ℝ) (r : Plane → Plane),
      MemLp g 2 (volume.restrict (openSquare 0 2)) → IsH1 (openSquare 0 2) w r →
      (∀ φ, IsTest (openSquare 0 2) φ →
        ∫ x in openSquare 0 2, ⟪r x, ∇ φ x⟫ = ∫ x in openSquare 0 2, g x * φ x) →
      posNorm s 0 1 r ≤ ENNReal.ofReal C * (avgNorm 2 0 2 r + avgNorm 2 0 2 g) := by
  obtain ⟨C₀, hC₀, H⟩ := exists_increment_bound
  obtain ⟨C₁, hC₁, H1⟩ := exists_posNorm_le_of_rate hs2
  set K := √(32 * C₀ + 4) with hK
  have hK2 : K ^ 2 = 32 * C₀ + 4 := Real.sq_sqrt (by positivity)
  refine ⟨C₁ * K, by positivity, fun g w r hg hw eqn => ?_⟩
  obtain ⟨q, hq, hqr, hinc⟩ := H g w r hg hw eqn
  have eR := ofReal_integral_two hw.gradMemLp
  have eG := ofReal_integral_two hg
  simp only [Real.norm_eq_abs, sq_abs] at eG
  have hR0 : 0 ≤ ∫ x in openSquare 0 2, ‖r x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hG0 : 0 ≤ ∫ x in openSquare 0 2, g x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  generalize ∫ x in openSquare 0 2, ‖r x‖ ^ 2 = R at *
  generalize ∫ x in openSquare 0 2, g x ^ 2 = G at *
  set a := avgNorm 2 0 2 r with ha
  set b := avgNorm 2 0 2 g
  have hab : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
    rw [add_sq]
    gcongr
    exact le_self_add
  have hsub : openSquare (0 : Plane) 1 ⊆ openSquare 0 2 := fun x hx i =>
    (hx i).trans (by norm_num)
  have hbase : avgNorm 2 0 1 r ≤ ENNReal.ofReal K * (a + b) := by
    refine le_of_sq_le ?_
    rw [avgNorm_one_sq (hw.gradMemLp.mono_measure
      (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable]
    calc ∫⁻ x in openSquare 0 1, ‖r x‖ₑ ^ 2 ≤ ∫⁻ x in openSquare 0 2, ‖r x‖ₑ ^ 2 :=
          lintegral_mono_set hsub
      _ = 4 * a ^ 2 := by
          have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero
            ((Norms.memLp_squareMeasure_iff two_pos).2 hw.gradMemLp).aestronglyMeasurable
          norm_num at h
          have hv : volume (openSquare (0 : Plane) 2) = 4 := by
            rw [← ofReal_measureReal (Spaces.volume_openSquare_ne_top _ _),
              volume_real_square two_pos]
            norm_num
          rw [ha, avgNorm, h, squareMeasure, lintegral_smul_measure, hv, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ ENNReal.ofReal (K ^ 2) * (a + b) ^ 2 := by
          gcongr
          · rw [hK2, ← ENNReal.ofReal_ofNat]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          · exact le_self_add
      _ = _ := by rw [mul_pow, ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  refine (H1 Plane 0 1 r _ hbase fun i => ?_).trans (le_of_eq ?_)
  · rw [avgNorm_sub_congr hC hqr]
    refine le_of_sq_le ((avgNorm_sub_cellMean_sq_le hC hq
      (mul_nonneg hC₀.le (add_nonneg hR0 hG0)) hinc i).trans ?_)
    have e3 : ((3 : ℝ) ^ (-(1 / 2 * (i : ℝ)))) ^ 2 = ((3 : ℝ) ^ i)⁻¹ := by
      rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      congr 1
      push_cast
      ring
    calc ENNReal.ofReal (8 * ((3 : ℝ) ^ i)⁻¹ * (C₀ * (R + G)))
        = ENNReal.ofReal (((3 : ℝ) ^ i)⁻¹ * (8 * C₀)) * (4 * (a ^ 2 + b ^ 2)) := by
          rw [mul_add (4 : ℝ≥0∞), ← eR, ← eG, ← ENNReal.ofReal_add hR0 hG0,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ = ENNReal.ofReal (((3 : ℝ) ^ i)⁻¹ * (32 * C₀)) * (a ^ 2 + b ^ 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
      _ ≤ ENNReal.ofReal (((3 : ℝ) ^ i)⁻¹ * K ^ 2) * (a + b) ^ 2 := by
          gcongr
          linarith
      _ = _ := by
          rw [← e3, ENNReal.ofReal_mul (by positivity), mul_pow, mul_pow,
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (Real.sqrt_nonneg _), mul_assoc]
  · rw [ENNReal.ofReal_mul hC₁.le, mul_assoc]

/-- The norms on the square of side `2l` in units of `l`. -/
private lemma avgNorm_two {F : Type} [NormedAddCommGroup F] {z : Plane} {l : ℝ} (hl : 0 < l)
    (f : Plane → F) : avgNorm 2 z (2 * l) f = avgNorm 2 0 2 fun x => f (z + l • x) := by
  have h := Norms.map_squareMeasure (z := z) 0 2 hl
  rw [smul_zero, add_zero, mul_comm] at h
  rw [avgNorm, ← h, (Norms.aff z l hl.ne').measurableEmbedding.eLpNorm_map_measure]
  rfl

private lemma preimage_two {z : Plane} {l : ℝ} (hl : 0 < l) :
    (fun y : Plane => z + l • y) ⁻¹' openSquare z (2 * l) = openSquare 0 2 := by
  ext x
  have h := Norms.mem_openSquare_aff (z := z) (c := 0) (t := 2) hl x
  rw [smul_zero, add_zero, mul_comm] at h
  exact h

/-- The equation in units of `l`. -/
private lemma scaled_eq {z : Plane} {l : ℝ} (hl : 0 < l) {g : Plane → ℝ} {r : Plane → Plane}
    (eqn : ∀ φ, IsTest (openSquare z (2 * l)) φ →
      ∫ x in openSquare z (2 * l), ⟪r x, ∇ φ x⟫ = ∫ x in openSquare z (2 * l), g x * φ x)
    {φ : Plane → ℝ} (hφ : IsTest (openSquare 0 2) φ) :
    ∫ x in openSquare 0 2, ⟪r (z + l • x), ∇ φ x⟫ =
      ∫ x in openSquare 0 2, l * g (z + l • x) * φ x := by
  rw [← preimage_two (z := z) hl] at hφ ⊢
  have ht := isTest_comp_inv_affine hφ hl.ne'
  set θ : Plane → ℝ := fun x => φ (l⁻¹ • (-z + x)) with hθ
  have h1 : ∀ x, θ (z + l • x) = φ x := fun x => by
    simp only [hθ, neg_add_cancel_left, inv_smul_smul₀ hl.ne']
  have h2 : ∀ x, ∇ φ x = l • ∇ θ (z + l • x) := by
    intro x
    have hd : HasFDerivAt (fun x : Plane => z + l • x) (l • ContinuousLinearMap.id ℝ Plane) x :=
      ((hasFDerivAt_id x).const_smul l).const_add z
    have hc := (ht.differentiable (z + l • x)).hasFDerivAt.comp x hd
    have e : θ ∘ (fun x : Plane => z + l • x) = φ := funext h1
    rw [e] at hc
    ext i
    rw [PiLp.smul_apply, gradient_apply, gradient_apply, hc.fderiv]
    simp
  have a1 := setIntegral_affine z hl.ne' (openSquare z (2 * l)) fun x => ⟪r x, ∇ θ x⟫
  have a2 := setIntegral_affine z hl.ne' (openSquare z (2 * l)) fun x => g x * θ x
  simp only [h1] at a2
  simp only [h2, inner_smul_right, mul_assoc]
  rw [integral_const_mul, integral_const_mul, a1, a2, eqn θ ht]

end FracNorms

open FracNorms Spaces in
/-- `b.interior.half`. -/
theorem Bg.InteriorHalf.proof_of (hC : Bg.Cells.Stmt) : Bg.InteriorHalf.Stmt := by
  intro s _ hs2
  obtain ⟨C, -, H⟩ := interiorHalf_unit hC hs2
  refine ⟨C, fun z l g w r hl hg hw eqn => ?_⟩
  have hw' : IsH1 (openSquare 0 2) (l⁻¹ • fun x => w (z + l • x)) fun x => r (z + l • x) := by
    have h := (hw.comp_affine z hl.ne').const_smul l⁻¹
    rw [preimage_two hl] at h
    convert h using 1
    funext x
    simp only [Pi.smul_apply, inv_smul_smul₀ hl.ne']
  have hg' : MemLp (fun x => l * g (z + l • x)) 2 (volume.restrict (openSquare 0 2)) := by
    have h := (memLp_affine z hl.ne' hg).const_mul l
    rwa [preimage_two hl] at h
  have h := H _ _ _ hg' hw' fun φ hφ => scaled_eq hl eqn hφ
  rw [Norms.posNorm_eq hl, avgNorm_two hl, avgNorm_two hl]
  refine h.trans (le_of_eq ?_)
  have e := Norms.avgNorm_const_smul (z := 0) (l := 2) 2 l fun x => g (z + l • x)
  rw [Real.enorm_eq_ofReal hl.le] at e
  rw [← e]
  rfl

/-- `b.interior.half`. -/
theorem Bg.InteriorHalf.proof : Bg.InteriorHalf.Stmt :=
  Bg.InteriorHalf.proof_of Bg.Cells.proof

end PlanarDrift
