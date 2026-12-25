module

public import PlanarDrift.Statements.Model.Gauge

/-! Proof of `Gauge.Affine.Stmt` (`u.model.res.sym`, §5.1, §6.1, §12.4), from
`Resolvent.Affine`: change of variables under `y ↦ z + S O y`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace GaugeLemmas

/-- The similarity `y ↦ z + S O y`. -/
private noncomputable def simEquiv (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) {S : ℝ} (hS : S ≠ 0) :
    Plane ≃ᵐ Plane :=
  (O.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.smul₀ S hS)).trans
    (MeasurableEquiv.addLeft z)

private theorem map_simEquiv (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) {S : ℝ} (hS : 0 < S) :
    volume.map (simEquiv O z hS.ne') = ENNReal.ofReal (S ^ 2)⁻¹ • (volume : Measure Plane) := by
  have h1 : (volume : Measure Plane).map O = volume := O.measurePreserving.map_eq
  have h2 := Measure.map_addHaar_smul (volume : Measure Plane) hS.ne'
  have h3 : (volume : Measure Plane).map (z + ·) = volume := map_add_left_eq_self _ _
  have e : (simEquiv O z hS.ne' : Plane → Plane) = (z + ·) ∘ (S • ·) ∘ O := rfl
  rw [e, ← Measure.map_map (measurable_const_add z)
    ((measurable_const_smul S).comp O.continuous.measurable),
    ← Measure.map_map (measurable_const_smul S) O.continuous.measurable, h1, h2, Measure.map_smul,
    h3]
  · simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [abs_of_pos (by positivity)]
  · exact (measurable_const_add z).aemeasurable

theorem lintegral_similarity (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) {S : ℝ} (hS : 0 < S)
    (f : Plane → ℝ≥0∞) :
    ∫⁻ y, f (z + S • O y) = ENNReal.ofReal (S ^ 2)⁻¹ * ∫⁻ y, f y := by
  have h := (simEquiv O z hS.ne').measurableEmbedding.lintegral_map (μ := volume) f
  rw [map_simEquiv O z hS, lintegral_smul_measure, smul_eq_mul] at h
  exact h.symm

theorem integral_similarity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) {S : ℝ} (hS : 0 < S) (f : Plane → E) :
    ∫ y, f (z + S • O y) = (S ^ 2)⁻¹ • ∫ y, f y := by
  have h := (simEquiv O z hS.ne').measurableEmbedding.integral_map (μ := volume) f
  rw [map_simEquiv O z hS, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h
  exact h.symm

/-- Scaling of the kernel of `(θ-Δ)⁻¹`, at every point. -/
theorem yukawa_scale {S : ℝ} (hS : 0 < S) (θ : ℝ) {x x' : Plane} (h : ‖x'‖ = S * ‖x‖) :
    yukawa (S ^ 2 * θ) x = yukawa θ x' := by
  have h1 := integral_comp_mul_left_Ioi
    (fun t => Real.exp (-(θ * t)) * heat t x') 0 (show 0 < S ^ 2 by positivity)
  rw [mul_zero, smul_eq_mul] at h1
  have h2 : yukawa θ x' = S ^ 2 * ∫ t in Ioi (0 : ℝ),
      Real.exp (-(θ * (S ^ 2 * t))) * heat (S ^ 2 * t) x' := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, yukawa]
  rw [h2, yukawa, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have e1 : ‖x'‖ ^ 2 / (4 * (S ^ 2 * t)) = ‖x‖ ^ 2 / (4 * t) := by rw [h]; field_simp
  have e2 : θ * (S ^ 2 * t) = S ^ 2 * θ * t := by ring
  simp only [heat]
  rw [e1, e2]
  field_simp

private theorem curl_similarity (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) {S σ : ℝ} (hS : 0 < S)
    (hO : ∀ p, rot (O p) = σ • O (rot p)) (e : Plane → Plane) (y : Plane) :
    curl (fun y => S • O.symm (e (z + S • O y))) y = S ^ 2 * σ * curl e (z + S • O y) := by
  set L : Plane ≃L[ℝ] Plane :=
    O.toContinuousLinearEquiv.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 S hS.ne')) with hL
  set M : Plane ≃L[ℝ] Plane :=
    O.symm.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 S hS.ne')) with hM
  set D := fderiv ℝ e (z + S • O y) with hD
  have hd (v : Plane) : fderiv ℝ (fun y => S • O.symm (e (z + S • O y))) y v =
      S • O.symm (D (S • O v)) := by
    have e1 : (fun y => S • O.symm (e (z + S • O y))) = M ∘ ((fun x => e (z + x)) ∘ L) := rfl
    rw [e1, M.comp_fderiv, L.comp_right_fderiv, fderiv_comp_add_left]
    rfl
  set u := O (EuclideanSpace.single 0 1) with hu
  have r0 : rot (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [rot]
  have r1 : rot (EuclideanSpace.single 1 1) = -EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [rot]
  have n1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h : ‖u‖ ^ 2 = 1 := by rw [hu, O.norm_map]; simp
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
  set w := O (EuclideanSpace.single 1 1) with hw
  have h0 : rot u = σ • w := by rw [hu, hO, r0]
  have h1 : rot w = -(σ • u) := by rw [hw, hO, r1, map_neg, smul_neg]
  have a0 : -u 1 = σ * w 0 := by simpa [rot] using congrArg (· 0) h0
  have a1 : u 0 = σ * w 1 := by simpa [rot] using congrArg (· 1) h0
  have a2 : w 0 = -(σ * u 1) := by simpa [rot] using congrArg (· 1) h1
  have a3 : w 1 = σ * u 0 := by
    have := congrArg (· 0) h1
    simp [rot] at this
    linarith
  have hσ : σ ^ 2 = 1 := by
    have b0 : u 0 = σ ^ 2 * u 0 := by rw [a3] at a1; linarith
    have b1 : u 1 = σ ^ 2 * u 1 := by rw [a2] at a0; linarith
    linear_combination (1 - σ ^ 2) * n1 - u 0 * b0 - u 1 * b1
  have hin (v : Plane) (q : Plane) (i : Fin 2) (hq : q = EuclideanSpace.single i 1) :
      (O.symm v) i = v 0 * (O q) 0 + v 1 * (O q) 1 := by
    have : ⟪O.symm v, q⟫ = ⟪v, O q⟫ := by
      rw [← O.inner_map_map, O.apply_symm_apply]
    rw [hq] at this ⊢
    rw [EuclideanSpace.inner_single_right] at this
    simp only [PiLp.inner_apply, Fin.sum_univ_two] at this
    simp at this
    linarith
  have hlin (v : Plane) (i : Fin 2) : (D v) i =
      v 0 * (D (EuclideanSpace.single 0 1)) i + v 1 * (D (EuclideanSpace.single 1 1)) i := by
    have : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext j; fin_cases j <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp
  rw [curl, curl, hd, hd, ← hu, ← hw, ← hD]
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
  rw [hin _ _ 1 rfl, hin _ _ 0 rfl, ← hu, ← hw]
  simp only [hlin u, hlin w, a2, a3]
  linear_combination (S ^ 2 * σ * ((D (EuclideanSpace.single 0 1)) 1 -
    (D (EuclideanSpace.single 1 1)) 0)) * n1

end GaugeLemmas

open GaugeLemmas in
theorem Gauge.Affine.proof_of (h : Resolvent.Affine.Stmt) : Gauge.Affine.Stmt := by
  intro η r S σ b b' O z _ hr hS hb hb1 hb' hO
  have hSr : ((r / S) ^ 2)⁻¹ = S ^ 2 * (r ^ 2)⁻¹ := by field_simp
  have hρ (y : Plane) : density (S * η) b' (r / S) y = density η b r (z + S • O y) := by
    have h1 (x : Plane) := (h η r S b b' O z hr hS hb hb1 hb').1 (r ^ 2)⁻¹ x y (by positivity)
    rw [density, density, hSr]
    congr 1
    simp only [← h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_similarity O z hS (fun x => greenDensity η b (r ^ 2)⁻¹ x (z + S • O y)),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  have he (y : Plane) : residual (S * η) b' (r / S) y =
      S • O.symm (residual η b r (z + S • O y)) := by
    have h1 := integral_similarity O z hS fun x =>
      O.symm ((smoothing r (z + S • O y - x) * (η * density η b r x)) • b x)
    rw [residual, residual, show ∀ v, O.symm v = O.symm.toContinuousLinearEquiv v from
      fun _ => rfl, ← O.symm.toContinuousLinearEquiv.integral_comp_comm]
    change _ = S • ∫ x, O.symm _
    have h2 : ∫ x, O.symm ((smoothing r (z + S • O y - x) * (η * density η b r x)) • b x) =
        S ^ 2 • ∫ x, O.symm ((smoothing r (z + S • O y - (z + S • O x)) *
          (η * density η b r (z + S • O x))) • b (z + S • O x)) := by
      rw [h1, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [h2, ← integral_smul, ← integral_smul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h3 : smoothing (r / S) (y - x) =
        S ^ 2 * smoothing r (z + S • O y - (z + S • O x)) := by
      rw [smoothing, smoothing, hSr, yukawa_scale hS (r ^ 2)⁻¹
        (x' := z + S • O y - (z + S • O x)), mul_assoc]
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, O.norm_map,
        Real.norm_of_nonneg hS.le]
    beta_reduce
    rw [hρ x, h3, hb']
    simp only [map_smul, smul_smul]
    congr 1
    ring
  refine fun y => ⟨hρ y, he y, ?_⟩
  rw [stream, stream, funext he, curl_similarity O z hS hO]
  field_simp

end PlanarDrift
