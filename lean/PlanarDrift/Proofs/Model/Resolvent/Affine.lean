module

public import PlanarDrift.Proofs.Model.Resolvent.Base
public import PlanarDrift.Proofs.Bg.Spaces.Affine
public import PlanarDrift.Statements.Model.Resolvent

/-! Target `Resolvent.Affine` (§5.1, §5.2, §7.2, §7.3): the kernels of the resolvent under
the similarity `y ↦ z + S O y`, by a change of variables in every term of the two series. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace Res

/-- The similarity `y ↦ z + S O y`. -/
@[expose] def sim (z : Plane) (S : ℝ) (O : Plane ≃ₗᵢ[ℝ] Plane) (y : Plane) : Plane :=
  z + S • O y

variable {η θ S : ℝ} {b : Plane → Plane} {O : Plane ≃ₗᵢ[ℝ] Plane} {z : Plane}

theorem measurableEmbedding_sim (hS : S ≠ 0) : MeasurableEmbedding (sim z S O) :=
  (Spaces.measurableEmbedding_affine z hS).comp O.toHomeomorph.measurableEmbedding

theorem map_sim (hS : S ≠ 0) : Measure.map (sim z S O) (volume : Measure Plane) =
    ENNReal.ofReal (S ^ 2)⁻¹ • volume := by
  have h1 := Spaces.map_affine_restrict z hS univ
  rw [preimage_univ, Measure.restrict_univ] at h1
  rw [← h1]
  nth_rewrite 2 [← O.measurePreserving.map_eq]
  rw [Measure.map_map (Spaces.measurableEmbedding_affine z hS).measurable
    O.continuous.measurable]
  rfl

theorem integral_sim (hS : S ≠ 0) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) : ∫ y, f y = S ^ 2 • ∫ y, f (sim z S O y) := by
  rw [← (measurableEmbedding_sim hS).integral_map f, map_sim hS, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem lintegral_sim (hS : S ≠ 0) (f : Plane → ℝ≥0∞) :
    ∫⁻ y, f y = ENNReal.ofReal (S ^ 2) * ∫⁻ y, f (sim z S O y) := by
  rw [← (measurableEmbedding_sim hS).lintegral_map f, map_sim hS, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

theorem sim_sub (x y : Plane) : sim z S O x - sim z S O y = S • O (x - y) := by
  simp only [sim, map_sub, smul_sub]
  abel

theorem yukawa_sim (hS : 0 < S) (θ : ℝ) (v : Plane) :
    yukawa θ (S • O v) = yukawa (S ^ 2 * θ) v := by
  have h := integral_comp_mul_left_Ioi'
    (fun t => Real.exp (-(θ * t)) * heat t (S • O v)) 0 (b := S ^ 2) (by positivity)
  rw [mul_zero, ← integral_smul] at h
  rw [yukawa, yukawa, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  simp only [heat, norm_smul, O.norm_map, Real.norm_of_nonneg hS.le, smul_eq_mul]
  have e1 : (S * ‖v‖) ^ 2 / (4 * (S ^ 2 * t)) = ‖v‖ ^ 2 / (4 * t) := by field_simp
  have e2 : θ * (S ^ 2 * t) = S ^ 2 * θ * t := by ring
  rw [e1, e2]
  have := Real.pi_pos
  field_simp

theorem gradient_yukawa_sim (hS : 0 < S) (θ : ℝ) (v : Plane) :
    ∇ (yukawa θ) (S • O v) = S⁻¹ • O (∇ (yukawa (S ^ 2 * θ)) v) := by
  have h1 := Spaces.gradient_comp_isometry O (fun v => yukawa θ (S • v)) v
  have h2 : ∇ (fun v => yukawa θ (S • v)) (O v) = S • ∇ (yukawa θ) (S • O v) := by
    simp only [gradient, fderiv_comp_smul, map_smul]
  have h3 : (fun v => yukawa θ (S • O v)) = yukawa (S ^ 2 * θ) := funext (yukawa_sim hS θ)
  rw [h3, h2] at h1
  rw [h1, O.apply_symm_apply, smul_smul, inv_mul_cancel₀ hS.ne', one_smul]

/-- The drift in the new coordinates. -/
@[expose] noncomputable def simDrift (z : Plane) (S : ℝ) (O : Plane ≃ₗᵢ[ℝ] Plane)
    (b : Plane → Plane) (y : Plane) : Plane := O.symm (b (sim z S O y))

theorem bornTerm_sim (hS : 0 < S) (θ : ℝ) (n : ℕ) (x y : Plane) :
    bornTerm η b θ n (sim z S O x) (sim z S O y) =
      bornTerm (S * η) (simDrift z S O b) (S ^ 2 * θ) n x y := by
  induction n generalizing y with
  | zero => simp only [bornTerm, sim_sub, yukawa_sim hS]
  | succ n ih =>
    simp only [bornTerm]
    rw [integral_sim (z := z) (O := O) hS.ne', smul_eq_mul, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [ih, sim_sub, gradient_yukawa_sim hS, simDrift, inner_smul_right]
    have : ⟪O.symm (b (sim z S O w)), ∇ (yukawa (S ^ 2 * θ)) (w - y)⟫ =
        ⟪b (sim z S O w), O (∇ (yukawa (S ^ 2 * θ)) (w - y))⟫ := by
      rw [← O.inner_map_map, O.apply_symm_apply]
    rw [this]
    field_simp

theorem greenDensity_sim (hS : 0 < S) (θ : ℝ) (x y : Plane) :
    greenDensity η b θ (sim z S O x) (sim z S O y) =
      greenDensity (S * η) (simDrift z S O b) (S ^ 2 * θ) x y := by
  have e : S ^ 2 * (θ + 16 * η ^ 2) = S ^ 2 * θ + 16 * (S * η) ^ 2 := by ring
  have hb : ∀ x y, bornDensity η b (θ + 16 * η ^ 2) (sim z S O x) (sim z S O y) =
      bornDensity (S * η) (simDrift z S O b) (S ^ 2 * θ + 16 * (S * η) ^ 2) x y := fun x y => by
    simp only [bornDensity, bornTerm_sim hS, e]
  simp only [greenDensity, observedDensity]
  refine tsum_congr fun k => ?_
  induction k generalizing y with
  | zero => exact hb x y
  | succ k ih =>
    simp only [observedTerm, setLIntegral_univ]
    rw [lintegral_sim (z := z) (O := O) hS.ne', ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    simp only [ih, hb]
    congr 2
    ring

theorem resolventLaw_sim (hS : 0 < S) {r : ℝ} (hr : 0 < r) (x : Plane) :
    resolventLaw η b r (sim z S O x) =
      (resolventLaw (S * η) (simDrift z S O b) (r / S) x).map (sim z S O) := by
  have hemb := measurableEmbedding_sim (z := z) (O := O) hS.ne'
  ext s hs
  have hs' := hemb.measurable hs
  have e : ((r / S) ^ 2)⁻¹ = S ^ 2 * (r ^ 2)⁻¹ := by field_simp
  rw [Measure.map_apply hemb.measurable hs, resolventLaw, resolventLaw, Measure.smul_apply,
    Measure.smul_apply, green, green, withDensity_apply _ hs, withDensity_apply _ hs',
    ← lintegral_indicator hs, ← lintegral_indicator hs', lintegral_sim (z := z) (O := O) hS.ne',
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), e,
    mul_comm (r ^ 2)⁻¹]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [← indicator_comp_right]
  refine congrArg (fun F => (sim z S O ⁻¹' s).indicator F y) (funext fun y => ?_)
  exact greenDensity_sim hS _ x y

end Res

/-- `u.model.res.sym`: the resolvent under similarities. -/
theorem Resolvent.Affine.proof : Resolvent.Affine.Stmt := by
  rintro η r S b _ O z hr hS - - rfl
  exact ⟨fun θ x y _ => Res.greenDensity_sim hS θ x y, Res.resolventLaw_sim hS hr⟩

end PlanarDrift
