module

public import PlanarDrift.Statements.Model.Killed
import PlanarDrift.Proofs.Model.KilledB.Basic
import PlanarDrift.Proofs.Bg.Spaces.Facts

/-! Target `Killed.Affine` (`u.model.res.sym` in open sets, §5.2, §7.2, §7.6): the map
`y ↦ z + S O y` carries the resolvents in open sets to those of the transformed drift. Proved by
uniqueness of the solutions and not from the series, since the rates `m` of the definition are
integers. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace KilledB

variable {U : Set Plane} {η θ S : ℝ} {b : Plane → Plane} {O : Plane ≃ₗᵢ[ℝ] Plane} {z : Plane}

/-- The similarity `y ↦ z + S O y` as a homeomorphism. -/
private theorem exists_homeomorph (hS : S ≠ 0) (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) :
    ∃ e : Plane ≃ₜ Plane, ∀ y, e y = z + S • O y :=
  ⟨(O.toHomeomorph.trans (Homeomorph.smulOfNeZero S hS)).trans (Homeomorph.addLeft z),
    fun _ => rfl⟩

private theorem isBounded_preimage (hS : S ≠ 0) (hU : Bornology.IsBounded U) :
    Bornology.IsBounded ((fun y => z + S • O y) ⁻¹' U) := by
  obtain ⟨e, he⟩ := exists_homeomorph hS O z
  have h1 : (fun y => z + S • O y) = e := (funext he).symm
  rw [h1]
  exact (e.isCompact_preimage.2 hU.isCompact_closure).isBounded.subset
    (preimage_mono subset_closure)

private theorem mass_condition (hS : 0 < S) (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) :
    0 < S ^ 2 * θ ∨ (0 ≤ S ^ 2 * θ ∧ Bornology.IsBounded ((fun y => z + S • O y) ⁻¹' U)) := by
  rcases hθ with h | ⟨h, h'⟩
  · exact Or.inl (by positivity)
  · exact Or.inr ⟨by positivity, isBounded_preimage hS.ne' h'⟩

private theorem setIntegral_sim (hS : S ≠ 0) (F : Plane → ℝ) :
    ∫ y in (fun y => z + S • O y) ⁻¹' U, F (z + S • O y) = (S ^ 2)⁻¹ * ∫ x in U, F x := by
  rw [← Spaces.setIntegral_affine z hS U F]
  exact Spaces.setIntegral_comp_isometry O ((fun y => z + S • y) ⁻¹' U) fun y => F (z + S • y)

/-- A test function in the preimage is the composition of one in `U`. -/
private theorem exists_test (hS : S ≠ 0) {φ : Plane → ℝ}
    (hφ : IsTest ((fun y => z + S • O y) ⁻¹' U) φ) :
    ∃ ψ, IsTest U ψ ∧ ∀ y, φ y = ψ (z + S • O y) ∧ ∇ φ y = S • O.symm (∇ ψ (z + S • O y)) := by
  have h1 : IsTest (O ⁻¹' ((fun y => z + S • y) ⁻¹' U)) φ := hφ
  have h2 := Spaces.isTest_comp_inv_affine (Spaces.isTest_comp_isometry_symm O h1) hS
  have e : ∀ y, φ y = φ (O.symm (S⁻¹ • (-z + (z + S • O y)))) := fun y => by
    rw [neg_add_cancel_left, inv_smul_smul₀ hS, O.symm_apply_apply]
  refine ⟨_, h2, fun y => ⟨e y, ?_⟩⟩
  set ψ : Plane → ℝ := fun x => φ (O.symm (S⁻¹ • (-z + x))) with hψ
  have e1 : φ = fun y => (fun w => ψ (z + S • w)) (O y) := funext e
  have e2 : ∀ w, ∇ (fun w => ψ (z + S • w)) w = S • ∇ ψ (z + S • w) := fun w => by
    ext i
    rw [PiLp.smul_apply, Spaces.gradient_apply, Spaces.gradient_apply]
    have hd : HasFDerivAt (fun w : Plane => z + S • w) (S • ContinuousLinearMap.id ℝ Plane) w :=
      ((hasFDerivAt_id w).const_smul S).const_add z
    have h3 := ((h2.differentiable (z + S • w)).hasFDerivAt.comp w hd).fderiv
    have h4 : fderiv ℝ (fun w => ψ (z + S • w)) w = _ := h3
    rw [h4]
    simp [hψ]
  conv_lhs => rw [e1]
  exact (Spaces.gradient_comp_isometry O (fun w => ψ (z + S • w)) y).trans
    (by rw [e2, map_smul])

private theorem measurable_sim (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) (S : ℝ) (hb : Measurable b) :
    Measurable fun y => O.symm (b (z + S • O y)) :=
  O.symm.continuous.measurable.comp
    (hb.comp (by fun_prop : Continuous fun y : Plane => z + S • O y).measurable)

private theorem memLp_sim (hS : S ≠ 0) {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    MemLp (fun y => S ^ 2 * f (z + S • O y)) 2
      (volume.restrict ((fun y => z + S • O y) ⁻¹' U)) :=
  (Spaces.memLp_comp_isometry O (Spaces.memLp_affine z hS hf)).const_mul _

variable (hS0 : 0 < S) (hU : IsOpen U)

include hS0 in
private theorem weak_sim {f u : Plane → ℝ} {p : Plane → Plane} (h : IsWeakDriftSol U η b θ f u p) :
    IsWeakDriftSol ((fun y => z + S • O y) ⁻¹' U) (S * η) (fun y => O.symm (b (z + S • O y)))
      (S ^ 2 * θ) (fun y => S ^ 2 * f (z + S • O y)) (fun y => u (z + S • O y))
      (fun y => S • O.symm (p (z + S • O y))) := by
  intro φ hφ
  obtain ⟨ψ, hψ, e⟩ := exists_test hS0.ne' hφ
  have h1 := congrArg (fun t => S ^ 2 * ((S ^ 2)⁻¹ * t)) (h ψ hψ)
  simp only [← setIntegral_sim (z := z) (O := O) hS0.ne', ← integral_const_mul] at h1
  convert h1 using 1
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [(e y).1, (e y).2, real_inner_smul_left, real_inner_smul_right,
      LinearIsometryEquiv.inner_map_map]
    ring
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [(e y).1]
    ring

include hS0 in
private theorem weakAdjoint_sim {f u : Plane → ℝ} {p : Plane → Plane}
    (h : IsWeakAdjointSol U η b θ f u p) :
    IsWeakAdjointSol ((fun y => z + S • O y) ⁻¹' U) (S * η) (fun y => O.symm (b (z + S • O y)))
      (S ^ 2 * θ) (fun y => S ^ 2 * f (z + S • O y)) (fun y => u (z + S • O y))
      (fun y => S • O.symm (p (z + S • O y))) := by
  intro φ hφ
  obtain ⟨ψ, hψ, e⟩ := exists_test hS0.ne' hφ
  have h1 := congrArg (fun t => S ^ 2 * ((S ^ 2)⁻¹ * t)) (h ψ hψ)
  simp only [← setIntegral_sim (z := z) (O := O) hS0.ne', ← integral_const_mul] at h1
  convert h1 using 1
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [(e y).1, (e y).2, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      LinearIsometryEquiv.inner_map_map]
    ring
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [(e y).1]
    ring

include hS0 hU in
private theorem killedSol_sim (hK : Killed.Solves.Stmt)
    (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict U)) (y : Plane) :
    killedSol U η b θ f (z + S • O y) =
      killedSol ((fun y => z + S • O y) ⁻¹' U) (S * η) (fun y => O.symm (b (z + S • O y)))
        (S ^ 2 * θ) (fun y => S ^ 2 * f (z + S • O y)) y := by
  have hc : Continuous fun y : Plane => z + S • O y := by fun_prop
  have hU' := hU.preimage hc
  obtain ⟨-, h0, hct, p, hp, he, -⟩ := hK U η θ b hU hθ hb hb1 f hf
  obtain ⟨-, h0', hct', p', -, -, hu⟩ := hK _ (S * η) (S ^ 2 * θ)
    (fun y => O.symm (b (z + S • O y))) hU' (mass_condition hS0 hθ)
    (measurable_sim O z S hb) (fun x => by simpa using hb1 _) _
    (memLp_sim (O := O) (z := z) hS0.ne' hf)
  by_cases hy : y ∈ (fun y => z + S • O y) ⁻¹' U
  · exact Measure.eqOn_open_of_ae_eq
      (hu _ _ (hp.comp_similarity O z hS0.ne') (weak_sim hS0 he)) hU'
      (hct.comp hc.continuousOn fun _ h => h) hct' hy
  · rw [h0' y hy, h0 _ hy]

include hS0 hU in
private theorem killedAdjoint_sim (hK : Killed.Adjoint.Stmt)
    (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict U)) (y : Plane) :
    killedAdjoint U η b θ f (z + S • O y) =
      killedAdjoint ((fun y => z + S • O y) ⁻¹' U) (S * η) (fun y => O.symm (b (z + S • O y)))
        (S ^ 2 * θ) (fun y => S ^ 2 * f (z + S • O y)) y := by
  have hc : Continuous fun y : Plane => z + S • O y := by fun_prop
  have hU' := hU.preimage hc
  obtain ⟨-, h0, hct, p, hp, he, -⟩ := hK U η θ b hU hθ hb hb1 f hf
  obtain ⟨-, h0', hct', p', -, -, hu⟩ := hK _ (S * η) (S ^ 2 * θ)
    (fun y => O.symm (b (z + S • O y))) hU' (mass_condition hS0 hθ)
    (measurable_sim O z S hb) (fun x => by simpa using hb1 _) _
    (memLp_sim (O := O) (z := z) hS0.ne' hf)
  by_cases hy : y ∈ (fun y => z + S • O y) ⁻¹' U
  · exact Measure.eqOn_open_of_ae_eq
      (hu _ _ (hp.comp_similarity O z hS0.ne') (weakAdjoint_sim hS0 he)) hU'
      (hct.comp hc.continuousOn fun _ h => h) hct' hy
  · rw [h0' y hy, h0 _ hy]

include hS0 hU in
private theorem killedGreen_sim (hK : Killed.Solves.Stmt)
    (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (x : Plane) : killedGreen U η b θ (z + S • O x) = ENNReal.ofReal (S ^ 2) •
      (killedGreen ((fun y => z + S • O y) ⁻¹' U) (S * η) (fun y => O.symm (b (z + S • O y)))
        (S ^ 2 * θ) x).map fun y => z + S • O y := by
  have hc : Continuous fun y : Plane => z + S • O y := by fun_prop
  refine measure_ext_bounded fun s hs hsb => ?_
  have hs' : MeasurableSet ((fun y => z + S • O y) ⁻¹' s) := hc.measurable hs
  have hf' := killedGreen_ne_top (η := S * η) hK (hU.preimage hc) (mass_condition hS0 hθ)
    (measurable_sim O z S hb) (fun x => by simpa using hb1 _)
    hs' (isBounded_preimage hS0.ne' hsb) x
  rw [Measure.smul_apply, Measure.map_apply hc.measurable hs, smul_eq_mul,
    ← ENNReal.toReal_eq_toReal_iff' (killedGreen_ne_top hK hU hθ hb hb1 hs hsb _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf'),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have h1 := killedSol_sim (η := η) (O := O) (z := z) hS0 hU hK hθ hb hb1
    (memLp_indicator_one hs hsb U) x
  rw [killedSol_indicator hs, killedSol, integral_const_mul] at h1
  exact h1.trans (congrArg (S ^ 2 * ·) (killedSol_indicator hs' x))

end KilledB

open KilledB

theorem Killed.Affine.proof_of (hK : Killed.Solves.Stmt) (hA : Killed.Adjoint.Stmt) :
    Killed.Affine.Stmt := by
  rintro U η θ S b _ O z hU hθ hS0 hb hb1 rfl
  refine ⟨killedGreen_sim hS0 hU hK hθ hb hb1, fun f y hf => ?_, fun r hr x => ?_⟩
  · rw [killedAdjoint_sim hS0 hU hA hθ hb hb1 hf y]
    simp only [killedAdjoint, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only []; ring)
  · have e : S ^ 2 * (r ^ 2)⁻¹ = ((r / S) ^ 2)⁻¹ := by field_simp
    rw [killedLaw, killedLaw, killedGreen_sim hS0 hU hK (Or.inl (by positivity)) hb hb1, e,
      Measure.map_smul _ (by fun_prop), smul_smul, ← ENNReal.ofReal_mul (by positivity), ← e,
      mul_comm (S ^ 2)]

end PlanarDrift
