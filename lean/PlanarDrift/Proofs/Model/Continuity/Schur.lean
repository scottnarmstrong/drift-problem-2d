module

public import PlanarDrift.Statements.Model.Killed
import PlanarDrift.Proofs.Model.Continuity.Mean
import PlanarDrift.Proofs.Model.SetupResolvent
import PlanarDrift.Proofs.Bg.SpacesNew.Shift

/-! The bound of `(θ+𝓛)⁻¹` in an open set `U` as an operator in `L²(U)`, uniform in the drift
(`u.model.killed.exist`, `u.model.cont`). If `θ > 0`, the kernel has an integrable majorant
(`Resolvent.Kernel`), and the test of Schur applies, also for sets which are not bounded. If `U` is
bounded, it is `Killed.Kernel`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.ModelCont

/-- The test of Schur in `L²`. -/
theorem schur {k : Plane → Plane → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {M : ℝ≥0∞}
    (h1 : ∀ x, ∫⁻ y, k x y ≤ M) (h2 : ∀ y, ∫⁻ x, k x y ≤ M) {g : Plane → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ x, (∫⁻ y, k x y * g y) ^ 2 ≤ M ^ 2 * ∫⁻ y, g y ^ 2 := by
  have hk1 (x : Plane) : Measurable (k x) := hk.of_uncurry_left
  have key (x : Plane) : (∫⁻ y, k x y * g y) ^ 2 ≤ M * ∫⁻ y, k x y * g y ^ 2 := by
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.withDensity (k x))
      (Real.HolderConjugate.two_two) (f := fun _ => 1) (g := g) aemeasurable_const hg.aemeasurable
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, one_mul,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h3
    rw [lintegral_withDensity_eq_lintegral_mul _ (hk1 x) hg,
      lintegral_withDensity_eq_lintegral_mul _ (hk1 x) (hg.pow_const _)] at h3
    simp only [Pi.mul_apply, ENNReal.rpow_two] at h3
    calc _ ≤ ((∫⁻ y, k x y) ^ (1 / 2 : ℝ) * (∫⁻ y, k x y * g y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
          gcongr
      _ = (∫⁻ y, k x y) * ∫⁻ y, k x y * g y ^ 2 := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
      _ ≤ _ := by gcongr; exact h1 x
  calc _ ≤ ∫⁻ x, M * ∫⁻ y, k x y * g y ^ 2 := lintegral_mono key
    _ = M * ∫⁻ x, ∫⁻ y, k x y * g y ^ 2 := by
        refine lintegral_const_mul _
          (Measurable.lintegral_prod_right' (f := fun q : Plane × Plane =>
          k q.1 q.2 * g q.2 ^ 2) ?_)
        exact Measurable.mul hk ((hg.comp measurable_snd).pow_const 2)
    _ = M * ∫⁻ y, ∫⁻ x, k x y * g y ^ 2 := by
        rw [lintegral_lintegral_swap]
        exact (Measurable.mul hk ((hg.comp measurable_snd).pow_const 2)).aemeasurable
    _ = M * ∫⁻ y, (∫⁻ x, k x y) * g y ^ 2 := by
        congr 1
        exact lintegral_congr fun y => lintegral_mul_const _ hk.of_uncurry_right
    _ ≤ M * ∫⁻ y, M * g y ^ 2 := by gcongr with y; exact h2 y
    _ = _ := by rw [lintegral_const_mul _ (hg.pow_const 2)]; ring

private theorem bound_of_pos (hR : Resolvent.Kernel.Stmt) (U : Set Plane) (η : ℝ) {θ : ℝ}
    (hθ : 0 < θ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ b : Plane → Plane, Measurable b → (∀ x, ‖b x‖ ≤ 1) →
      ∀ f : Plane → ℝ, Measurable f →
        AEStronglyMeasurable (killedSol U η b θ f) (volume.restrict U) →
        eLpNorm (killedSol U η b θ f) 2 (volume.restrict U) ≤ C * eLpNorm f 2 volume := by
  have hr : 0 < (√θ)⁻¹ := by positivity
  have e : ((√θ)⁻¹ ^ 2)⁻¹ = θ := by rw [inv_pow, inv_inv, Real.sq_sqrt hθ.le]
  obtain ⟨K, k1, ⟨k2, k3⟩, k4⟩ := exists_majorant hR η hr
  rw [e] at k4
  have hf0 : ∫⁻ z, ENNReal.ofReal (K z) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal k1 (.of_forall k3)]
    exact ENNReal.ofReal_ne_top
  refine ⟨_, hf0, fun b hb hb1 f hf hm => ?_⟩
  have hk : Measurable (Function.uncurry fun x y : Plane => ENNReal.ofReal (K (x - y))) := by
    unfold Function.uncurry; fun_prop
  have h1 := schur hk (M := ∫⁻ z, ENNReal.ofReal (K z))
    (fun x => (lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (K z)) x).le)
    (fun y => (lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (K z)) y).le)
    (g := fun y => ‖f y‖ₑ) hf.enorm
  have hpt (x : Plane) : ‖killedSol U η b θ f x‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (K (x - y)) * ‖f y‖ₑ := by
    have hg : Measurable (greenDensity η b θ x) := (k4 b hb hb1).1.of_uncurry_left
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine (lintegral_mono' (withDensity_mono (.of_forall fun y =>
      killedDensity_le_greenDensity hθ U x y)) le_rfl).trans ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ hg hf.enorm]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.ae_ne volume x] with y hy
    exact mul_le_mul_left ((k4 b hb hb1).2 x y hy.symm) _
  refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 ?_
  beta_reduce
  rw [mul_pow, Spaces.eLpNorm_two_sq hm, Spaces.eLpNorm_two_sq hf.aestronglyMeasurable]
  refine le_trans ?_ h1
  exact (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x => by gcongr; exact hpt x)

private theorem bound_of_bounded (hK : Killed.Kernel.Stmt) {U : Set Plane} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (η : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ b : Plane → Plane, Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ f : Plane → ℝ,
        MemLp f 2 (volume.restrict U) →
        AEStronglyMeasurable (killedSol U η b θ f) (volume.restrict U) →
        eLpNorm (killedSol U η b θ f) 2 (volume.restrict U) ≤
          C * eLpNorm f 2 (volume.restrict U) := by
  obtain ⟨D, hD, hUD⟩ := hUb.subset_ball_lt 0 (0 : Plane)
  obtain ⟨C, H⟩ := hK (|η| * D)
  refine ⟨ENNReal.ofReal (C * D) * volume U ^ (2 : ℝ≥0∞).toReal⁻¹, ?_, fun b hb hb1 f hf hm => ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hUb.measure_lt_top.ne)
  · have h1 := ((H U 0 D η θ b hU hUD hD le_rfl hθ hb hb1).2.2.2 f hf _ (Or.inl rfl)).1
    have h2 := eLpNorm_le_of_ae_enorm_bound (p := 2) hm
      (C := ENNReal.ofReal (C * D) * eLpNorm f 2 (volume.restrict U))
      (.of_forall fun x => by rw [Real.enorm_eq_ofReal_abs]; exact h1 x)
    refine h2.trans_eq ?_
    rw [Measure.restrict_apply_univ, smul_eq_mul]
    ring

/-- `(θ+𝓛)⁻¹` is bounded in `L²(U)`, uniformly in the drift. -/
theorem exists_killedSol_bound (hS : Killed.Solves.Stmt) (hK : Killed.Kernel.Stmt)
    (hR : Resolvent.Kernel.Stmt) {U : Set Plane} (hU : IsOpen U) (η : ℝ) {θ : ℝ}
    (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ b : Plane → Plane, Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ f : Plane → ℝ,
        MemLp f 2 (volume.restrict U) → eLpNorm (killedSol U η b θ f) 2 (volume.restrict U) ≤
          C * eLpNorm f 2 (volume.restrict U) := by
  rcases hθ with hθ | ⟨hθ, hUb⟩
  · obtain ⟨C, hC, H⟩ := bound_of_pos hR U η hθ
    refine ⟨C, hC, fun b hb hb1 f hf => ?_⟩
    set f' : Plane → ℝ := U.indicator (hf.aestronglyMeasurable.mk f) with hf'
    have hf'm : Measurable f' :=
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator hU.measurableSet
    have hff : f =ᵐ[volume.restrict U] f' := by
      filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, ae_restrict_mem hU.measurableSet]
        with x hx hxU
      rw [hx, hf', indicator_of_mem hxU]
    have hf'2 : MemLp f' 2 (volume.restrict U) := hf.ae_eq hff
    obtain ⟨-, -, -, p, h1, h2, -⟩ := hS U η θ b hU (Or.inl hθ) hb hb1 f hf
    obtain ⟨-, -, -, p', h1', -, h3⟩ := hS U η θ b hU (Or.inl hθ) hb hb1 f' hf'2
    have h4 := h3 _ p h1 fun φ hφ => by
      rw [h2 φ hφ]
      exact integral_congr_ae (hff.mono fun x hx => by simp only [hx])
    rw [eLpNorm_congr_ae h4, eLpNorm_congr_ae hff]
    refine (H b hb hb1 f' hf'm h1'.memLp.aestronglyMeasurable).trans_eq ?_
    congr 1
    rw [hf', eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [indicator_of_mem hx]
  · obtain ⟨C, hC, H⟩ := bound_of_bounded hK hU hUb η hθ
    refine ⟨C, hC, fun b hb hb1 f hf => H b hb hb1 f hf ?_⟩
    obtain ⟨-, -, -, p, h1, -⟩ := hS U η θ b hU (Or.inr ⟨hθ, hUb⟩) hb hb1 f hf
    exact h1.memLp.aestronglyMeasurable

end PlanarDrift.ModelCont
