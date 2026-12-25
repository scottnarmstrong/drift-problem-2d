module

public import PlanarDrift.Proofs.Bg.SpacesNew.Increment

/-! First part of the target `Bg.LipH10LayerLocal` (background for §13.3): if the translation
by `-h` takes the set `S` out of `U`, then the integral of `v²` over `S` is at most `|h|²` times the
energy in any set `L` which contains the part in `U` of the segments from `S` to `S - h`. First for
test functions, as in `IsTest.integral_increment_le`, then by density. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.LipH10LayerLocal

/-- The increment of a test function along a segment. -/
private theorem sq_increment_le {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ) (h x : Plane) :
    (φ (x - h) - φ x) ^ 2 ≤ ∫ s in Ioc (0 : ℝ) 1, (fderiv ℝ φ (x - s • h) h) ^ 2 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => φ (x - s • h))
      (-fderiv ℝ φ (x - s • h) h) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => x - s • h) (-h) s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_sub x
    have h2 := (hφ.differentiable (x - s • h)).hasFDerivAt.comp_hasDerivAt s h1
    rw [map_neg] at h2
    exact h2
  have hcs : Continuous fun s : ℝ => fderiv ℝ φ (x - s • h) h :=
    (hφ.continuous_fderiv_apply h).comp (by fun_prop)
  have h1 : ∫ s in (0 : ℝ)..1, -fderiv ℝ φ (x - s • h) h = φ (x - h) - φ x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hcs.neg.intervalIntegrable _ _)]
    simp
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one] at h1
  have hi1 : IntegrableOn (fun s : ℝ => fderiv ℝ φ (x - s • h) h) (Ioc 0 1) :=
    (hcs.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun s : ℝ => (fderiv ℝ φ (x - s • h) h) ^ 2) (Ioc 0 1) :=
    ((hcs.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  set m := ∫ s in Ioc (0 : ℝ) 1, fderiv ℝ φ (x - s • h) h with hm
  have h2 : ∫ s in Ioc (0 : ℝ) 1, (2 * m * fderiv ℝ φ (x - s • h) h - m ^ 2) ≤
      ∫ s in Ioc (0 : ℝ) 1, (fderiv ℝ φ (x - s • h) h) ^ 2 :=
    integral_mono ((hi1.const_mul _).sub (integrable_const _)) hi2 fun s => by
      dsimp only
      nlinarith [sq_nonneg (fderiv ℝ φ (x - s • h) h - m)]
  rw [integral_sub (hi1.const_mul _) (integrable_const _), integral_const_mul, ← hm] at h2
  rw [← h1, neg_sq]
  refine le_trans (le_of_eq ?_) h2
  simp
  ring

/-- The bound for a test function. -/
private theorem test_le {U S L : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ) {h : Plane}
    (hS : MeasurableSet S) (hL : MeasurableSet L) (h0 : ∀ y ∈ S, y - h ∉ U)
    (hseg : ∀ y ∈ S, ∀ s ∈ Ioc (0 : ℝ) 1, y - s • h ∈ U → y - s • h ∈ L) :
    ∫ y in S, φ y ^ 2 ≤ ‖h‖ ^ 2 * ∫ y in L, ‖∇ φ y‖ ^ 2 := by
  set G : Plane → ℝ := L.indicator fun y => (fderiv ℝ φ y h) ^ 2 with hG
  have hG0 : ∀ y, 0 ≤ G y := indicator_nonneg fun _ _ => sq_nonneg _
  have hdsq : Integrable fun x => (fderiv ℝ φ x h) ^ 2 :=
    (hφ.memLp_fderiv_apply h 2 volume).integrable_sq
  have hGi : Integrable G := hdsq.indicator hL
  have hGm : Measurable G := ((hφ.continuous_fderiv_apply h).pow 2).measurable.indicator hL
  have hprod : Integrable (fun q : Plane × ℝ => G (q.1 - q.2 • h))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine (integrable_prod_iff' (hGm.comp (by fun_prop)).aestronglyMeasurable).2
      ⟨Eventually.of_forall fun s => hGi.comp_sub_right (s • h), ?_⟩
    have e : ∀ s : ℝ, ∫ x, ‖G (x - s • h)‖ = ∫ x, ‖G x‖ :=
      fun s => integral_sub_right_eq_self (fun x => ‖G x‖) (s • h)
    exact (integrable_const (∫ x, ‖G x‖)).congr (Eventually.of_forall fun s => (e s).symm)
  have hpt : ∀ y ∈ S, φ y ^ 2 ≤ ∫ s in Ioc (0 : ℝ) 1, G (y - s • h) := fun y hy => by
    have h1 := sq_increment_le hφ h y
    rw [hφ.eq_zero_of_notMem (h0 y hy), zero_sub, neg_sq] at h1
    refine h1.trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_))
    by_cases hU : y - s • h ∈ U
    · simp [hG, hseg y hy s hs hU]
    · simp [hG, indicator, hφ.fderiv_eq_zero_of_notMem hU]
  calc ∫ y in S, φ y ^ 2
      ≤ ∫ y in S, ∫ s in Ioc (0 : ℝ) 1, G (y - s • h) :=
        setIntegral_mono_on (hφ.memLp 2 volume).integrable_sq.integrableOn
          hprod.integral_prod_left.integrableOn hS hpt
    _ ≤ ∫ y, ∫ s in Ioc (0 : ℝ) 1, G (y - s • h) :=
        setIntegral_le_integral hprod.integral_prod_left
          (ae_of_all _ fun _ => integral_nonneg fun _ => hG0 _)
    _ = ∫ s in Ioc (0 : ℝ) 1, ∫ y, G (y - s • h) := integral_integral_swap hprod
    _ = ∫ y, G y := by
        have e : ∀ s : ℝ, ∫ x, G (x - s • h) = ∫ x, G x :=
          fun s => integral_sub_right_eq_self G (s • h)
        simp [e]
    _ = ∫ y in L, (fderiv ℝ φ y h) ^ 2 := integral_indicator hL
    _ ≤ ∫ y in L, ‖h‖ ^ 2 * ‖∇ φ y‖ ^ 2 := by
        refine integral_mono hdsq.integrableOn
          (((hφ.memLp_gradient 2 volume).integrable_norm_pow two_ne_zero).const_mul _).integrableOn
          fun x => ?_
        have e : fderiv ℝ φ x h = ⟪∇ φ x, h⟫ := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
        dsimp only
        rw [e, ← mul_pow, ← sq_abs, mul_comm ‖h‖]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = _ := integral_const_mul _ _

/-- The bound for a function in `H¹₀(U)`. -/
theorem setIntegral_sq_le {U S L : Set Plane} {v : Plane → ℝ} {p : Plane → Plane}
    (hv : IsH10 U v p) {h : Plane} (hS : MeasurableSet S) (hL : MeasurableSet L) (hSU : S ⊆ U)
    (hLU : L ⊆ U) (h0 : ∀ y ∈ S, y - h ∉ U)
    (hseg : ∀ y ∈ S, ∀ s ∈ Ioc (0 : ℝ) 1, y - s • h ∈ U → y - s • h ∈ L) :
    ∫ y in S, v y ^ 2 ≤ ‖h‖ ^ 2 * ∫ y in L, ‖p y‖ ^ 2 := by
  obtain ⟨φ, hφ, h1, h2⟩ := hv.approx
  have mS := Measure.restrict_mono_set (volume : Measure Plane) hSU
  have mL := Measure.restrict_mono_set (volume : Measure Plane) hLU
  have l1 := Spaces.tendsto_integral_norm_sq (fun n => (hφ n).memLp 2 (volume.restrict S))
    (hv.memLp.mono_measure mS) (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ mS)
  have l2 := (Spaces.tendsto_integral_norm_sq
    (fun n => (hφ n).memLp_gradient 2 (volume.restrict L)) (hv.gradMemLp.mono_measure mL)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ mL)).const_mul (‖h‖ ^ 2)
  exact le_of_tendsto_of_tendsto' (by simpa using l1) l2 fun n => test_le (hφ n) hS hL h0 hseg

end PlanarDrift.LipH10LayerLocal
