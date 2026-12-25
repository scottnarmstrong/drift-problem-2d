module

public import PlanarDrift.Statements.Bg.Spaces
public import PlanarDrift.Proofs.Bg.Spaces.Basic

/-! Target `Bg.H10Increment`, node `b.h1`: the increments of a function in `H¹₀`, extended by zero.
For a test function by the fundamental theorem of calculus, the inequality of Cauchy and Schwarz and
Fubini's theorem; then by density. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift

open Spaces

/-- The increments of a test function in `L²`. -/
theorem IsTest.integral_increment_le {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ)
    (h : Plane) : ∫ x, (φ (x - h) - φ x) ^ 2 ≤ ‖h‖ ^ 2 * ∫ x, ‖∇ φ x‖ ^ 2 := by
  have hgc : Continuous fun q : Plane × ℝ => fderiv ℝ φ (q.1 - q.2 • h) h :=
    (hφ.continuous_fderiv_apply h).comp (by fun_prop)
  have hd : ∀ (x : Plane) (s : ℝ), HasDerivAt (fun s : ℝ => φ (x - s • h))
      (-fderiv ℝ φ (x - s • h) h) s := fun x s => by
    have h1 : HasDerivAt (fun s : ℝ => x - s • h) (-h) s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_sub x
    have h2 := (hφ.differentiable (x - s • h)).hasFDerivAt.comp_hasDerivAt s h1
    rw [map_neg] at h2
    exact h2
  have hpt : ∀ x, (φ (x - h) - φ x) ^ 2 ≤
      ∫ s in Ioc (0 : ℝ) 1, (fderiv ℝ φ (x - s • h) h) ^ 2 := fun x => by
    have hcs : Continuous fun s : ℝ => fderiv ℝ φ (x - s • h) h :=
      hgc.comp (by fun_prop : Continuous fun s : ℝ => (x, s))
    have h1 : ∫ s in (0 : ℝ)..1, -fderiv ℝ φ (x - s • h) h = φ (x - h) - φ x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd x s)
        (hcs.neg.intervalIntegrable _ _)]
      simp
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one] at h1
    have hi1 : IntegrableOn (fun s : ℝ => fderiv ℝ φ (x - s • h) h) (Ioc 0 1) :=
      (hcs.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun s : ℝ => (fderiv ℝ φ (x - s • h) h) ^ 2) (Ioc 0 1) :=
      ((hcs.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    set m := ∫ s in Ioc (0 : ℝ) 1, fderiv ℝ φ (x - s • h) h with hm
    have h2 : 0 ≤ ∫ s in Ioc (0 : ℝ) 1, (fderiv ℝ φ (x - s • h) h - m) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have h3 : ∫ s in Ioc (0 : ℝ) 1, (fderiv ℝ φ (x - s • h) h - m) ^ 2 =
        (∫ s in Ioc (0 : ℝ) 1, (fderiv ℝ φ (x - s • h) h) ^ 2) - m ^ 2 := by
      have e : ∀ s : ℝ, (fderiv ℝ φ (x - s • h) h - m) ^ 2 =
          (fderiv ℝ φ (x - s • h) h) ^ 2 - (2 * m * fderiv ℝ φ (x - s • h) h - m ^ 2) :=
        fun s => by ring
      have hi3 : IntegrableOn (fun s : ℝ => 2 * m * fderiv ℝ φ (x - s • h) h) (Ioc 0 1) :=
        hi1.const_mul _
      have hi4 : IntegrableOn (fun s : ℝ => 2 * m * fderiv ℝ φ (x - s • h) h - m ^ 2) (Ioc 0 1) :=
        hi3.sub (integrable_const _)
      simp only [e]
      rw [integral_sub hi2 hi4, integral_sub hi3 (integrable_const _), integral_const_mul, ← hm]
      simp
      ring
    rw [← h1, neg_sq]
    linarith
  have hsq : Integrable fun x => ‖∇ φ x‖ ^ 2 :=
    (hφ.memLp_gradient 2 volume).integrable_norm_pow two_ne_zero
  have hdsq : Integrable fun x => (fderiv ℝ φ x h) ^ 2 :=
    (hφ.memLp_fderiv_apply h 2 volume).integrable_sq
  have hprod : Integrable (fun q : Plane × ℝ => (fderiv ℝ φ (q.1 - q.2 • h) h) ^ 2)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine (integrable_prod_iff' (hgc.pow 2).aestronglyMeasurable).2
      ⟨Eventually.of_forall fun s => hdsq.comp_sub_right (s • h), ?_⟩
    have e : ∀ s : ℝ, ∫ x, ‖(fderiv ℝ φ (x - s • h) h) ^ 2‖ = ∫ x, ‖(fderiv ℝ φ x h) ^ 2‖ :=
      fun s => integral_sub_right_eq_self (fun x => ‖(fderiv ℝ φ x h) ^ 2‖) (s • h)
    exact (integrable_const (∫ x, ‖(fderiv ℝ φ x h) ^ 2‖)).congr
      (Eventually.of_forall fun s => (e s).symm)
  calc ∫ x, (φ (x - h) - φ x) ^ 2
      ≤ ∫ x, ∫ s in Ioc (0 : ℝ) 1, (fderiv ℝ φ (x - s • h) h) ^ 2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          hprod.integral_prod_left (Eventually.of_forall hpt)
    _ = ∫ s in Ioc (0 : ℝ) 1, ∫ x, (fderiv ℝ φ (x - s • h) h) ^ 2 :=
        integral_integral_swap hprod
    _ = ∫ x, (fderiv ℝ φ x h) ^ 2 := by
        have e : ∀ s : ℝ, ∫ x, (fderiv ℝ φ (x - s • h) h) ^ 2 = ∫ x, (fderiv ℝ φ x h) ^ 2 :=
          fun s => integral_sub_right_eq_self (fun x => (fderiv ℝ φ x h) ^ 2) (s • h)
        simp [e]
    _ ≤ ∫ x, ‖h‖ ^ 2 * ‖∇ φ x‖ ^ 2 := by
        refine integral_mono hdsq (hsq.const_mul _) fun x => ?_
        have e : fderiv ℝ φ x h = ⟪∇ φ x, h⟫ := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
        change (fderiv ℝ φ x h) ^ 2 ≤ _
        rw [e, ← mul_pow, ← sq_abs, mul_comm ‖h‖]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = _ := integral_const_mul _ _

/-- The integral of the square of the norm is continuous in `L²`. -/
theorem Spaces.tendsto_integral_norm_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f : ℕ → α → E} {f₀ : α → E}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖f₀ x‖ ^ 2 ∂μ)) := by
  have h1 : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hf₀.toLp f₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).2 h
  simpa only [norm_toLp_sq] using h1.norm.pow 2

theorem Bg.H10Increment.proof : Bg.H10Increment.Stmt := by
  intro U hU w r hw h
  obtain ⟨φ, hφ, h1, h2⟩ := hw.approx
  have hUm := hU.measurableSet
  have hwi : MemLp (U.indicator w) 2 volume := (memLp_indicator_iff_restrict hUm).2 hw.memLp
  have hφm : ∀ n, MemLp (φ n) 2 (volume : Measure Plane) := fun n => (hφ n).memLp 2 _
  have mp : MeasurePreserving (fun x : Plane => x - h) volume volume :=
    measurePreserving_sub_right volume h
  have c1 : Tendsto (fun n => eLpNorm (fun x => φ n x - U.indicator w x) 2 volume) atTop
      (𝓝 0) := by
    refine h1.congr fun n => ?_
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hUm]
    congr 1
    funext x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, (hφ n).eq_zero_of_notMem hx]
  have c2 : Tendsto (fun n => eLpNorm (fun x => φ n (x - h) - U.indicator w (x - h)) 2 volume)
      atTop (𝓝 0) :=
    c1.congr fun n =>
      (eLpNorm_comp_measurePreserving ((hφm n).sub hwi).aestronglyMeasurable mp).symm
  have c3 : Tendsto (fun n => eLpNorm (fun x => (φ n (x - h) - φ n x) -
      (U.indicator w (x - h) - U.indicator w x)) 2 volume) atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_add one_le_two c2 (tendsto_eLpNorm_const_smul (-1) c1)).congr
      fun n => ?_
    congr 1
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have l1 := tendsto_integral_norm_sq
    (fun n => ((hφm n).comp_measurePreserving mp).sub (hφm n))
    ((hwi.comp_measurePreserving mp).sub hwi) c3
  have l2 := (tendsto_integral_norm_sq (fun n => (hφ n).memLp_gradient 2 _) hw.gradMemLp
    h2).const_mul (‖h‖ ^ 2)
  refine le_of_tendsto_of_tendsto' (by simpa using l1) l2 fun n => ?_
  have e : ∫ x in U, ‖∇ (φ n) x‖ ^ 2 = ∫ x, ‖∇ (φ n) x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [(hφ n).gradient_eq_zero_of_notMem hx]
  rw [e]
  exact (hφ n).integral_increment_le h

end PlanarDrift
