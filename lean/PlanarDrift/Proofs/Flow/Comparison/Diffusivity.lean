module

public import PlanarDrift.Proofs.Flow.Comparison.Strength

/-! Proposition 7.13, the second value, §7.7: the running diffusivity and the modified one are
integrals over the cell `□_0`, whose integrands are close in the mean. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowComparison

open Norms

variable {a K : ℝ}

theorem abs_coord_le_one {x : Plane} (hx : x ∈ openSquare 0 1) (i : Fin 2) : |x i| ≤ 1 := by
  have := hx i
  simp only [PiLp.zero_apply, sub_zero] at this
  linarith

/-- The mean of a function is measurable in the drift and the point. -/
theorem measurable_resolventMean (hMe : Model.Measurable.Stmt.{0}) (ha : 0 ≤ a) (hK : 0 < K)
    {f : Plane → ℝ} (hf : Measurable f) :
    Measurable fun q : Drift × Plane => resolventMean a q.1 K f q.2 := by
  let κ : Kernel (Drift × Plane) Plane := ⟨_, measurable_resolventLaw hMe a hK⟩
  have : IsMarkovKernel κ :=
    ⟨fun q => (integrable_disp Resolvent.Law.proof ha hK q.1 q.2 0).1⟩
  exact ((hf.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ)).measurable

/-- The error of the second field, integrated over the cell. -/
@[expose] noncomputable def errSq (a K σ : ℝ) {ℓ : ℕ} (b : Drift) (s : LocalSpace ℓ) : ℝ :=
  ∫ x in openSquare 0 1,
    (resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - 4 * σ * K ^ 2 - s.fn x)

/-- The first moment of the error of a field of the first kind. -/
@[expose] noncomputable def errLin (a K : ℝ) {ℓ : ℕ} (i : Fin 2) (b : Drift) (w : LocalSpace ℓ) :
    ℝ :=
  ∫ x in openSquare 0 1, x i * (resolventMean a b K (fun y => y i) x - x i - w.fn x)

theorem enorm_errSq_le (a K σ : ℝ) {ℓ : ℕ} (b : Drift) (s : LocalSpace ℓ) :
    ‖errSq a K σ b s‖ₑ ≤ ∫⁻ x in openSquare 0 1,
      ‖resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - 4 * σ * K ^ 2 - s.fn x‖ₑ :=
  enorm_integral_le_lintegral_enorm _

theorem enorm_errLin_le (a K : ℝ) {ℓ : ℕ} (i : Fin 2) (b : Drift) (w : LocalSpace ℓ) :
    ‖errLin a K i b w‖ₑ ≤ ∫⁻ x in openSquare 0 1,
      ‖resolventMean a b K (fun y => y i) x - x i - w.fn x‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans
    (setLIntegral_mono' (isOpen_openSquare 0 1).measurableSet fun x hx => ?_)
  rw [enorm_mul]
  refine mul_le_of_le_one_left' ?_
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_one.2 (abs_coord_le_one hx i)

/-- The integrand of the diffusivity minus the modified one, for one drift. -/
theorem integrand_eq (ha : 0 ≤ a) (hK : 0 < K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : Drift) (σ : ℝ)
    (s : LocalSpace ℓ) (w : Fin 2 → LocalSpace ℓ) :
    (∫ x in openSquare 0 1, (resolventMean a b K (fun y => ‖y‖ ^ 2) x -
        2 * ∑ i, x i * resolventMean a b K (fun y => y i) x + ‖x‖ ^ 2)) - 4 * σ * K ^ 2 -
      (s.mean - 2 * ∑ i, (w i).moment i) =
    errSq a K σ b s - 2 * ∑ i, errLin a K i b (w i) ∧
    errSq a K σ b s = (∫ x in openSquare 0 1,
      (resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - 4 * σ * K ^ 2)) - s.mean ∧
    ∀ i, errLin a K i b (w i) = (∫ x in openSquare 0 1,
      x i * (resolventMean a b K (fun y => y i) x - x i)) - (w i).moment i := by
  have := isProbability_cell 0
  have hS := (isOpen_openSquare 0 1).measurableSet
  have hc : ∀ i : Fin 2, Continuous fun x : Plane => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hP := fun i => (continuous_coord_mean ha hK b i).2
  have hQ := (continuous_mean ha hK b (f := fun y => ‖y‖ ^ 2) (by fun_prop)
    fun x => by rw [abs_of_nonneg (by positivity)]; linarith).2
  set F : Plane → ℝ := fun x =>
    resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - 4 * σ * K ^ 2 - s.fn x with hF
  set G : Fin 2 → Plane → ℝ := fun i x =>
    resolventMean a b K (fun y => y i) x - x i - (w i).fn x with hG
  have iF : IntegrableOn F (openSquare 0 1) :=
    (integrableOn_cell ((hQ.sub (by fun_prop)).sub continuous_const)).sub (integrableOn_fn hℓ s)
  have iG : ∀ i, IntegrableOn (G i) (openSquare 0 1) := fun i =>
    (integrableOn_cell ((hP i).sub (hc i))).sub (integrableOn_fn hℓ (w i))
  have mul : ∀ i (f : Plane → ℝ), IntegrableOn f (openSquare 0 1) →
      IntegrableOn (fun x => x i * f x) (openSquare 0 1) := fun i f hf =>
    hf.bdd_mul (c := 1) (hc i).aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun x hx => abs_coord_le_one hx i)
  have is := integrableOn_fn hℓ s
  have iw := fun i => mul i _ (integrableOn_fn hℓ (w i))
  have iF0 : IntegrableOn (fun x =>
      resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - 4 * σ * K ^ 2) (openSquare 0 1) :=
    integrableOn_cell ((hQ.sub (by fun_prop)).sub continuous_const)
  have iG0 : ∀ i, IntegrableOn (fun x : Plane =>
      x i * (resolventMean a b K (fun y => y i) x - x i)) (openSquare 0 1) := fun i =>
    integrableOn_cell ((hc i).mul ((hP i).sub (hc i)))
  refine ⟨?_, integral_sub iF0 is, fun i => ?_⟩
  · change _ = (∫ x in openSquare 0 1, F x) - 2 * ∑ i, ∫ x in openSquare 0 1, x i * G i x
    have e1 : 4 * σ * K ^ 2 = ∫ _x in openSquare (0 : Plane) 1, 4 * σ * K ^ 2 := by simp
    have iA : IntegrableOn (fun x => resolventMean a b K (fun y => ‖y‖ ^ 2) x -
        2 * ∑ i, x i * resolventMean a b K (fun y => y i) x + ‖x‖ ^ 2) (openSquare 0 1) :=
      integrableOn_cell ((hQ.sub (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (hc i).mul (hP i)))).add (by fun_prop))
    set A : Plane → ℝ := fun x => resolventMean a b K (fun y => ‖y‖ ^ 2) x -
      2 * ∑ i, x i * resolventMean a b K (fun y => y i) x + ‖x‖ ^ 2 with hA
    have ic : IntegrableOn (fun _ : Plane => 4 * σ * K ^ 2) (openSquare 0 1) := integrable_const _
    have iW : IntegrableOn (fun x : Plane => 2 * (x 0 * (w 0).fn x + x 1 * (w 1).fn x))
      (openSquare 0 1) := ((iw 0).add (iw 1)).const_mul 2
    have iH : IntegrableOn (fun x : Plane => 2 * (x 0 * G 0 x + x 1 * G 1 x))
      (openSquare 0 1) := ((mul 0 _ (iG 0)).add (mul 1 _ (iG 1))).const_mul 2
    have t1 : ∫ x in openSquare 0 1, (A x - 4 * σ * K ^ 2 -
        (s.fn x - 2 * (x 0 * (w 0).fn x + x 1 * (w 1).fn x))) =
        (∫ x in openSquare 0 1, A x) - 4 * σ * K ^ 2 - ((∫ x in openSquare 0 1, s.fn x) -
          2 * ((∫ x in openSquare 0 1, x 0 * (w 0).fn x) +
            ∫ x in openSquare 0 1, x 1 * (w 1).fn x)) := by
      have r1 := integral_sub (iA.sub ic) (is.sub iW)
      have r2 := integral_sub iA ic
      have r3 := integral_sub is iW
      have r4 := integral_add (iw 0) (iw 1)
      simp only [Pi.sub_apply] at r1
      rw [r1, r2, r3, ← e1, integral_const_mul, r4]
    have t2 : ∫ x in openSquare 0 1, (F x - 2 * (x 0 * G 0 x + x 1 * G 1 x)) =
        (∫ x in openSquare 0 1, F x) - 2 * ((∫ x in openSquare 0 1, x 0 * G 0 x) +
          ∫ x in openSquare 0 1, x 1 * G 1 x) := by
      have r3 := integral_sub iF iH
      have r4 := integral_add (mul 0 _ (iG 0)) (mul 1 _ (iG 1))
      rw [r3, integral_const_mul, r4]
    simp only [LocalSpace.mean, LocalSpace.moment, Fin.sum_univ_two (f := fun i => ∫ x in
      openSquare 0 1, x i * (w i).fn x), Fin.sum_univ_two (f := fun i => ∫ x in
      openSquare 0 1, x i * G i x)]
    rw [← t1, ← t2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [hA, hF, hG, Fin.sum_univ_two, h2]
    ring
  · rw [errLin, LocalSpace.moment, ← integral_sub (iG0 i) (iw i)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only; ring

/-- The second value of Proposition 7.13, §7.7. -/
theorem abs_diffusivity_sub_le (hMe : Model.Measurable.Stmt.{0}) (hFO : Flow.Observables.Stmt)
    {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q) (ha : 0 ≤ a)
    (hK : 1 ≤ K) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {σ ε m : ℝ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} (hε : 0 < ε)
    (h1 : ∀ i : Fin 2, ∫⁻ b : Drift, (∫⁻ x in openSquare 0 1,
      ‖resolventMean a b K (fun y => y i) x - x i - (linearField K R D i b 0).fn x‖ₑ ^ 2) ∂μ ≤
        ENNReal.ofReal (ε ^ 2))
    (h2 : ∫⁻ b : Drift, (∫⁻ x in openSquare 0 1,
      ‖resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - 4 * σ * K ^ 2 -
        (squareField K R D b 0).fn x‖ₑ ^ 2) ∂μ ≤ ENNReal.ofReal (ε ^ 2))
    (h3 : ∀ i : Fin 2, StronglyMeasurable (fun b => linearField K R D i b 0) ∧
      StronglyMeasurable (fun b => squareField K R D b 0) ∧
      ∀ b, ‖linearField K R D i b 0‖ ≤ m ∧ ‖squareField K R D b 0‖ ≤ m) :
    |runningDiffusivity μ a K - modifiedDiffusivity μ σ K R D| ≤ 3 * ε := by
  have hK0 : 0 < K := by linarith
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  obtain ⟨-, -, o3, o4⟩ := hFO μ Q hμ a K ha hK0
  obtain ⟨I, hI, hIb⟩ := exists_functional hℓ (f := fun _ => 1) measurable_const
    fun _ _ => by simp
  have hI' : ∀ w : LocalSpace (ℓ : ℝ), I w = w.mean := fun w => by simp [hI, LocalSpace.mean]
  choose J hJ hJb using fun i : Fin 2 => exists_functional hℓ (f := fun x : Plane => x i)
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable fun x hx => abs_coord_le_one hx i
  have int : ∀ (I : LocalSpace (ℓ : ℝ) →L[ℝ] ℝ) (w : Drift → LocalSpace (ℓ : ℝ)),
      StronglyMeasurable w → (∀ b, ‖w b‖ ≤ m) → Integrable (fun b => I (w b)) μ :=
    fun I w hw hb =>
      I.integrable_comp (Integrable.of_bound hw.aestronglyMeasurable m (.of_forall hb))
  set G : Drift → ℝ := fun b => ∫ x in openSquare 0 1,
    (resolventMean a b K (fun y => ‖y‖ ^ 2) x -
      2 * ∑ i, x i * resolventMean a b K (fun y => y i) x + ‖x‖ ^ 2) with hG
  set H : Drift → ℝ := fun b => (squareField K R D b 0).mean -
    2 * ∑ i, (linearField K R D i b 0).moment i with hH
  have iH : Integrable H μ := by
    have e : H = fun b => I (squareField K R D b 0) - 2 * ∑ i, J i (linearField K R D i b 0) := by
      ext1 b; simp only [hH, hI', hJ, LocalSpace.moment]
    rw [e]
    exact (int I _ (h3 0).2.1 fun b => ((h3 0).2.2 b).2).sub
      ((integrable_finsetSum _ fun i _ => int (J i) _ (h3 i).1
        fun b => ((h3 i).2.2 b).1).const_mul 2)
  have e1 : runningDiffusivity μ a K - modifiedDiffusivity μ σ K R D =
      (4 * K ^ 2)⁻¹ * ∫ b, (G b - 4 * σ * K ^ 2 - H b) ∂μ := by
    have r1 := integral_sub (o3.sub (integrable_const (4 * σ * K ^ 2))) iH
    have r2 := integral_sub o3 (integrable_const (4 * σ * K ^ 2))
    simp only [Pi.sub_apply] at r1
    rw [r1, r2, integral_const, probReal_univ, one_smul, modifiedDiffusivity, ← o4]
    field_simp
    ring
  -- the three errors
  set Es : Drift → ℝ := fun b => errSq a K σ b (squareField K R D b 0) with hEs
  set El : Fin 2 → Drift → ℝ := fun i b => errLin a K i b (linearField K R D i b 0) with hEl
  have key := fun b : Drift => integrand_eq ha hK0 hℓ b σ (squareField K R D b 0)
    fun i => linearField K R D i b 0
  have hc : ∀ i : Fin 2, Measurable fun x : Plane => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have m1 : AEStronglyMeasurable Es μ := by
    have e : Es = fun b : Drift => (∫ x in openSquare 0 1, (resolventMean a b K
        (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - 4 * σ * K ^ 2)) - I (squareField K R D b 0) := by
      ext1 b; rw [hI']; exact (key b).2.1
    have h4 : Measurable fun q : Drift × Plane =>
        resolventMean a q.1 K (fun y => ‖y‖ ^ 2) q.2 - ‖q.2‖ ^ 2 - 4 * σ * K ^ 2 :=
      ((measurable_resolventMean hMe ha hK0 (by fun_prop)).sub (by fun_prop)).sub_const _
    rw [e]
    exact (h4.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (openSquare 0 1))).aestronglyMeasurable.sub
        (I.continuous.comp_stronglyMeasurable (h3 0).2.1).aestronglyMeasurable
  have m2 : ∀ i, AEStronglyMeasurable (El i) μ := fun i => by
    have e : El i = fun b : Drift => (∫ x in openSquare 0 1,
        x i * (resolventMean a b K (fun y => y i) x - x i)) - J i (linearField K R D i b 0) := by
      ext1 b; rw [hJ]; exact (key b).2.2 i
    have h4 : Measurable fun q : Drift × Plane =>
        q.2 i * (resolventMean a q.1 K (fun y => y i) q.2 - q.2 i) :=
      ((hc i).comp measurable_snd).mul
        ((measurable_resolventMean hMe ha hK0 (hc i)).sub ((hc i).comp measurable_snd))
    rw [e]
    exact (h4.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (openSquare 0 1))).aestronglyMeasurable.sub
        ((J i).continuous.comp_stronglyMeasurable (h3 i).1).aestronglyMeasurable
  have n1 : ∫⁻ b, ‖Es b‖ₑ ∂μ ≤ ENNReal.ofReal (2 * ε) :=
    (lintegral_mono fun b => enorm_errSq_le a K σ b _).trans (lintegral_abs_le hε h2)
  have n2 : ∀ i, ∫⁻ b, ‖El i b‖ₑ ∂μ ≤ ENNReal.ofReal (2 * ε) := fun i =>
    (lintegral_mono fun b => enorm_errLin_le a K i b _).trans (lintegral_abs_le hε (h1 i))
  have i1 : Integrable Es μ := ⟨m1, n1.trans_lt ENNReal.ofReal_lt_top⟩
  have i2 : ∀ i, Integrable (El i) μ := fun i => ⟨m2 i, (n2 i).trans_lt ENNReal.ofReal_lt_top⟩
  have b0 : ∀ f : Drift → ℝ, ∫⁻ b, ‖f b‖ₑ ∂μ ≤ ENNReal.ofReal (2 * ε) → |∫ b, f b ∂μ| ≤ 2 * ε :=
    fun f hf => by
      have h4 := (enorm_integral_le_lintegral_enorm f).trans hf
      rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have e2 : ∫ b, (G b - 4 * σ * K ^ 2 - H b) ∂μ =
      (∫ b, Es b ∂μ) - 2 * ((∫ b, El 0 b ∂μ) + ∫ b, El 1 b ∂μ) := by
    have k1 := integral_add (i2 0) (i2 1)
    have k2 := integral_sub i1 (((i2 0).add (i2 1)).const_mul 2)
    simp only [Pi.add_apply] at k2
    rw [← k1, ← integral_const_mul, ← k2]
    refine integral_congr_ae (.of_forall fun b => ?_)
    have h4 := (key b).1
    rw [Fin.sum_univ_two (f := fun i => errLin a K i b (linearField K R D i b 0))] at h4
    exact h4
  have h5 := abs_le.1 (b0 _ n1)
  have h6 := abs_le.1 (b0 _ (n2 0))
  have h7 := abs_le.1 (b0 _ (n2 1))
  have h8 : |∫ b, (G b - 4 * σ * K ^ 2 - H b) ∂μ| ≤ 10 * ε := by
    rw [e2, abs_le]; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]
  rw [e1, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ (4 : ℝ)⁻¹ * (10 * ε) := by
        gcongr
        linarith
    _ ≤ 3 * ε := by linarith

end PlanarDrift.FlowComparison

end
