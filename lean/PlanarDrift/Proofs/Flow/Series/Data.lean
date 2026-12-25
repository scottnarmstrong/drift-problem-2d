module

public import PlanarDrift.Defs.FlowChain
public import PlanarDrift.Proofs.Bg.Triadic.CellMean

/-! For `Flow.Modified.Stmt`: the norms of the data of the coordinates and of `|x|²`, and the mean
of a datum over the unit cell as a bounded functional, with powers of the side as constants. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowSeries

variable {l : ℝ}

theorem norm_ofContDiff_le (hl : 0 < l) {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h1 : ∀ x ∈ openSquare 0 l, |f x| ≤ a)
    (h2 : ∀ x ∈ openSquare 0 l, ‖∇ f x‖ ≤ c) : ‖LocalSpace.ofContDiff l f hf‖ ≤ a + l * c := by
  have hprob := Triadic.isProbabilityMeasure_squareMeasure 0 hl
  have hH := LocalSpace.isH1_of_contDiff hf 0 l
  have bd {E : Type} [NormedAddCommGroup E] (f : Plane → E) (B : ℝ)
      (hf : Continuous f) (h : ∀ x ∈ openSquare 0 l, ‖f x‖ ≤ B) :
      avgNorm 2 0 l f ≤ ENNReal.ofReal B := by
    have h1 : ∀ᵐ x ∂squareMeasure 0 l, ‖f x‖ ≤ B := by
      refine Measure.ae_smul_measure ?_ _
      exact (ae_restrict_iff' (LocalSpace.isOpen_square 0 l).measurableSet).2 (.of_forall h)
    refine (eLpNorm_le_of_ae_bound
      (hf.aestronglyMeasurable (μ := squareMeasure 0 l)) h1).trans_eq ?_
    simp
  rw [LocalSpace.ofContDiff, LocalSpace.norm_ofH1]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add ha (by positivity), ENNReal.ofReal_mul hl.le]
  unfold funNorm
  gcongr
  · exact bd f a hf.continuous h1
  · exact (LocalSpace.negNorm_le_avgNorm hH.gradMemLp).trans (bd _ c
      ((InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hf.continuous_fderiv (by simp)))
      h2)

theorem norm_coord_le (hl : 0 < l) (i : Fin 2) : ‖LocalSpace.coord l i‖ ≤ 2 * l := by
  refine (norm_ofContDiff_le hl _ hl.le zero_le_one (fun x hx => ?_) fun x _ => ?_).trans_eq
    (by ring)
  · have := hx i
    simp only [PiLp.zero_apply, sub_zero] at this
    linarith
  · have h2 : HasFDerivAt (fun x : Plane => x i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    rw [gradient, LinearIsometryEquiv.norm_map, h2.fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using PiLp.norm_apply_le v i

theorem norm_le_of_mem {x : Plane} (hx : x ∈ openSquare 0 l) : ‖x‖ ≤ l := by
  have h0 := hx 0
  have h1 := hx 1
  simp only [PiLp.zero_apply, sub_zero] at h0 h1
  have hl : 0 < l := by linarith [abs_nonneg (x 0)]
  refine (sq_le_sq₀ (norm_nonneg _) hl.le).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

theorem norm_sq_le (hl : 0 < l) : ‖LocalSpace.sq l‖ ≤ 3 * l ^ 2 := by
  refine (norm_ofContDiff_le hl _ (a := l ^ 2) (c := 2 * l) (by positivity) (by positivity)
    (fun x hx => ?_) fun x hx => ?_).trans_eq (by ring)
  · rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_mem hx) 2
  · have h2 : HasFDerivAt (fun x : Plane => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [gradient, LinearIsometryEquiv.norm_map, h2.fderiv]
    refine (norm_nsmul_le (n := 2) (a := innerSL ℝ x)).trans ?_
    rw [innerSL_apply_norm]
    push_cast
    linarith [norm_le_of_mem hx]

/-- The mean of a datum over the unit cell is a bounded functional. -/
theorem exists_mean (hl : 1 ≤ l) : ∃ I : LocalSpace l →L[ℝ] ℝ, (∀ w, I w = w.mean) ∧
    ∀ w, |I w| ≤ l ^ 2 * ‖w‖ := by
  have hl0 : 0 < l := by linarith
  have hsub : openSquare 0 1 ⊆ openSquare 0 l := fun x hx i => (hx i).trans_le (by linarith)
  have hp := Triadic.squareMeasure_eq_smul 0 hl0
  have hprob := Triadic.isProbabilityMeasure_squareMeasure 0 hl0
  have hc0 : ENNReal.ofReal (l ^ 2)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hintU (f : Lp ℝ 2 (squareMeasure 0 l)) :
      Integrable f (volume.restrict (openSquare 0 l)) := by
    have h : ∀ F : Plane → ℝ, Integrable F (squareMeasure 0 l) →
        Integrable F (volume.restrict (openSquare 0 l)) := fun F hF => by
      rw [hp] at hF
      exact (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).1 hF
    exact h _ ((Lp.memLp f).integrable (by norm_num))
  have hle : volume.restrict (openSquare (0 : Plane) 1) ≤ volume.restrict (openSquare 0 l) :=
    Measure.restrict_mono_set _ hsub
  have hint (f : Lp ℝ 2 (squareMeasure 0 l)) := (hintU f).mono_measure hle
  have hae (f g : Plane → ℝ) (h : f =ᵐ[squareMeasure 0 l] g) :
      f =ᵐ[volume.restrict (openSquare 0 1)] g := by
    rw [hp] at h
    exact ((Measure.ae_ennreal_smul_measure_iff hc0).1 h).filter_mono (ae_mono hle)
  let I : Lp ℝ 2 (squareMeasure 0 l) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x in openSquare 0 1, f x
      map_add' := fun f g => by
        rw [← integral_add (hint f) (hint g)]
        exact integral_congr_ae (hae _ _ (Lp.coeFn_add f g))
      map_smul' := fun a f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (hae _ _ (Lp.coeFn_smul a f)) }
  have hI : ∀ f, ‖I f‖ ≤ l ^ 2 * ‖f‖ := fun f => by
    have h1 : ∫ x, ‖f x‖ ∂squareMeasure 0 l ≤ ‖f‖ := by
      rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f),
        ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f), Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
    have h2 : ∀ F : Plane → ℝ,
        ∫ x, F x ∂squareMeasure 0 l = (l ^ 2)⁻¹ * ∫ x in openSquare 0 l, F x := fun F => by
      rw [hp, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    calc ‖∫ x in openSquare 0 1, f x‖ ≤ ∫ x in openSquare 0 1, ‖f x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in openSquare 0 l, ‖f x‖ :=
          integral_mono_measure hle (.of_forall fun _ => norm_nonneg _) (hintU f).norm
      _ = l ^ 2 * ∫ x, ‖f x‖ ∂squareMeasure 0 l := by rw [h2]; field_simp
      _ ≤ _ := by gcongr
  have e : ∀ w : LocalSpace l, I (LocalSpace.toLp l w) = w.mean := fun w => by
    rw [LocalSpace.mean]
    unfold LocalSpace.fn
    exact setIntegral_congr_fun (LocalSpace.isOpen_square 0 1).measurableSet fun x hx =>
      (indicator_of_mem (hsub hx) _).symm
  refine ⟨(I.mkContinuous _ hI).comp (LocalSpace.toLp l), e, fun w => ?_⟩
  refine (hI (LocalSpace.toLp l w)).trans ?_
  gcongr
  exact LocalSpace.norm_toLp_le w

end PlanarDrift.FlowSeries
