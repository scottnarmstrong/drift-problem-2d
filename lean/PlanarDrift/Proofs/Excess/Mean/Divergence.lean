module

public import PlanarDrift.Proofs.Excess.Mean.Fields
public import PlanarDrift.Proofs.Bg.Mean.Divergence
public import PlanarDrift.Proofs.Model.SetupLaw

/-! `⟨∇·F⟩ = 0` for the stationary fields of Lemma 12.4, §12.4, and the integrations by
parts with a test function. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ExcMean

/-- If `g = ∇·F` for each drift, where `F` and `g` are stationary and bounded, then `⟨g⟩ = 0`. -/
lemma mean_divergence_eq_zero {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}
    (hQ : IsDriftLaw μ Q) {F : Drift → Plane → Plane} {g : Drift → Plane → ℝ} (hF : Nice F)
    (hg : Nice g)
    (h : ∀ (b : Drift) (φ : Plane → ℝ), IsTest univ φ →
      ∫ x, ⟪F b x, ∇ φ x⟫ = -∫ x, g b x * φ x) :
    stationaryMean μ g = 0 := by
  obtain ⟨CF, hCF⟩ := hF.bdd
  obtain ⟨Cg, hCg⟩ := hg.bdd
  set EF : Plane → Plane := fun x => ∫ b, F b x ∂μ with hEF
  set Eg : Plane → ℝ := fun x => ∫ b, g b x ∂μ with hEg
  have hEFm : StronglyMeasurable EF :=
    StronglyMeasurable.integral_prod_left' (f := Function.uncurry F) hF.meas.stronglyMeasurable
  have hEgm : StronglyMeasurable Eg :=
    StronglyMeasurable.integral_prod_left' (f := Function.uncurry g) hg.meas.stronglyMeasurable
  have hloc : ∀ {E : Type} [NormedAddCommGroup E] (f : Plane → E) (C : ℝ),
      AEStronglyMeasurable f volume → (∀ x, ‖f x‖ ≤ C) → LocallyIntegrable f volume := by
    intro E _ f C hm hb
    exact (memLp_top_of_bound hm C (ae_of_all _ hb)).locallyIntegrable le_top
  have hbound : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Drift → E) (C : ℝ),
      (∀ b, ‖f b‖ ≤ C) → ‖∫ b, f b ∂μ‖ ≤ C := by
    intro E _ _ f C hf
    have := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hf)
    simpa using this
  -- periodicity
  have hper : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
      [BorelSpace E] [SecondCountableTopology E] (f : Drift → Plane → E), Nice f →
      ∀ (k : Fin 2 → ℤ) (x : Plane), ∫ b, f b (x + latticePoint k) ∂μ = ∫ b, f b x ∂μ := by
    intro E _ _ _ _ _ f hf k x
    have hsm : Measurable (Drift.shift (latticePoint k)) := (Drift.continuous_shift _).measurable
    have hfm : Measurable fun b => f b x := hf.meas.comp (measurable_id.prodMk measurable_const)
    have h1 := integral_map (μ := μ) hsm.aemeasurable (f := fun b => f b x)
      hfm.aestronglyMeasurable
    rw [hQ.stationary k] at h1
    rw [h1]
    exact integral_congr_ae (ae_of_all _ fun b => (hf.stat k b x).symm)
  have htest : ∀ φ, IsTest univ φ → ∫ x, ⟪EF x, ∇ φ x⟫ = -∫ x, Eg x * φ x := by
    intro φ hφ
    have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφ.compact
    have hGi : Integrable (∇ φ) :=
      hφ.continuous_gradient.integrable_of_hasCompactSupport hφ.hasCompactSupport_gradient
    have i1 : Integrable (Function.uncurry fun x b => ⟪F b x, ∇ φ x⟫) (volume.prod μ) := by
      refine Integrable.mono' ((hGi.norm.const_mul CF).comp_fst μ) ?_ (ae_of_all _ fun q => ?_)
      · exact (Measurable.inner (𝕜 := ℝ) (hF.meas.comp measurable_swap)
          (hφ.continuous_gradient.measurable.comp measurable_fst)).aestronglyMeasurable
      · exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hCF q.2 q.1) (norm_nonneg _))
    have i2 : Integrable (Function.uncurry fun x b => g b x * φ x) (volume.prod μ) := by
      refine Integrable.mono' ((hφi.norm.const_mul Cg).comp_fst μ) ?_ (ae_of_all _ fun q => ?_)
      · exact ((hg.meas.comp measurable_swap).mul
          (hφ.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
      · simp only [Function.uncurry, norm_mul]
        exact mul_le_mul_of_nonneg_right (hCg q.2 q.1) (norm_nonneg _)
    have e1 : ∀ x, ⟪EF x, ∇ φ x⟫ = ∫ b, ⟪F b x, ∇ φ x⟫ ∂μ := by
      intro x
      have hi : Integrable (fun b => F b x) μ :=
        Integrable.of_bound ((hF.meas.comp (measurable_prodMk_right (y := x))
          ).aestronglyMeasurable) CF (ae_of_all _ fun b => hCF b x)
      rw [hEF]
      dsimp only
      rw [real_inner_comm, ← integral_inner (𝕜 := ℝ) hi]
      simp only [real_inner_comm]
    have e2 : ∀ x, Eg x * φ x = ∫ b, g b x * φ x ∂μ := fun x => (integral_mul_const _ _).symm
    simp only [e1, e2]
    rw [integral_integral_swap i1, integral_integral_swap i2, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun b => h b φ hφ)
  have hmain := Bg.MeanDivergence.proof EF Eg
    (hloc EF CF hEFm.aestronglyMeasurable fun x => hbound _ CF fun b => hCF b x)
    (hloc Eg Cg hEgm.aestronglyMeasurable fun x => hbound _ Cg fun b => hCg b x)
    (fun k => ae_of_all _ fun x => hper F hF k x)
    (fun k => ae_of_all _ fun x => hper g hg k x) htest
  have hi : Integrable (Function.uncurry g) (μ.prod cellMeasure) := hg.integrable cellMeasure
  rw [stationaryMean, ← cellMeasure_def, integral_integral_swap hi, cellMeasure_def]
  exact hmain

/-! ### Integration by parts -/

/-- `∫ a ∂_v ψ = -∫ ψ ∂_v a`. -/
lemma integral_mul_fderiv_test {a ψ : Plane → ℝ} (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (v : Plane) :
    ∫ x, a x * fderiv ℝ ψ x v = -∫ x, fderiv ℝ a x v * ψ x := by
  have h := integral_fderiv_c1 (ha.mul hψ) (hc.mul_left (f := a)) v
  have e : ∀ x, fderiv ℝ (a * ψ) x v = a x * fderiv ℝ ψ x v + fderiv ℝ a x v * ψ x := by
    intro x
    rw [fderiv_mul (ha.differentiable one_ne_zero x) (hψ.differentiable one_ne_zero x)]
    simp [mul_comm]
  have i1 : Integrable (fun x => a x * fderiv ℝ ψ x v) :=
    (ha.continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  have i2 : Integrable (fun x => fderiv ℝ a x v * ψ x) :=
    (((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h' : ∫ x, (a x * fderiv ℝ ψ x v + fderiv ℝ a x v * ψ x) = 0 := by
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun x => (e x).symm)
  rw [integral_add i1 i2] at h'
  linarith

/-- The inner product with a gradient, in coordinates. -/
lemma inner_gradient_two (v : Plane) (ψ : Plane → ℝ) (x : Plane) :
    ⟪v, ∇ ψ x⟫ = v 0 * fderiv ℝ ψ x (EuclideanSpace.single 0 1) +
      v 1 * fderiv ℝ ψ x (EuclideanSpace.single 1 1) := by
  have h : ∀ i : Fin 2, (∇ ψ x) i = fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    intro i
    rw [← inner_gradient', EuclideanSpace.inner_single_right]
    simp
  rw [PiLp.inner_apply, Fin.sum_univ_two, ← h 0, ← h 1]
  simp [mul_comm]

lemma integrable_mul_fderiv_test {a ψ : Plane → ℝ} (ha : Continuous a) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (v : Plane) : Integrable (fun x => a x * fderiv ℝ ψ x v) :=
  (ha.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
    continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left

/-- `∫⟪a₀e₀ + a₁e₁, ∇ψ⟫ = -∫ (∂₀a₀ + ∂₁a₁) ψ`. -/
lemma integral_inner_gradient_test {V : Plane → Plane} {a₀ a₁ ψ : Plane → ℝ}
    (ha₀ : ContDiff ℝ 1 a₀) (ha₁ : ContDiff ℝ 1 a₁) (h0 : ∀ x, V x 0 = a₀ x)
    (h1 : ∀ x, V x 1 = a₁ x) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, ⟪V x, ∇ ψ x⟫ = -∫ x, (fderiv ℝ a₀ x (EuclideanSpace.single 0 1) +
      fderiv ℝ a₁ x (EuclideanSpace.single 1 1)) * ψ x := by
  have i : ∀ (a : Plane → ℝ), ContDiff ℝ 1 a → ∀ v : Plane,
      Integrable (fun x => fderiv ℝ a x v * ψ x) := fun a ha v =>
    (((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  simp only [inner_gradient_two, h0, h1, add_mul]
  rw [integral_add (integrable_mul_fderiv_test ha₀.continuous hψ hc _)
      (integrable_mul_fderiv_test ha₁.continuous hψ hc _),
    integral_add (i a₀ ha₀ _) (i a₁ ha₁ _), integral_mul_fderiv_test ha₀ hψ hc,
    integral_mul_fderiv_test ha₁ hψ hc]
  ring

lemma contDiff_coord {e : Plane → Plane} (he : ContDiff ℝ 1 e) (i : Fin 2) :
    ContDiff ℝ 1 fun x => e x i :=
  (contDiff_piLp 2).1 he i

lemma fderiv_coord {e : Plane → Plane} (he : ContDiff ℝ 1 e) (i : Fin 2) (x v : Plane) :
    fderiv ℝ (fun x => e x i) x v = fderiv ℝ e x v i := by
  have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp x
    (he.differentiable one_ne_zero x).hasFDerivAt
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) h.fderiv

/-- `∫⟪e, ∇ψ⟫ = -∫ (∇·e) ψ`. -/
lemma integral_residual_test {e : Plane → Plane} {ψ : Plane → ℝ} (he : ContDiff ℝ 1 e)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, ⟪e x, ∇ ψ x⟫ = -∫ x, divergence e x * ψ x := by
  rw [integral_inner_gradient_test (contDiff_coord he 0) (contDiff_coord he 1)
    (fun _ => rfl) (fun _ => rfl) hψ hc]
  simp only [fderiv_coord he, divergence]

/-- `∫⟪Je, ∇ψ⟫ = ∫ (curl e) ψ`. -/
lemma integral_rot_residual_test {e : Plane → Plane} {ψ : Plane → ℝ} (he : ContDiff ℝ 1 e)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, ⟪rot (e x), ∇ ψ x⟫ = ∫ x, curl e x * ψ x := by
  have h0 : ∀ x, rot (e x) 0 = -(e x 1) := fun x => by simp [rot]
  have h1 : ∀ x, rot (e x) 1 = e x 0 := fun x => by simp [rot]
  rw [integral_inner_gradient_test (a₀ := fun x => -(e x 1)) (contDiff_coord he 1).neg
    (contDiff_coord he 0) h0 h1 hψ hc, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e1 : fderiv ℝ (fun x => -(e x 1)) x (EuclideanSpace.single 0 1) =
      -(fderiv ℝ e x (EuclideanSpace.single 0 1) 1) := by
    rw [fderiv_fun_neg, ← fderiv_coord he]
    rfl
  simp only [e1, fderiv_coord he, curl]
  ring

end ExcMean

end PlanarDrift
