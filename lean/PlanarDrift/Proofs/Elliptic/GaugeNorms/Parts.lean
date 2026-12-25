module

public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Statements.Model.Gauge
public import PlanarDrift.Proofs.Bg.Spaces.Skew
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Proofs.Bg.Kernels.ExpDecay

/-! Tools for Lemma 3.1 (§3.1): integration by parts against test functions, and the weak
equation `(1-r²Δ)𝐞 = ηρb` of the components of the residual, from `Bg.YukawaConv`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.GaugeNorms

open Kernels

variable {φ : Plane → ℝ}

lemma continuous_pd {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 2) : Continuous (pd i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma isTest_pd (hφ : IsTest univ φ) (i : Fin 2) : IsTest univ (pd i φ) := hφ.fderiv_apply _

lemma integrable_mul_test {f : Plane → ℝ} (hf : LocallyIntegrable f) (hφ : IsTest univ φ) :
    Integrable fun x => f x * φ x :=
  hf.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ.compact

/-- Integration by parts for a function of class `C¹` and a test function. -/
lemma parts {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hφ : IsTest univ φ) (i : Fin 2) :
    ∫ x, pd i f x * φ x = -∫ x, f x * pd i φ x := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := f) (g := φ) (v := EuclideanSpace.single i 1)
    (integrable_mul_test (continuous_pd hf i).locallyIntegrable hφ)
    (integrable_mul_test hf.continuous.locallyIntegrable (isTest_pd hφ i))
    (integrable_mul_test hf.continuous.locallyIntegrable hφ)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hφ.differentiable x)
  exact (neg_eq_iff_eq_neg.2 h).symm

/-- The two mixed products have the same integral. -/
lemma parts_swap {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hφ : IsTest univ φ) (i j : Fin 2) :
    ∫ x, pd i f x * pd j φ x = ∫ x, pd j f x * pd i φ x := by
  rw [parts hf (isTest_pd hφ j), parts hf (isTest_pd hφ i)]
  congr 2 with x
  exact congrArg _ (hφ.fderiv_fderiv_comm x _ _)

/-- The gradient of `H¹_loc`, tested in the whole plane. -/
lemma weakGrad_univ {u : Plane → ℝ} {p : Plane → Plane} (h : IsH1Loc univ u p)
    (hφ : IsTest univ φ) (i : Fin 2) : ∫ x, u x * pd i φ x = -∫ x, p x i * φ x := by
  obtain ⟨R, -, hR⟩ := Spaces.exists_subset_openSquare hφ.compact.isBounded
  have hφR : IsTest (openSquare 0 R) φ := ⟨hφ.contDiff, hφ.compact, hR⟩
  have h1 := (h 0 R (subset_univ _)).weakGrad φ hφR i
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφR.fderiv_eq_zero_of_notMem hx]; simp,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφR.eq_zero_of_notMem hx, mul_zero]] at h1

lemma locallyIntegrable_grad {u : Plane → ℝ} {p : Plane → Plane} (h : IsH1Loc univ u p)
    (i : Fin 2) : LocallyIntegrable fun x => p x i := fun x => by
  refine ⟨openSquare x 1, (Norms.isOpen_openSquare x 1).mem_nhds fun i => by simp, ?_⟩
  have := Spaces.isFiniteMeasure_openSquare x 1
  exact (Spaces.memLp_apply (h x 1 (subset_univ _)).gradMemLp i).integrable one_le_two

lemma smoothing_eq (r : ℝ) (x : Plane) : smoothing r x = (r ^ 2)⁻¹ * yukawa (r ^ 2)⁻¹ x := rfl

variable {η r C : ℝ} {b : Plane → Plane}

lemma locallyIntegrable_drift (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hρ : Continuous (density η b r)) (i : Fin 2) :
    LocallyIntegrable fun x => η * density η b r x * b x i := by
  have h1 : LocallyIntegrable fun x => η * density η b r x :=
    (continuous_const.mul hρ).locallyIntegrable
  have hbm : Measurable fun y => b y i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hb
  refine h1.mono (h1.aestronglyMeasurable.mul hbm.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((PiLp.norm_apply_le (b x) i).trans (hb1 x))

/-- The components of the residual are of class `C¹` with bounded derivatives, and
`(1-r²Δ)𝐞 = ηρb` holds against test functions. -/
lemma residual_weak (hη : 0 ≤ η) (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hρ : Continuous (density η b r)) (hC : ∀ y, |density η b r y| ≤ C) (i : Fin 2) :
    ContDiff ℝ 1 (fun x => residual η b r x i) ∧
    (∃ M, ∀ j x, |pd j (fun x => residual η b r x i) x| ≤ M) ∧
    ∀ φ, IsTest univ φ → (∫ x, residual η b r x i * φ x) +
      r ^ 2 * ((∫ x, pd 0 (fun x => residual η b r x i) x * pd 0 φ x) +
        ∫ x, pd 1 (fun x => residual η b r x i) x * pd 1 φ x) =
      ∫ x, η * density η b r x * b x i * φ x := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  set h : Plane → ℝ := fun y => (r ^ 2)⁻¹ * (η * density η b r y * b y i) with hh
  have hbi : ∀ y, |b y i| ≤ 1 := fun y => (PiLp.norm_apply_le (b y) i).trans (hb1 y)
  have hbm : Measurable fun y => b y i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hm : AEStronglyMeasurable h volume :=
    (((hρ.measurable.const_mul η).mul hbm).const_mul _).aestronglyMeasurable
  have hB : ∀ y, |h y| ≤ (r ^ 2)⁻¹ * (η * C) := fun y => by
    rw [hh, abs_mul, abs_of_pos hθ, abs_mul, abs_mul, abs_of_nonneg hη]
    have := mul_le_mul (mul_le_mul_of_nonneg_left (hC y) hη) (hbi y) (abs_nonneg _) (by positivity)
    rw [mul_one] at this
    gcongr
  have hv : ∀ x, residual η b r x i = ∫ y, yukawa (r ^ 2)⁻¹ (x - y) * h y := by
    intro x
    have hint := ((Bg.ConvBounded.proof Plane (yukawa (r ^ 2)⁻¹)
      (fun y => ((r ^ 2)⁻¹ * (η * density η b r y)) • b y) ((r ^ 2)⁻¹ * (η * C))
      (Bg.YukawaBasic.proof _ hθ).2.2.1
      (((hρ.measurable.const_mul η).const_mul _).smul hb).aestronglyMeasurable
      (.of_forall fun y => by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hθ, abs_mul, abs_of_nonneg hη]
        have := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC y) hη) hθ.le)
          (hb1 y) (norm_nonneg _) (by positivity)
        rwa [mul_one] at this)).2 x).1
    have e : ∀ y, (smoothing r (x - y) * (η * density η b r y)) • b y =
        yukawa (r ^ 2)⁻¹ (x - y) • ((r ^ 2)⁻¹ * (η * density η b r y)) • b y := fun y => by
      rw [smoothing_eq, smul_smul]; ring_nf
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
    simp only [residual, e]
    refine h1.symm.trans (integral_congr_ae (.of_forall fun y => ?_))
    simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, hh]
    ring
  obtain ⟨h1, -, -, h4, h5⟩ := (Bg.YukawaConv.proof _ hθ).1 h _ _ hm (.of_forall hB) hv
  refine ⟨h1, ⟨(r ^ 2)⁻¹ * (η * C) * (Real.pi / 2 / √(r ^ 2)⁻¹), fun j x => ?_⟩, fun φ hφ => ?_⟩
  · rw [pd, ← Spaces.gradient_apply]
    exact (PiLp.norm_apply_le _ j).trans (h4 x)
  · have h6 := h5 φ hφ
    have i0 := integrable_mul_test h1.continuous.locallyIntegrable hφ
    have ij := fun j => integrable_mul_test (continuous_pd h1 j).locallyIntegrable (isTest_pd hφ j)
    have e1 : ∀ x, (r ^ 2)⁻¹ * (residual η b r x i * φ x) +
        ⟪∇ (fun x => residual η b r x i) x, ∇ φ x⟫ = (r ^ 2)⁻¹ * (residual η b r x i * φ x) +
        (pd 0 (fun x => residual η b r x i) x * pd 0 φ x +
          pd 1 (fun x => residual η b r x i) x * pd 1 φ x) := fun x => by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Spaces.gradient_apply, pd]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have e2 : ∀ x, h x * φ x = (r ^ 2)⁻¹ * (η * density η b r x * b x i * φ x) := fun x => by
      rw [hh]; ring
    simp only [e1, e2] at h6
    have h7 := (integral_add (i0.const_mul (r ^ 2)⁻¹) ((ij 0).add (ij 1))).symm.trans h6
    simp only [Pi.add_apply] at h7
    rw [integral_add (ij 0) (ij 1), integral_const_mul, integral_const_mul] at h7
    field_simp at h7
    linarith

private lemma pd_apply {e : Plane → Plane} (h : ∀ i, ContDiff ℝ 1 fun x => e x i) (i j : Fin 2)
    (x : Plane) : fderiv ℝ e x (EuclideanSpace.single j 1) i = pd j (fun x => e x i) x := by
  have he : ContDiff ℝ 1 e := contDiff_euclidean.2 h
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
    (he.differentiable one_ne_zero x).hasFDerivAt).fderiv
  change fderiv ℝ (fun x => e x i) x = _ at h1
  rw [pd, h1]; rfl

lemma divergence_eq {e : Plane → Plane} (h : ∀ i, ContDiff ℝ 1 fun x => e x i) (x : Plane) :
    divergence e x = pd 0 (fun x => e x 0) x + pd 1 (fun x => e x 1) x := by
  rw [divergence, pd_apply h, pd_apply h]

lemma curl_eq {e : Plane → Plane} (h : ∀ i, ContDiff ℝ 1 fun x => e x i) (x : Plane) :
    curl e x = pd 0 (fun x => e x 1) x - pd 1 (fun x => e x 0) x := by
  rw [curl, pd_apply h, pd_apply h]

end PlanarDrift.GaugeNorms
