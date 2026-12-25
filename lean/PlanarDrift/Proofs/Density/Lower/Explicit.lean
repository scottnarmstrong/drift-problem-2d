module

public import PlanarDrift.Proofs.Bg.SpacesNew.ContDiff
public import PlanarDrift.Proofs.Density.Lower.Barrier
import PlanarDrift.Proofs.Bg.Dirichlet.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! The functions of comparison of Lemma 10.2 (ii) if `η s ≤ 1/2`, §10.1. The paper compares
with the solution without a drift, by an energy estimate; here explicit radial functions,
`2s² - |y - z|²/8` and `|y - z|⁻²`, replace the solutions, so that the chain of disks of
§10.1 serves both cases. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensLower

variable {U : Set Plane}

/-- Integration by parts for a field of class `C¹` in an open set. -/
theorem integral_inner_field (hU : IsOpen U) {F : Plane → Plane} (hF : ContDiffOn ℝ 1 F U)
    {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∫ x in U, ⟪F x, ∇ φ x⟫ = -∫ x in U, divergence F x * φ x := by
  have hd : ∀ x ∈ U, DifferentiableAt ℝ F x := fun x hx =>
    (hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hFi : ∀ i : Fin 2, ∀ x ∈ U, HasFDerivAt (fun y => F y i)
      ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).comp (fderiv ℝ F x)) x := fun i x hx =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp x (hd x hx).hasFDerivAt
  have hc : ∀ v : Plane, ContinuousOn (fun x => fderiv ℝ F x v) U := fun v =>
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hi : ∀ G : Plane → ℝ, ContinuousOn G U → (∀ x ∉ tsupport φ, G x = 0) → Integrable G := by
    intro G hG h0
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) fun x hx => ?_).1
      ((hG.mono hφ.support).integrableOn_compact hφ.compact.isCompact)
    by_contra h
    exact hx (h0 x h)
  have hφ0 : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hφ1 : ∀ x ∉ tsupport φ, fderiv ℝ φ x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport (𝕜 := ℝ) hx
  have hFc : ∀ i : Fin 2, ContinuousOn (fun x => F x i) U := fun i =>
    (by fun_prop : Continuous fun y : Plane => y i).comp_continuousOn hF.continuousOn
  have key : ∀ i : Fin 2, ∫ x, F x i * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      -∫ x, fderiv ℝ F x (EuclideanSpace.single i 1) i * φ x := by
    intro i
    have e : ∀ x, fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1) * φ x =
        fderiv ℝ F x (EuclideanSpace.single i 1) i * φ x := fun x => by
      by_cases hx : x ∈ tsupport φ
      · rw [(hFi i x (hφ.support hx)).fderiv]; rfl
      · rw [hφ0 x hx, mul_zero, mul_zero]
    have hdc : ContinuousOn (fun x => fderiv ℝ F x (EuclideanSpace.single i 1) i) U :=
      (by fun_prop : Continuous fun y : Plane => y i).comp_continuousOn (hc _)
    rw [← integral_congr_ae (Filter.Eventually.of_forall e)]
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x hx => (hFi i x (hφ.support hx)).differentiableAt) fun x _ => hφ.differentiable x
    · refine (hi _ (hdc.mul hφ.continuous.continuousOn) fun x hx => ?_).congr
        (Filter.Eventually.of_forall fun x => (e x).symm)
      rw [Pi.mul_apply, hφ0 x hx, mul_zero]
    · exact hi _ ((hFc i).mul (hφ.continuous_fderiv_apply _).continuousOn) fun x hx => by
        rw [hφ1 x hx]; simp
    · exact hi _ ((hFc i).mul hφ.continuous.continuousOn) fun x hx => by
        rw [hφ0 x hx, mul_zero]
  have hdc : ∀ i : Fin 2, Integrable fun x => fderiv ℝ F x (EuclideanSpace.single i 1) i * φ x :=
    fun i => hi _ (((by fun_prop : Continuous fun y : Plane => y i).comp_continuousOn
      (hc _)).mul hφ.continuous.continuousOn) fun x hx => by
        rw [hφ0 x hx, mul_zero]
  have hgc : ∀ i : Fin 2, Integrable fun x =>
      F x i * fderiv ℝ φ x (EuclideanSpace.single i 1) := fun i =>
    hi _ ((hFc i).mul (hφ.continuous_fderiv_apply _).continuousOn) fun x hx => by
        rw [hφ1 x hx]; simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ.gradient_eq_zero_of_notMem hx, inner_zero_right],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ.eq_zero_of_notMem hx, mul_zero]]
  have e1 : ∀ x, ⟪F x, ∇ φ x⟫ = F x 0 * fderiv ℝ φ x (EuclideanSpace.single 0 1) +
      F x 1 * fderiv ℝ φ x (EuclideanSpace.single 1 1) := fun x => by
    rw [← Spaces.gradient_apply, ← Spaces.gradient_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have e2 : ∀ x, divergence F x * φ x = fderiv ℝ F x (EuclideanSpace.single 0 1) 0 * φ x +
      fderiv ℝ F x (EuclideanSpace.single 1 1) 1 * φ x := fun x => by rw [divergence, add_mul]
  simp only [e1, e2]
  rw [integral_add (hgc 0) (hgc 1), integral_add (hdc 0) (hdc 1), key 0, key 1]
  ring

theorem hasFDerivAt_normSq (z y : Plane) :
    HasFDerivAt (fun y : Plane => ‖y - z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - z)) y := by
  have h := ((hasFDerivAt_id y).sub_const z).norm_sq
  refine h.congr_fderiv ?_
  ext v; simp

/-- The gradient of a radial function `G(|y - z|²)`. -/
theorem gradient_radial {G : ℝ → ℝ} {G' : ℝ} {z y : Plane} (h : HasDerivAt G G' (‖y - z‖ ^ 2)) :
    ∇ (fun y => G (‖y - z‖ ^ 2)) y = (2 * G') • (y - z) := by
  have h1 := h.comp_hasFDerivAt y (hasFDerivAt_normSq z y)
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h1.congr_fderiv ?_
  ext v; simp; ring

/-- The divergence of a radial field `g(|y - z|²) (y - z)`. -/
theorem divergence_radial {g : ℝ → ℝ} {g' : ℝ} {z y : Plane} (h : HasDerivAt g g' (‖y - z‖ ^ 2)) :
    divergence (fun y => g (‖y - z‖ ^ 2) • (y - z)) y =
      2 * g (‖y - z‖ ^ 2) + 2 * g' * ‖y - z‖ ^ 2 := by
  have h1 := h.comp_hasFDerivAt y (hasFDerivAt_normSq z y)
  have h2 := h1.smul ((hasFDerivAt_id y).sub_const z)
  have e : ‖y - z‖ ^ 2 = (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp
  rw [divergence, HasFDerivAt.fderiv (f := fun y => g (‖y - z‖ ^ 2) • (y - z)) h2]
  simp [EuclideanSpace.inner_single_right]
  rw [← sub_eq_zero]
  generalize g (‖y - z‖ ^ 2) = G
  rw [e]
  ring

/-- A continuous function on a compact set is in `L²` of every subset. -/
theorem memLp_of_continuousOn {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : Plane → E} {K A : Set Plane} (hK : IsCompact K) (hAK : A ⊆ K) (hf : ContinuousOn f K) :
    MemLp f 2 (volume.restrict A) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  refine MemLp.mono_measure (Measure.restrict_mono hAK le_rfl) (MemLp.of_bound
    (hf.aestronglyMeasurable hK.measurableSet) C ?_)
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hC x hx

variable {η s : ℝ} {b : Plane → Plane}

/-- The drift term is bounded by the norm of the gradient. -/
theorem drift_le (hη : 0 ≤ η) (hb1 : ∀ x, ‖b x‖ ≤ 1) (x v : Plane) : η * ⟪b x, v⟫ ≤ η * ‖v‖ :=
  mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hb1 x))) hη

/-- An inequality between the coefficients of a test function gives the bound for the form. -/
theorem driftForm_le (hU : IsOpen U) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    {p : Plane → Plane} (hp : ContDiffOn ℝ 1 p U) (hp2 : MemLp p 2 (volume.restrict U)) {c : ℝ}
    (h : ∀ x ∈ U, -divergence p x + η * ⟪b x, p x⟫ ≤ c) {φ : Plane → ℝ} (hφ : IsTest U φ)
    (hφ0 : ∀ x, 0 ≤ φ x) : driftForm U η b p φ ≤ c * ∫ x in U, φ x := by
  have i1 : IntegrableOn (fun x => ⟪p x, ∇ φ x⟫) U :=
    DirichletAux.integrable_inner hp2 (hφ.memLp_gradient 2 _)
  have i2 : IntegrableOn (fun x => η * ⟪b x, p x⟫ * φ x) U :=
    (KilledB.memLp_drift hb hb1 hp2 η).integrable_mul (hφ.memLp 2 _)
  have i3 : IntegrableOn (fun x => divergence p x * φ x) U := by
    refine KilledB.integrableOn_of_tsupport (φ := φ)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]) ?_
    have hc : ∀ v : Plane, ContinuousOn (fun x => fderiv ℝ p x v) U := fun v =>
      (hp.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    have hd : ContinuousOn (divergence p) U :=
      ((by fun_prop : Continuous fun y : Plane => y 0).comp_continuousOn (hc _)).add
        ((by fun_prop : Continuous fun y : Plane => y 1).comp_continuousOn (hc _))
    exact ((hd.mul hφ.continuous.continuousOn).mono hφ.support).integrableOn_compact
      hφ.compact.isCompact
  have i4 : IntegrableOn φ U :=
    (hφ.continuous.integrable_of_hasCompactSupport hφ.compact).integrableOn
  have i5 : IntegrableOn (fun x => -(divergence p x * φ x)) U := i3.neg
  rw [driftForm, integral_add i1 i2, integral_inner_field hU hp hφ, ← integral_neg,
    ← integral_add i5 i2, ← integral_const_mul]
  refine setIntegral_mono_on (i5.add i2) (i4.const_mul c) hU.measurableSet fun x hx => ?_
  have := mul_le_mul_of_nonneg_right (h x hx) (hφ0 x)
  calc -(divergence p x * φ x) + η * ⟪b x, p x⟫ * φ x =
      (-divergence p x + η * ⟪b x, p x⟫) * φ x := by ring
    _ ≤ _ := this

/-- The function `2s² - |y - z|²/8` for the first disk. -/
theorem diskBarrier_of_small (hη : 0 ≤ η) (hs : 0 < s) (h : η * s ≤ 1 / 2) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (z : Plane) : DiskBarrier η b z s 1 := by
  set B := ball z (4 * s) with hB
  have hK : IsCompact (closedBall z (4 * s)) := isCompact_closedBall _ _
  have hBK : B ⊆ closedBall z (4 * s) := ball_subset_closedBall
  set τ : Plane → ℝ := fun y => 2 * s ^ 2 - ‖y - z‖ ^ 2 / 8 with hτ
  have hg : ∇ τ = fun y => (-(1 / 4) : ℝ) • (y - z) := by
    funext y
    have h1 : HasDerivAt (fun t : ℝ => 2 * s ^ 2 - t / 8) (-(1 / 8)) (‖y - z‖ ^ 2) :=
      ((hasDerivAt_id _).div_const 8).const_sub _
    rw [hτ, gradient_radial h1]
    norm_num
  have hd : ∀ y, divergence (∇ τ) y = -(1 / 2) := fun y => by
    rw [hg, divergence_radial (g := fun _ => -(1 / 4)) (hasDerivAt_const _ _)]
    norm_num
  have hpc : ContDiff ℝ 1 (∇ τ) := by rw [hg]; fun_prop
  have hp2 : MemLp (∇ τ) 2 (volume.restrict B) :=
    memLp_of_continuousOn hK hBK hpc.continuous.continuousOn
  have hτc : ContDiff ℝ 1 τ := by
    rw [hτ]; exact contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const 8)
  have hτ1 : IsH1 B τ (∇ τ) := Bg.H1OfContDiff.proof B isOpen_ball τ hτc.contDiffOn
    (memLp_of_continuousOn hK hBK hτc.continuous.continuousOn) hp2
  refine ⟨τ, ∇ τ, Bg.H10OfContinuous.proof B isOpen_ball isBounded_ball _ _ hτ1
    hτc.continuous.continuousOn fun y hy => ?_, fun φ hφ hφ0 => ?_, ?_⟩
  · rw [hB, frontier_ball z (by linarith), mem_sphere, dist_eq_norm] at hy
    rw [hτ]
    simp only [hy]; ring
  · refine (driftForm_le isOpen_ball hb hb1 hpc.contDiffOn hp2 (c := 1) (fun y hy => ?_) hφ
      hφ0).trans (one_mul _).le
    have h1 := drift_le hη hb1 y (∇ τ y)
    rw [mem_ball, dist_eq_norm] at hy
    have h2 : ‖∇ τ y‖ ≤ s := by
      rw [hg, norm_smul]
      norm_num
      linarith
    rw [hd]
    have h3 : η * ‖∇ τ y‖ ≤ η * s := by gcongr
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [mem_ball, dist_eq_norm] at hy
    have : ‖y - z‖ ^ 2 ≤ s ^ 2 := by gcongr
    rw [hτ]
    simp only
    nlinarith [sq_nonneg s]

theorem closure_annulus_subset (z : Plane) (a c : ℝ) :
    closure (annulus z a c) ⊆ {y | a ≤ dist y z ∧ dist y z ≤ c} := by
  refine closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩) ?_
  have h : {y : Plane | a ≤ dist y z ∧ dist y z ≤ c} =
      {y | a ≤ dist y z} ∩ {y | dist y z ≤ c} := rfl
  rw [h]
  exact (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- A test function in the larger disk which is one in the smaller disk. -/
theorem exists_ring_test (z : Plane) (hs : 0 < s) : ∃ h : Plane → ℝ, IsTest (ball z (2 * s)) h ∧
    ∀ y ∈ closedBall z (s / 2), h y = 1 := by
  obtain ⟨h, h1, h2⟩ := Spaces.exists_isTest_one_nhds (isCompact_closedBall z (s / 2)) isOpen_ball
    (closedBall_subset_ball (by linarith : s / 2 < 2 * s))
  exact ⟨h, h1, fun y hy => (h2 y hy).eq_of_nhds⟩

/-- The function `(4s²/15) (|y - z|⁻² - (2s)⁻²)` for the annulus. -/
theorem ringBarrier_of_small (hη : 0 ≤ η) (hs : 0 < s) (h : η * s ≤ 1) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (z : Plane) : RingBarrier η b z s := by
  obtain ⟨θ, hθ, hθ1⟩ := exists_ring_test z hs
  set A := annulus z (s / 2) (2 * s) with hA
  have hAo : IsOpen A := isOpen_annulus _ _ _
  have hAb : A ⊆ ball z (2 * s) := fun y hy => hy.2
  set K := {y : Plane | s / 2 ≤ dist y z ∧ dist y z ≤ 2 * s} with hKd
  have hK : IsCompact K := isCompact_closedAnnulus _ _ _
  have hAK : A ⊆ K := fun y hy => ⟨hy.1.le, hy.2.le⟩
  set k := 4 * s ^ 2 / 15 with hk
  have hk0 : 0 < k := by positivity
  -- the open set where the function is smooth
  set V : Set Plane := {z}ᶜ with hV
  have hVo : IsOpen V := isOpen_compl_singleton
  have hKV : K ⊆ V := fun y hy h => by
    have h1 : y = z := h
    have h2 := hy.1
    rw [h1, dist_self] at h2
    linarith
  have hN : ∀ y ∈ V, 0 < ‖y - z‖ ^ 2 := fun y hy => by
    have : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
    positivity
  set u : Plane → ℝ := fun y => k * ((‖y - z‖ ^ 2)⁻¹ - (4 * s ^ 2)⁻¹) with hu
  set p : Plane → Plane := fun y => (-(2 * k) * ((‖y - z‖ ^ 2) ^ 2)⁻¹) • (y - z) with hp
  have hg : ∀ y ∈ V, ∇ u y = p y := fun y hy => by
    have h1 : HasDerivAt (fun t : ℝ => k * (t⁻¹ - (4 * s ^ 2)⁻¹))
        (k * -((‖y - z‖ ^ 2) ^ 2)⁻¹) (‖y - z‖ ^ 2) :=
      ((hasDerivAt_inv (hN y hy).ne').sub_const _).const_mul k
    rw [hu, gradient_radial h1, hp]
    congr 1; ring
  have hd : ∀ y ∈ V, divergence p y = 4 * k * ((‖y - z‖ ^ 2) ^ 2)⁻¹ := fun y hy => by
    have h0 := hN y hy
    have h1 : HasDerivAt (fun t : ℝ => -(2 * k) * (t ^ 2)⁻¹)
        (-(2 * k) * (-(2 * ‖y - z‖ ^ 2) / ((‖y - z‖ ^ 2) ^ 2) ^ 2)) (‖y - z‖ ^ 2) := by
      have h2 := (hasDerivAt_pow 2 (‖y - z‖ ^ 2)).inv (by positivity)
      refine (h2.const_mul (-(2 * k))).congr_deriv ?_
      norm_num
    rw [hp, divergence_radial (g := fun t : ℝ => -(2 * k) * (t ^ 2)⁻¹) h1]
    field_simp
    ring
  have hNc : ContDiff ℝ 1 fun y : Plane => ‖y - z‖ ^ 2 :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have huc : ContDiffOn ℝ 1 u V := by
    rw [hu]
    exact contDiffOn_const.mul ((hNc.contDiffOn.inv fun y hy => (hN y hy).ne').sub contDiffOn_const)
  have hpc : ContDiffOn ℝ 1 p V := by
    rw [hp]
    exact (contDiffOn_const.mul ((hNc.pow 2).contDiffOn.inv fun y hy =>
      (pow_pos (hN y hy) 2).ne')).smul (contDiff_id.sub contDiff_const).contDiffOn
  have hAV := hAK.trans hKV
  have hp2 : MemLp p 2 (volume.restrict A) :=
    memLp_of_continuousOn hK hAK (hpc.continuousOn.mono hKV)
  have e : ∇ u =ᵐ[volume.restrict A] p := by
    filter_upwards [ae_restrict_mem hAo.measurableSet] with y hy using hg y (hAV hy)
  have hu1 : IsH1 A u p := (Bg.H1OfContDiff.proof A hAo u (huc.mono hAV)
    (memLp_of_continuousOn hK hAK (huc.continuousOn.mono hKV)) (hp2.ae_eq e.symm)).congr_ae
      (Filter.EventuallyEq.refl _ _) e
  refine ⟨u, θ, p, p - ∇ θ, hθ, hθ1, hu1, Bg.H10OfContinuous.proof A hAo
    (isBounded_ball.subset hAb) _ _ (hu1.sub ((hθ.isH1 _ Subset.rfl).mono hAo hAb))
    (((huc.continuousOn.mono hKV).sub hθ.continuous.continuousOn).mono
      (closure_annulus_subset _ _ _)) fun y hy => ?_, fun φ hφ hφ0 => ?_,
    huc.continuousOn.mono hAV, fun y hy => ?_⟩
  · have hy1 := closure_annulus_subset _ _ _ hy.1
    have hy2 : y ∉ A := by rw [hAo.frontier_eq] at hy; exact hy.2
    have hy3 : dist y z = s / 2 ∨ dist y z = 2 * s := by
      by_contra! h3
      exact hy2 ⟨lt_of_le_of_ne hy1.1 h3.1.symm, lt_of_le_of_ne hy1.2 h3.2⟩
    rcases hy3 with h3 | h3
    · rw [hθ1 y h3.le, hu, hk]
      rw [dist_eq_norm] at h3
      simp only [h3]
      field_simp; norm_num
    · rw [hθ.eq_zero_of_notMem (by rw [mem_ball, h3]; exact lt_irrefl _), hu]
      rw [dist_eq_norm] at h3
      simp only [h3]
      ring
  · refine (driftForm_le hAo hb hb1 (hpc.mono hAV) hp2 (c := 0) (fun y hy => ?_) hφ
      hφ0).trans (zero_mul _).le
    have h1 := drift_le hη hb1 y (p y)
    have h0 := hN y (hAV hy)
    have h2 : ‖p y‖ ≤ 2 * k * ((‖y - z‖ ^ 2) ^ 2)⁻¹ * (2 * s) := by
      rw [hp, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * k),
        abs_of_pos (by positivity : 0 < ((‖y - z‖ ^ 2) ^ 2)⁻¹)]
      gcongr
      have := hy.2
      rw [dist_eq_norm] at this
      exact this.le
    rw [hd y (hAV hy)]
    have h3 : η * ‖p y‖ ≤ 4 * k * ((‖y - z‖ ^ 2) ^ 2)⁻¹ := by
      calc η * ‖p y‖ ≤ η * (2 * k * ((‖y - z‖ ^ 2) ^ 2)⁻¹ * (2 * s)) := by gcongr
        _ = η * s * (4 * k * ((‖y - z‖ ^ 2) ^ 2)⁻¹) := by ring
        _ ≤ 1 * (4 * k * ((‖y - z‖ ^ 2) ^ 2)⁻¹) := by gcongr
        _ = _ := one_mul _
    linarith
  · rw [dist_eq_norm] at hy
    rw [hu, hk]
    simp only [hy]
    refine le_of_eq ?_
    field_simp; norm_num

end PlanarDrift.DensLower
