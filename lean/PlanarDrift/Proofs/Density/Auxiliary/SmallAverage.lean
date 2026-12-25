module

public import PlanarDrift.Proofs.Density.Auxiliary.Ring
public import PlanarDrift.Statements.Excess.Transfer
public import PlanarDrift.Proofs.Bg.Spaces.Test
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! `Density.SmallAverage.Stmt`, (9.2), §9.1. In a `δ`-good square of side `S` one
has `|𝐞_r| ≤ δ/S`, and `ρ_r - 1 = r² ∇·𝐞_r` by `Excess.LocalGauge`; integrate by parts. For the
weight `ψ_s(· - a)` with `s ≥ r/8` the bound is `8 δ ∫ |∇ψ_1|`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensityAux

/-- `∫ (∇·e) f = -∫ e·∇f` for `e` of class `C¹` in an open set `U` and a test function `f`. -/
lemma integral_divergence_mul_test {U : Set Plane} (hU : IsOpen U) {e : Plane → Plane}
    (he : ContDiffOn ℝ 1 e U) {f : Plane → ℝ} (hf : IsTest U f) :
    ∫ y, divergence e y * f y = -∫ y, fderiv ℝ f y (e y) := by
  have hf1 : ContDiff ℝ 1 f := hf.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hei (i : Fin 2) : ContDiffOn ℝ 1 (fun y => e y i) U :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn he
  -- the two products which occur are continuous with compact support
  have cont {g : Plane → ℝ} (hg : ContinuousOn g U) (h : Plane → ℝ) (hh : Continuous h)
      (hsub : tsupport h ⊆ tsupport f) : Integrable fun y => g y * h y := by
    have hs : tsupport (fun y => g y * h y) ⊆ tsupport f :=
      (tsupport_mul_subset_right (f := g) (g := h)).trans hsub
    refine Continuous.integrable_of_hasCompactSupport ?_
      (hf.compact.of_isClosed_subset (isClosed_tsupport _) hs)
    exact (hg.mul hh.continuousOn).continuous_of_tsupport_subset hU (hs.trans hf.support)
  have dfi (i : Fin 2) : Continuous fun y => fderiv ℝ f y (EuclideanSpace.single i 1) :=
    (hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 (i : Fin 2) :
      Integrable fun y => e y i * fderiv ℝ f y (EuclideanSpace.single i 1) :=
    cont (hei i).continuousOn _ (dfi i) (tsupport_fderiv_apply_subset ℝ _)
  have i2 (i : Fin 2) :
      Integrable fun y => fderiv ℝ e y (EuclideanSpace.single i 1) i * f y := by
    refine cont ?_ f hf1.continuous subset_rfl
    exact (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
      ((he.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  have part (i : Fin 2) : (∫ y, fderiv ℝ e y (EuclideanSpace.single i 1) i * f y) =
      -∫ y, e y i * fderiv ℝ f y (EuclideanSpace.single i 1) := by
    set h : Plane → ℝ := fun y => e y i * f y with hh
    have hs : tsupport h ⊆ tsupport f := tsupport_mul_subset_right
    have hhc : HasCompactSupport h := hf.compact.of_isClosed_subset (isClosed_tsupport _) hs
    have hh1 : ContDiff ℝ 1 h := by
      refine contDiff_iff_contDiffAt.2 fun y => ?_
      by_cases hy : y ∈ U
      · exact ((hei i).contDiffAt (hU.mem_nhds hy)).mul hf1.contDiffAt
      · have : h =ᶠ[nhds y] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 fun h' => hy (hf.support (hs h'))
        exact contDiffAt_const.congr_of_eventuallyEq this
    have hd : ∀ y, fderiv ℝ h y (EuclideanSpace.single i 1) =
        e y i * fderiv ℝ f y (EuclideanSpace.single i 1) +
          fderiv ℝ e y (EuclideanSpace.single i 1) i * f y := by
      intro y
      by_cases hy : y ∈ U
      · have hde : DifferentiableAt ℝ e y :=
          (he.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
        have d1 : HasFDerivAt (fun x => e x i)
            ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).comp (fderiv ℝ e y)) y :=
          (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp y hde.hasFDerivAt
        have d2 := (hf1.differentiable one_ne_zero y).hasFDerivAt
        have := (d1.fun_mul d2).fderiv
        rw [hh, this]
        simp [mul_comm]
      · have h0 : y ∉ tsupport f := fun h' => hy (hf.support h')
        rw [fderiv_of_notMem_tsupport ℝ h0, fderiv_of_notMem_tsupport ℝ fun h' => h0 (hs h'),
          image_eq_zero_of_notMem_tsupport h0]
        simp
    have hdi : Integrable fun y => fderiv ℝ h y (EuclideanSpace.single i 1) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (hhc.fderiv_apply ℝ _)
      exact (hh1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h0 : ∫ y, fderiv ℝ h y (EuclideanSpace.single i 1) = 0 := by
      have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ)
        (μ := (volume : Measure Plane)) (f := fun _ => (1 : ℝ)) (g := h)
        (v := EuclideanSpace.single i 1) (by simp) (by simpa using hdi)
        (by simpa using hh1.continuous.integrable_of_hasCompactSupport hhc)
        (fun _ _ => differentiableAt_const _) (fun y _ => hh1.differentiable one_ne_zero y)
      simpa using this
    simp only [hd] at h0
    rw [integral_add (i1 i) (i2 i)] at h0
    linarith
  have e1 : (fun y => divergence e y * f y) = fun y =>
      ∑ i : Fin 2, fderiv ℝ e y (EuclideanSpace.single i 1) i * f y := by
    funext y
    simp only [divergence, Fin.sum_univ_two]
    ring
  have e2 : (fun y => fderiv ℝ f y (e y)) = fun y =>
      ∑ i : Fin 2, e y i * fderiv ℝ f y (EuclideanSpace.single i 1) := by
    funext y
    have : e y = ∑ i : Fin 2, e y i • EuclideanSpace.single i (1 : ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (e y)).symm
    conv_lhs => rw [this]
    simp [map_smul]
  rw [e1, e2, integral_finsetSum _ fun i _ => i2 i, integral_finsetSum _ fun i _ => i1 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => part i

/-- In a good square `|𝐞_r| ≤ δ / S`. -/
lemma norm_residual_le {η σ r δ : ℝ} {b : Drift} {x : Plane} {S : ℝ}
    (hg : IsGoodSquare η σ r δ b x S) {y : Plane} (hy : y ∈ openSquare x S) :
    ‖residual η b r y‖ ≤ δ / S := by
  have hS : 0 < S := hg.length_pos.trans_le hg.length_le
  have h1 : ‖residual η b r y‖ₑ ≤ holderNorm (1 / 8) x S (residual η b r) := by
    refine le_trans ?_ le_self_add
    exact le_iSup₂ (f := fun z (_ : z ∈ openSquare x S) => ‖residual η b r z‖ₑ) y hy
  have h2 : ENNReal.ofReal (S * ‖residual η b r y‖) ≤ ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_mul hS.le, ofReal_norm]
    exact (mul_le_mul_right h1 _).trans hg.good.residual
  rw [ENNReal.ofReal_le_ofReal_iff hg.delta_mem.1.le] at h2
  rwa [le_div_iff₀ hS, mul_comm]

/-- The first assertion of `Density.SmallAverage.Stmt`, with the integrability. -/
lemma average_bound (hL : Excess.LocalGauge.Stmt) {η σ r δ : ℝ} {b : Drift} {x : Plane} {S : ℝ}
    (hg : IsGoodSquare η σ r δ b x S) {f : Plane → ℝ} (hf : IsTest (openSquare x S) f) :
    Integrable (fun y => (density η b r y - 1) * f y) ∧
      |∫ y, (density η b r y - 1) * f y| ≤ δ * (r ^ 2 / S) * ∫ y, ‖∇ f y‖ := by
  have hS : 0 < S := hg.length_pos.trans_le hg.length_le
  have hU := Spaces.isOpen_openSquare x S
  have loc := hL η r b hg.eta_pos hg.length_pos x S hS
  have hf1 : ContDiff ℝ 1 f := hf.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have e1 : (fun y => (density η b r y - 1) * f y) =
      fun y => r ^ 2 * (divergence (residual η b r) y * f y) := by
    funext y
    by_cases hy : y ∈ openSquare x S
    · rw [← loc.divergence_eq y hy]; ring
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hf.support h)]; simp
  have hdiv : ContinuousOn (divergence (residual η b r)) (openSquare x S) := by
    have h := loc.contDiffOn.continuousOn_fderiv_of_isOpen hU le_rfl
    have hc (i : Fin 2) : ContinuousOn
        (fun y => fderiv ℝ (residual η b r) y (EuclideanSpace.single i 1) i) (openSquare x S) :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
        (h.clm_apply continuousOn_const)
    exact (hc 0).add (hc 1)
  have int1 : Integrable fun y => divergence (residual η b r) y * f y := by
    have hs : tsupport (fun y => divergence (residual η b r) y * f y) ⊆ tsupport f :=
      tsupport_mul_subset_right
    refine Continuous.integrable_of_hasCompactSupport ?_
      (hf.compact.of_isClosed_subset (isClosed_tsupport _) hs)
    exact (hdiv.mul hf1.continuous.continuousOn).continuous_of_tsupport_subset hU
      (hs.trans hf.support)
  refine ⟨by rw [e1]; exact int1.const_mul _, ?_⟩
  have hfd : Integrable fun y => ‖∇ f y‖ := by
    simp only [Basic.norm_gradient_eq]
    exact ((hf1.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
      (hf.compact.fderiv ℝ)).norm
  have hbound : ‖∫ y, fderiv ℝ f y (residual η b r y)‖ ≤ ∫ y, δ / S * ‖∇ f y‖ := by
    refine norm_integral_le_of_norm_le (hfd.const_mul _) (.of_forall fun y => ?_)
    rw [Basic.norm_gradient_eq]
    by_cases hy : y ∈ openSquare x S
    · rw [mul_comm]
      exact ((fderiv ℝ f y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_residual_le hg hy) (norm_nonneg _))
    · rw [fderiv_of_notMem_tsupport ℝ fun h => hy (hf.support h)]; simp
  rw [integral_const_mul] at hbound
  rw [e1, integral_const_mul, integral_divergence_mul_test hU loc.contDiffOn hf, abs_mul,
    abs_neg, abs_of_nonneg (sq_nonneg r)]
  refine (mul_le_mul_of_nonneg_left hbound (sq_nonneg r)).trans_eq ?_
  ring

/-- `ψ_s(· - a)` is a test function in every set which contains `B_s(a)`. -/
lemma isTest_ringDensity (hR : Good.RingDensity.Stmt) {s : ℝ} (hs : 0 < s) {a : Plane}
    {U : Set Plane} (hU : ball a s ⊆ U) : IsTest U fun y => ringDensity s (y - a) := by
  have ht := (hR s hs).1
  have hsub : tsupport (fun y => ringDensity s (y - a)) ⊆ (fun y => y - a) ⁻¹' tsupport
      (ringDensity s) :=
    tsupport_comp_subset_preimage (ringDensity s) (f := fun y : Plane => y - a) (by fun_prop)
  refine ⟨ht.contDiff.comp (contDiff_id.sub contDiff_const), ?_, fun y hy => hU ?_⟩
  · exact ht.compact.comp_homeomorph (Homeomorph.subRight a)
  · have h := ht.support (hsub hy)
    rw [mem_ball, dist_eq_norm]
    simpa [annulus] using h.2

/-- `∫ |∇ψ_s(· - a)| = s⁻¹ ∫ |∇ψ_1|`. -/
lemma integral_norm_gradient_ring (hR : Good.RingDensity.Stmt) {s : ℝ} (hs : 0 < s) (a : Plane) :
    ∫ y, ‖∇ (fun z => ringDensity s (z - a)) y‖ =
      s⁻¹ * ∫ y, ‖fderiv ℝ (ringDensity 1) y‖ := by
  have h1 : ContDiff ℝ 1 (ringDensity 1) :=
    (hR 1 one_pos).1.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have e1 (y : Plane) : ‖∇ (fun z => ringDensity s (z - a)) y‖ =
      (s ^ 3)⁻¹ * ‖fderiv ℝ (ringDensity 1) (s⁻¹ • (y - a))‖ := by
    rw [Basic.norm_gradient_eq, fderiv_comp_sub a, ← norm_iteratedFDeriv_one,
      ← norm_iteratedFDeriv_one]
    exact norm_iteratedFDeriv_scaled (i := 1) hs h1 (funext (hR s hs).2.2.2.2) (y - a)
  simp only [e1]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun y => ‖fderiv ℝ (ringDensity 1) (s⁻¹ • y)‖) a,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun y => ‖fderiv ℝ (ringDensity 1) y‖) hs.le]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp

end DensityAux

open DensityAux

theorem Density.SmallAverage.proof_of (hL : Excess.LocalGauge.Stmt) (hR : Good.RingDensity.Stmt) :
    Density.SmallAverage.Stmt := by
  refine ⟨fun η σ r δ b x S hg f hf => (average_bound hL hg hf).2, ?_⟩
  set M : ℝ := ∫ y, ‖fderiv ℝ (ringDensity 1) y‖ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hD : 0 < 16 * M + 1 := by linarith
  refine ⟨(16 * M + 1)⁻¹, ⟨inv_pos.2 hD, inv_le_one_of_one_le₀ (by linarith)⟩,
    fun η σ r b x a S s hg hrs hsub => ?_⟩
  have hr := hg.length_pos
  have hS : 0 < S := hr.trans_le hg.length_le
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hrs
  have hf := isTest_ringDensity hR hs hsub
  obtain ⟨hint, hb⟩ := average_bound hL hg hf
  have hone : ∫ y, ringDensity s (y - a) = 1 := by
    rw [integral_sub_right_eq_self (ringDensity s) a]
    exact (hR s hs).2.2.2.1
  have hfi : Integrable fun y => ringDensity s (y - a) :=
    hf.contDiff.continuous.integrable_of_hasCompactSupport hf.compact
  have hsplit : ∫ y, density η b r y * ringDensity s (y - a) =
      (∫ y, (density η b r y - 1) * ringDensity s (y - a)) + 1 := by
    calc ∫ y, density η b r y * ringDensity s (y - a)
        = ∫ y, ((density η b r y - 1) * ringDensity s (y - a) + ringDensity s (y - a)) := by
          congr 1
          funext y
          ring
      _ = (∫ y, (density η b r y - 1) * ringDensity s (y - a)) +
          ∫ y, ringDensity s (y - a) := integral_add hint hfi
      _ = _ := by rw [hone]
  rw [integral_norm_gradient_ring hR hs a, ← hM] at hb
  have hsmall : (16 * M + 1)⁻¹ * (r ^ 2 / S) * (s⁻¹ * M) ≤ 1 / 2 := by
    have h1 : r ^ 2 / S * s⁻¹ ≤ 8 := by
      rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
      have h2 : r * (r / 8) ≤ S * s := mul_le_mul hg.length_le hrs (by positivity) hS.le
      nlinarith
    have h3 : (16 * M + 1)⁻¹ * (8 * M) ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hD]; linarith
    calc (16 * M + 1)⁻¹ * (r ^ 2 / S) * (s⁻¹ * M)
        = (16 * M + 1)⁻¹ * (r ^ 2 / S * s⁻¹ * M) := by ring
      _ ≤ (16 * M + 1)⁻¹ * (8 * M) := by gcongr
      _ ≤ 1 / 2 := h3
  have h := abs_le.1 (hb.trans hsmall)
  rw [hsplit]
  constructor <;> linarith [h.1, h.2]

end PlanarDrift
