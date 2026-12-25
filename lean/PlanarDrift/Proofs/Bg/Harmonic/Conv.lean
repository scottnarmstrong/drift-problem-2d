module

public import PlanarDrift.Proofs.Bg.Basic.Laplacian
public import PlanarDrift.Defs.Sobolev
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Convolutions with a smooth kernel of compact support: bounds for the derivatives, the Laplacian,
and the exchange of two kernels. For `Bg.InteriorDerivatives` (§6.5). -/

public section

open MeasureTheory Set Filter Topology
open scoped Laplacian Convolution

namespace PlanarDrift.Harmonic

/-- The convolution of a kernel with values in a normed space and a real function. -/
@[expose] noncomputable def conv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : Plane → F) (g : Plane → ℝ) (x : Plane) : F := ∫ t, g t • κ (x - t)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Plane → F} {g : Plane → ℝ}

theorem conv_eq_convolution (κ : Plane → F) (g : Plane → ℝ) :
    conv κ g = κ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] g := by
  funext x
  rw [convolution_eq_swap]
  rfl

theorem conv_eq_lsmul (κ g : Plane → ℝ) :
    conv κ g = κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  funext x
  rw [convolution_eq_swap, conv]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp [mul_comm]

theorem integrable_conv (hc : HasCompactSupport κ) (hk : Continuous κ)
    (hg : LocallyIntegrable g) (x : Plane) : Integrable fun t => g t • κ (x - t) :=
  (hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ).flip hk hg x).integrable_swap

theorem contDiff_conv {n : ℕ∞} (hc : HasCompactSupport κ) (hk : ContDiff ℝ n κ)
    (hg : LocallyIntegrable g) : ContDiff ℝ n (conv κ g) := by
  rw [conv_eq_convolution]
  exact hc.contDiff_convolution_left _ hk hg

theorem fderiv_conv (hc : HasCompactSupport κ) (hk : ContDiff ℝ 1 κ)
    (hg : LocallyIntegrable g) : fderiv ℝ (conv κ g) = conv (fderiv ℝ κ) g := by
  funext x
  rw [conv_eq_convolution, (hc.hasFDerivAt_convolution_left _ hk hg x).fderiv, conv_eq_convolution]
  congr 1

private theorem norm_iteratedFDeriv_conv_le_aux (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (κ : Plane → F), HasCompactSupport κ →
    ContDiff ℝ (⊤ : ℕ∞) κ → LocallyIntegrable g → ∀ x, ‖iteratedFDeriv ℝ n (conv κ g) x‖ ≤
      ∫ t, |g t| * ‖iteratedFDeriv ℝ n κ (x - t)‖ := by
  induction n with
  | zero =>
    intro F _ _ _ κ hc hk hg x
    simp only [norm_iteratedFDeriv_zero]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_smul, Real.norm_eq_abs]
  | succ n ih =>
    intro F _ _ _ κ hc hk hg x
    have h := ih (Plane →L[ℝ] F) (fderiv ℝ κ) (hc.fderiv ℝ)
      (hk.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)) hg x
    rw [← fderiv_conv hc (hk.of_le (by exact_mod_cast le_top)) hg] at h
    simpa only [norm_iteratedFDeriv_fderiv] using h

/-- The derivatives of a convolution fall on the kernel. -/
theorem norm_iteratedFDeriv_conv_le [CompleteSpace F] (hc : HasCompactSupport κ)
    (hk : ContDiff ℝ (⊤ : ℕ∞) κ) (hg : LocallyIntegrable g) (n : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ n (conv κ g) x‖ ≤ ∫ t, |g t| * ‖iteratedFDeriv ℝ n κ (x - t)‖ :=
  norm_iteratedFDeriv_conv_le_aux n F κ hc hk hg x

/-- Two kernels can be exchanged. -/
theorem conv_conv_comm {κ η : Plane → ℝ} (hc : HasCompactSupport κ) (hk : Continuous κ)
    (hc' : HasCompactSupport η) (hk' : Continuous η) (hg : LocallyIntegrable g) :
    conv κ (conv η g) = conv η (conv κ g) := by
  have key : ∀ {κ η : Plane → ℝ}, HasCompactSupport κ → Continuous κ → HasCompactSupport η →
      Continuous η → conv κ (conv η g) = conv (conv κ η) g := by
    intro κ η hc hk hc' hk'
    funext x
    have hgn : LocallyIntegrable fun x => ‖g x‖ := fun x => (hg x).norm
    simp only [conv_eq_lsmul]
    refine (convolution_assoc _ _ _ _ (fun a b c => by simp [mul_assoc])
      hk.aestronglyMeasurable hk'.aestronglyMeasurable hg.aestronglyMeasurable
      (.of_forall fun y => hc.convolutionExists_left _ hk hk'.locallyIntegrable y)
      (.of_forall fun y => hc'.norm.convolutionExists_left _ hk'.norm hgn y) ?_).symm
    exact hc.norm.convolutionExists_left _ hk.norm
      (hc'.norm.continuous_convolution_left _ hk'.norm hgn).locallyIntegrable x
  have hcomm : conv κ η = conv η κ := by
    funext x
    rw [conv_eq_lsmul, convolution_def, conv]
    simp only [ContinuousLinearMap.lsmul_apply]
  rw [key hc hk hc' hk', key hc' hk' hc hk, hcomm]

private theorem fderiv_comp_const_sub {f : Plane → F} (hf : Differentiable ℝ f) (x : Plane) :
    (fderiv ℝ fun t => f (x - t)) = fun t => -fderiv ℝ f (x - t) := by
  funext t
  have h : HasFDerivAt (fun t => f (x - t)) _ t :=
    (hf (x - t)).hasFDerivAt.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).const_sub x)
  rw [h.fderiv]
  ext v
  simp

theorem laplacian_comp_const_sub {κ : Plane → ℝ} (hk : ContDiff ℝ 2 κ) (x t : Plane) :
    Δ (fun t => κ (x - t)) t = Δ κ (x - t) := by
  have h1 : Differentiable ℝ κ := hk.differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ κ) :=
    (hk.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : (fderiv ℝ fun t => -fderiv ℝ κ (x - t)) t = fderiv ℝ (fderiv ℝ κ) (x - t) := by
    have := congrFun (fderiv_comp_const_sub h2 x) t
    rw [fderiv_fun_neg, this, neg_neg]
  rw [Basic.laplacian_eq_sum, Basic.laplacian_eq_sum, fderiv_comp_const_sub h1, e]

private theorem fderiv_fderiv_apply {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (x v : Plane) :
    fderiv ℝ (fderiv ℝ f) x v v = fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

private theorem fderiv_conv_apply {κ : Plane → ℝ} (hc : HasCompactSupport κ)
    (hk : ContDiff ℝ 1 κ) (hg : LocallyIntegrable g) (x v : Plane) :
    fderiv ℝ (conv κ g) x v = conv (fun z => fderiv ℝ κ z v) g x := by
  rw [fderiv_conv hc hk hg, conv, ContinuousLinearMap.integral_apply
    (integrable_conv (hc.fderiv ℝ) (hk.continuous_fderiv (by norm_num)) hg x)]
  rfl

theorem laplacian_conv {κ : Plane → ℝ} (hc : HasCompactSupport κ) (hk : ContDiff ℝ 2 κ)
    (hg : LocallyIntegrable g) (x : Plane) : Δ (conv κ g) x = conv (Δ κ) g x := by
  have hk1 : ∀ v, ContDiff ℝ 1 fun z => fderiv ℝ κ z v := fun v =>
    (hk.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hc1 : ∀ v, HasCompactSupport fun z => fderiv ℝ κ z v := fun v => hc.fderiv_apply ℝ v
  have hk0 : ContDiff ℝ 1 κ := hk.of_le (by norm_num)
  have hcg : ContDiff ℝ 2 (conv κ g) := contDiff_conv (n := 2) hc hk hg
  have e : ∀ v : Plane, fderiv ℝ (fderiv ℝ (conv κ g)) x v v =
      conv (fun z => fderiv ℝ (fderiv ℝ κ) z v v) g x := fun v => by
    rw [fderiv_fderiv_apply hcg, funext fun y => fderiv_conv_apply hc hk0 hg y v,
      fderiv_conv_apply (hc1 v) (hk1 v) hg]
    simp only [fderiv_fderiv_apply hk]
  have hi : ∀ v : Plane, Integrable fun t => g t • fderiv ℝ (fderiv ℝ κ) (x - t) v v := fun v => by
    simp only [fderiv_fderiv_apply hk]
    exact integrable_conv ((hc1 v).fderiv_apply ℝ v)
      (((hk1 v).continuous_fderiv (by norm_num)).clm_apply continuous_const) hg x
  rw [Basic.laplacian_eq_sum]
  simp only [e, conv]
  rw [← integral_finsetSum _ fun i _ => hi _]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [Basic.laplacian_eq_sum, Finset.smul_sum]

/-- The mollification of a weak solution of `Δu = μu` is a solution where the kernel does not leave
the open set. -/
theorem laplacian_conv_of_weak {U : Set Plane} {μ : ℝ} {u : Plane → ℝ} (hU : IsOpen U)
    (hu : LocallyIntegrable (U.indicator u))
    (h : ∀ φ, IsTest U φ → ∫ x in U, u x * (Δ φ x - μ * φ x) = 0) {κ : Plane → ℝ} {ρ : ℝ}
    (hk : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : tsupport κ ⊆ Metric.closedBall 0 ρ) {x : Plane}
    (hx : Metric.closedBall x ρ ⊆ U) :
    Δ (conv κ (U.indicator u)) x = μ * conv κ (U.indicator u) x := by
  have hc : HasCompactSupport κ := (isCompact_closedBall 0 ρ).of_isClosed_subset
    (isClosed_tsupport κ) hs
  have hk2 : ContDiff ℝ 2 κ := contDiff_infty.1 hk 2
  have hφ : IsTest U fun t => κ (x - t) := by
    refine ⟨hk.comp (contDiff_const.sub contDiff_id), hc.comp_homeomorph (Homeomorph.subLeft x),
      fun t ht => hx ?_⟩
    have h1 := hs (tsupport_comp_subset_preimage κ (Homeomorph.subLeft x).continuous ht)
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    simpa using h1
  have hlc : Continuous (Δ κ) := by
    have h2 : ContDiff ℝ 1 (fderiv ℝ κ) := hk2.fderiv_right (by norm_num)
    have e : Δ κ = fun x => ∑ i : Fin 2, fderiv ℝ (fderiv ℝ κ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := funext (Basic.laplacian_eq_sum κ)
    have h3 := h2.continuous_fderiv (by norm_num)
    rw [e]
    fun_prop
  have hls : HasCompactSupport (Δ κ) := by
    refine hc.mono' fun z hz => ?_
    by_contra hz'
    have : κ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
    refine hz ?_
    rw [(InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds, InnerProductSpace.laplacian_const]
    rfl
  have i1 := integrable_conv hls hlc hu x
  have i2 := integrable_conv hc hk.continuous hu x
  rw [laplacian_conv hc hk2 hu x, ← sub_eq_zero, conv, conv, ← integral_const_mul,
    ← integral_sub i1 (i2.const_mul μ), ← h _ hφ, ← integral_indicator hU.measurableSet]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [laplacian_comp_const_sub hk2]
  by_cases ht : t ∈ U
  · simp only [indicator_of_mem ht, smul_eq_mul]; ring
  · simp [indicator_of_notMem ht]

end PlanarDrift.Harmonic
