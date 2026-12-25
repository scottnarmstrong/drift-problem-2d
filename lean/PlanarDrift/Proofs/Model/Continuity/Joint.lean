module

public import PlanarDrift.Defs.Space
public import PlanarDrift.Defs.Sobolev
import PlanarDrift.Proofs.Model.SetupSpace
import PlanarDrift.Proofs.Bg.Kernels.ConvBounded
import PlanarDrift.Proofs.Bg.Spaces.Test
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Tools for `Model.Continuous` and `Killed.Continuous` (`u.model.cont`): continuity in the drift
and the point together from continuity in the drift and a common modulus of continuity; from weak
convergence and a common modulus to convergence at a point; convergence of gradients; convolutions
of a fixed kernel with a bounded function of the drift. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.ModelCont

/-- A sequence of drifts which converges has a subsequence which converges almost everywhere, so a
sequence of quantities converges if it does so for drifts which converge almost everywhere. -/
theorem tendsto_of_ae_seq {X : Type*} [TopologicalSpace X] {bs : ℕ → Drift} {b : Drift}
    (hb : Tendsto bs atTop (𝓝 b)) {F : ℕ → X} {a : X}
    (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      (∀ᵐ x, Tendsto (fun n => bs (k n) x) atTop (𝓝 (b x))) →
      Tendsto (fun n => F (k n)) atTop (𝓝 a)) : Tendsto F atTop (𝓝 a) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h1 : Tendsto (fun n => (bs (ns n)).toLp) atTop (𝓝 b.toLp) :=
    (Drift.isometry_toLp.continuous.tendsto b).comp (hb.comp hns)
  obtain ⟨ms, hm, hms⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  rw [ae_driftWeight] at hms
  refine ⟨ms, h _ (hns.comp hm.tendsto_atTop) ?_⟩
  filter_upwards [hms, b.value_ae_eq, ae_all_iff.2 fun n => (bs (ns n)).value_ae_eq]
    with x hx hb hun
  rw [hb]
  exact hx.congr fun n => (hun _).symm

/-- Continuity in both variables. -/
theorem continuousOn_joint {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    {F : X → Plane → E} {U : Set Plane} (h1 : ∀ x ∈ U, Continuous fun b => F b x)
    (h2 : ∀ x ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ b y, dist y x < δ → dist (F b y) (F b x) < ε) :
    ContinuousOn (fun q : X × Plane => F q.1 q.2) (univ ×ˢ U) := by
  rintro ⟨b, x⟩ ⟨-, hx⟩
  refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, h3⟩ := h2 x hx (ε / 2) (by positivity)
  have h4 := Metric.tendsto_nhds.1 ((h1 x hx).tendsto b) (ε / 2) (by positivity)
  filter_upwards [(continuous_fst.tendsto (b, x)).eventually h4,
    (continuous_snd.tendsto (b, x)).eventually (Metric.ball_mem_nhds x hδ)] with q hq1 hq2
  calc dist (F q.1 q.2) (F b x) ≤ _ := dist_triangle _ (F q.1 x) _
    _ < ε / 2 + ε / 2 := add_lt_add (h3 _ _ hq2) hq1
    _ = ε := by ring

theorem continuous_joint {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    {F : X → Plane → E} (h1 : ∀ x, Continuous fun b => F b x)
    (h2 : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ b y, dist y x < δ → dist (F b y) (F b x) < ε) :
    Continuous fun q : X × Plane => F q.1 q.2 := by
  have h := continuousOn_joint (U := univ) (fun x _ => h1 x) fun x _ => h2 x
  rwa [univ_prod_univ, continuousOn_univ] at h

/-- Weak convergence to zero and a common modulus of continuity at `x` give convergence at `x`. -/
theorem tendsto_zero_of_weak {U : Set Plane} (hU : IsOpen U) {x : Plane} (hx : x ∈ U)
    {d : ℕ → Plane → ℝ} (hd : ∀ n, ContinuousOn (d n) U)
    (h1 : ∀ φ, IsTest U φ → Tendsto (fun n => ∫ y in U, d n y * φ y) atTop (𝓝 0))
    (h2 : ∀ ε > 0, ∃ δ > 0, ∀ n y, dist y x < δ → |d n y - d n x| ≤ ε) :
    Tendsto (fun n => d n x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, h3⟩ := h2 (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h4⟩ := Metric.isOpen_iff.1 hU x hx
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  let φ : ContDiffBump x := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hsub : tsupport φ ⊆ Metric.ball x δ := by
    rw [φ.tsupport_eq]
    exact Metric.closedBall_subset_ball (half_lt_self hδ0)
  have hφ : IsTest U φ := ⟨φ.contDiff, φ.hasCompactSupport,
    (hsub.trans (Metric.ball_subset_ball (min_le_right _ _))).trans h4⟩
  have hI : ∫ y in U, φ y = ∫ y, φ y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hφ.eq_zero_of_notMem hy
  have hpos : 0 < ∫ y, φ y := φ.integral_pos
  have hφi : Integrable φ (volume.restrict U) := φ.integrable.restrict
  have h5 := Metric.tendsto_nhds.1 (h1 φ hφ) (ε / 2 * ∫ y, φ y) (by positivity)
  filter_upwards [h5] with n hn
  rw [Real.dist_eq, sub_zero] at hn ⊢
  have hdi : Integrable (fun y => d n y * φ y) (volume.restrict U) := by
    have h6 : Continuous fun y => d n y * φ y := by
      refine continuous_iff_continuousAt.2 fun y => ?_
      by_cases hy : y ∈ U
      · exact ((hd n).continuousAt (hU.mem_nhds hy)).mul φ.continuous.continuousAt
      · have h7 : (fun y => d n y * φ y) =ᶠ[𝓝 y] fun _ => 0 := by
          have h8 : y ∉ tsupport φ := fun h => hy (hφ.support h)
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h8] with z hz
          rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
        exact continuousAt_const.congr h7.symm
    exact (h6.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left).restrict
  have h6 : d n x * ∫ y, φ y = (∫ y in U, d n y * φ y) - ∫ y in U, (d n y - d n x) * φ y := by
    simp_rw [sub_mul]
    rw [integral_sub hdi (hφi.const_mul _), integral_const_mul, hI]
    ring
  have h7 : |∫ y in U, (d n y - d n x) * φ y| ≤ ε / 2 * ∫ y, φ y := by
    rw [← hI, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hφi.const_mul _) (.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg φ.nonneg]
    by_cases hy : y ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_right
        (h3 n y ((hsub hy).trans_le (min_le_left _ _))) φ.nonneg
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]
  have h8 : |d n x| * ∫ y, φ y < ε * ∫ y, φ y := by
    rw [← abs_of_pos hpos, ← abs_mul, h6, abs_of_pos hpos]
    refine (abs_sub _ _).trans_lt ?_
    linarith
  exact lt_of_mul_lt_mul_right h8 hpos.le

/-- If differentiable functions converge at every point and their gradients have a common modulus of
continuity at `x`, then the gradients converge at `x`. -/
theorem tendsto_gradient {d : ℕ → Plane → ℝ} {d₀ : Plane → ℝ} (hd : ∀ n, Differentiable ℝ (d n))
    (hd₀ : Differentiable ℝ d₀) {x : Plane}
    (h1 : ∀ y, Tendsto (fun n => d n y) atTop (𝓝 (d₀ y)))
    (h2 : ∀ ε > 0, ∃ δ > 0, ∀ y, dist y x < δ →
      (∀ n, ‖∇ (d n) y - ∇ (d n) x‖ ≤ ε) ∧ ‖∇ d₀ y - ∇ d₀ x‖ ≤ ε) :
    Tendsto (fun n => ∇ (d n) x) atTop (𝓝 (∇ d₀ x)) := by
  suffices h : ∀ v : Plane, ‖v‖ = 1 →
      Tendsto (fun n => ⟪∇ (d n) x, v⟫) atTop (𝓝 ⟪∇ d₀ x, v⟫) by
    have h3 : Tendsto (fun n => (EuclideanSpace.equiv (Fin 2) ℝ) (∇ (d n) x)) atTop
        (𝓝 ((EuclideanSpace.equiv (Fin 2) ℝ) (∇ d₀ x))) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      have h4 := h (EuclideanSpace.single i 1) (by simp)
      have e (p : Plane) : ⟪p, EuclideanSpace.single i 1⟫ = p i := by
        simp [EuclideanSpace.inner_single_right]
      simp only [e] at h4
      exact h4
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _).comp h3
  intro v hv
  have key (f : Plane → ℝ) (hf : Differentiable ℝ f) {δ ε : ℝ} (hδ : 0 < δ)
      (h : ∀ y, dist y x < δ → ‖∇ f y - ∇ f x‖ ≤ ε) :
      |f (x + (δ / 2) • v) - f x - δ / 2 * ⟪∇ f x, v⟫| ≤ ε * (δ / 2) := by
    have h3 := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := f) (f' := fderiv ℝ f) (φ := fderiv ℝ f x) (C := ε) (y := x + (δ / 2) • v) (x := x)
      (fun y _ => (hf y).hasFDerivAt.hasFDerivWithinAt) (fun y hy => ?_)
      (Metric.mem_ball_self hδ) ?_
    · have e : ⟪∇ f x, v⟫ = fderiv ℝ f x v := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [e]
      simpa [norm_smul, hv, abs_of_pos hδ] using h3
    · have h4 := h y hy
      rwa [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map] at h4
    · simp [norm_smul, hv, abs_of_pos hδ]
      linarith
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h3⟩ := h2 (ε / 4) (by positivity)
  have h4 : Tendsto (fun n => (d n (x + (δ / 2) • v) - d n x) - (d₀ (x + (δ / 2) • v) - d₀ x))
      atTop (𝓝 0) := by
    simpa using ((h1 (x + (δ / 2) • v)).sub (h1 x)).sub
      (tendsto_const_nhds (x := d₀ (x + (δ / 2) • v) - d₀ x))
  filter_upwards [Metric.tendsto_nhds.1 h4 (ε / 4 * (δ / 2)) (by positivity)] with n hn
  have h5 := key (d n) (hd n) hδ fun y hy => (h3 y hy).1 n
  have h6 := key d₀ hd₀ hδ fun y hy => (h3 y hy).2
  rw [Real.dist_eq] at hn ⊢
  rw [sub_zero] at hn
  have h7 : δ / 2 * |⟪∇ (d n) x, v⟫ - ⟪∇ d₀ x, v⟫| < δ / 2 * ε := by
    rw [← abs_of_pos (half_pos hδ), ← abs_mul, abs_of_pos (half_pos hδ), abs_lt]
    rw [abs_le] at h5 h6
    rw [abs_lt] at hn
    constructor <;> nlinarith [mul_pos hδ hε]
  exact lt_of_mul_lt_mul_left h7 (half_pos hδ).le

/-- The translations of an integrable kernel: a common modulus of continuity for the convolutions
with functions which are bounded by `B`. -/
theorem exists_conv_modulus {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] E →L[ℝ] G) (hL : ∀ k e, ‖L k e‖ ≤ ‖k‖ * ‖e‖) {K : Plane → F} (hK : Integrable K)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ h : Plane → E, AEStronglyMeasurable h volume →
      (∀ᵐ x, ‖h x‖ ≤ B) → ∀ x y, dist y x < δ →
        dist (∫ z, L (K (y - z)) (h z)) (∫ z, L (K (x - z)) (h z)) < ε := by
  obtain ⟨δ, hδ, H⟩ := Metric.tendsto_nhds_nhds.1 (Kernels.tendsto_translate hK) (ε / (|B| + 1))
    (by positivity)
  refine ⟨δ, hδ, fun h hm hB x y hxy => ?_⟩
  have hi (x : Plane) := ((Kernels.conv_bounded L hL hK hm hB).2 x).1
  have h1 := H (x := y - x) (by simpa [dist_eq_norm] using hxy)
  rw [Real.dist_eq, sub_zero] at h1
  rw [dist_eq_norm, ← integral_sub (hi y) (hi x)]
  have e : ∫ z, ‖K (y - z) - K (x - z)‖ = ∫ z, ‖K (y - x - z) - K (0 - z)‖ := by
    rw [← integral_add_right_eq_self (μ := volume) (fun z => ‖K (y - z) - K (x - z)‖) x]
    congr 1; ext z; congr 2 <;> congr 1 <;> abel
  have h2 : ‖∫ z, (L (K (y - z)) (h z) - L (K (x - z)) (h z))‖ ≤
      |B| * ∫ z, ‖K (y - z) - K (x - z)‖ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (((hK.comp_sub_left y).sub (hK.comp_sub_left x)).norm.const_mul _) (hB.mono fun z hz => ?_)
    rw [← sub_apply, ← map_sub, mul_comm]
    exact (hL _ _).trans (mul_le_mul_of_nonneg_left (hz.trans (le_abs_self B)) (norm_nonneg _))
  refine h2.trans_lt ?_
  rw [e]
  calc |B| * ∫ z, ‖K (y - x - z) - K (0 - z)‖ ≤ |B| * (ε / (|B| + 1)) := by
        gcongr
        exact (le_abs_self _).trans h1.le
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg B]

/-- Dominated convergence for convolutions. -/
theorem tendsto_conv {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] E →L[ℝ] G) (hL : ∀ k e, ‖L k e‖ ≤ ‖k‖ * ‖e‖) {K : Plane → F} (hK : Integrable K)
    {B : ℝ} {h : ℕ → Plane → E} {h₀ : Plane → E} (hm : ∀ n, AEStronglyMeasurable (h n) volume)
    (hB : ∀ n, ∀ᵐ x, ‖h n x‖ ≤ B) (hh : ∀ᵐ x, Tendsto (fun n => h n x) atTop (𝓝 (h₀ x)))
    (x : Plane) : Tendsto (fun n => ∫ z, L (K (x - z)) (h n z)) atTop
      (𝓝 (∫ z, L (K (x - z)) (h₀ z))) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖K (x - z)‖ * B)
    (fun n => ((Kernels.conv_bounded L hL hK (hm n) (hB n)).2 x).1.aestronglyMeasurable)
    ((hK.comp_sub_left x).norm.mul_const B) (fun n => (hB n).mono fun z hz => ?_)
    (hh.mono fun z hz => ((L (K (x - z))).continuous.tendsto _).comp hz)
  exact (hL _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

/-- The convolution of a fixed kernel with a bounded function which depends on the drift. -/
theorem continuous_conv {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] E →L[ℝ] G) (hL : ∀ k e, ‖L k e‖ ≤ ‖k‖ * ‖e‖) {K : Plane → F} (hK : Integrable K)
    {B : ℝ} {h : Drift → Plane → E} (hm : ∀ b, AEStronglyMeasurable (h b) volume)
    (hB : ∀ b, ∀ᵐ x, ‖h b x‖ ≤ B)
    (hh : ∀ (bs : ℕ → Drift) (b : Drift), (∀ᵐ x, Tendsto (fun n => bs n x) atTop (𝓝 (b x))) →
      ∀ᵐ x, Tendsto (fun n => h (bs n) x) atTop (𝓝 (h b x))) :
    Continuous fun q : Drift × Plane => ∫ z, L (K (q.2 - z)) (h q.1 z) := by
  refine continuous_joint (F := fun b x => ∫ z, L (K (x - z)) (h b z)) (fun x => ?_)
    fun x ε hε => ?_
  · exact Drift.continuous_of_ae fun bs b hb =>
      tendsto_conv L hL hK (fun n => hm _) (fun n => hB _) (hh bs b hb) x
  · obtain ⟨δ, hδ, H⟩ := exists_conv_modulus L hL hK B hε
    exact ⟨δ, hδ, fun b y hy => H (h b) (hm b) (hB b) x y hy⟩

end PlanarDrift.ModelCont
