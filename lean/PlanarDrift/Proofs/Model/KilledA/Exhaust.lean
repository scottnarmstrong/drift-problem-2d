module

public import PlanarDrift.Proofs.Model.KilledA.Rate
public import PlanarDrift.Proofs.Bg.SpacesNew.Dominated

/-! The second limit of choice 3 in : the closed sets `innerSet U n` increase
to the open set `U`, and the limits of large rates increase to the solution in `H¹₀(U)`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

open DirichletAux

variable {α β H θ : ℝ} {b : Plane → Plane}

theorem isClosed_innerSet (U : Set Plane) (n : ℕ) : IsClosed (innerSet U n) := by
  have : innerSet U n = ⋂ y ∈ Uᶜ, {x | 1 / ((n : ℝ) + 1) ≤ dist x y} := by
    ext x
    simp [innerSet]
  rw [this]
  exact isClosed_biInter fun y _ =>
    isClosed_le continuous_const (continuous_id.dist continuous_const)

theorem innerSet_subset (U : Set Plane) (n : ℕ) : innerSet U n ⊆ U := fun x hx => by
  by_contra h
  have h1 := hx x h
  rw [dist_self] at h1
  exact absurd h1 (not_le.2 (by positivity))

theorem innerSet_monotone (U : Set Plane) : Monotone (innerSet U) := fun n m hnm x hx y hy =>
  (one_div_le_one_div_of_le (by positivity) (by simpa using hnm)).trans (hx y hy)

/-- A compact subset of `U` is in the interior of the inner sets, from some index on. -/
theorem eventually_subset_interior {U Q : Set Plane} (hU : IsOpen U) (hQ : IsCompact Q)
    (hQU : Q ⊆ U) : ∀ᶠ n in atTop, Q ⊆ interior (innerSet U n) := by
  obtain ⟨δ, hδ, h⟩ := hQ.exists_thickening_subset_open hU hQU
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : 1 / ((n : ℝ) + 1) ≤ δ / 2 :=
    (one_div_le_one_div_of_le (by positivity) (by simpa using hn)).trans hN.le
  refine (Metric.self_subset_thickening (half_pos hδ) Q).trans
    (interior_maximal (fun x hx y hy => ?_) Metric.isOpen_thickening)
  obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hx
  by_contra hlt
  refine hy (h (Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩))
  calc dist y z ≤ dist x y + dist x z := by rw [dist_comm x y]; exact dist_triangle _ _ _
    _ < δ := by linarith

/-- A function in `H¹(ℝ²)` which vanishes outside a closed subset of `U` is in `H¹₀(U)`. -/
theorem isH10_of_isClosed {U K : Set Plane} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    {v : Plane → ℝ} {p : Plane → Plane} (h : IsH1 univ v p) (h0 : ∀ x ∉ K, v x = 0) :
    IsH10 U v p := by
  let χ₀ : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ : ℕ → Plane → ℝ := fun n x => χ₀ (((n : ℝ) + 1)⁻¹ • x)
  have hn : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  have hχ0 : IsTest univ (χ₀ : Plane → ℝ) := ⟨χ₀.contDiff, χ₀.hasCompactSupport, subset_univ _⟩
  have hχ : ∀ n, IsTest univ (χ n) := fun n =>
    ⟨χ₀.contDiff.comp (contDiff_const_smul _),
      χ₀.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero _ (hn n).ne'), subset_univ _⟩
  have hgr : ∀ n x, ∇ (χ n) x = ((n : ℝ) + 1)⁻¹ • ∇ (χ₀ : Plane → ℝ) (((n : ℝ) + 1)⁻¹ • x) := by
    intro n x
    refine PiLp.ext fun i => ?_
    rw [Spaces.gradient_apply, PiLp.smul_apply, Spaces.gradient_apply]
    have := fderiv_comp_smul (𝕜 := ℝ) (f := (χ₀ : Plane → ℝ)) (((n : ℝ) + 1)⁻¹) (x := x)
    rw [this]
    simp
  obtain ⟨M, hM⟩ := hχ0.continuous_gradient.bounded_above_of_compact_support
    hχ0.hasCompactSupport_gradient
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hv : MemLp v 2 volume := by simpa using h.memLp
  have hp : MemLp p 2 volume := by simpa using h.gradMemLp
  have hχv : ∀ n, IsH10 U (fun x => χ n x * v x) (fun x => χ n x • p x + v x • ∇ (χ n) x) := by
    intro n
    have hc : IsCompact (K ∩ tsupport (χ n)) := (hχ n).compact.isCompact.inter_left hK
    refine ((h.mul_smooth (hχ n)).mono hU (subset_univ _)).isH10_of_compact_support hU hc
      (inter_subset_left.trans hKU) fun x hx => ?_
    by_cases hxK : x ∈ K
    · rw [image_eq_zero_of_notMem_tsupport fun hxt => hx ⟨hxK, hxt⟩, zero_mul]
    · rw [h0 x hxK, mul_zero]
  have hχ1 : ∀ x, ∀ᶠ n in atTop, χ n x = 1 := fun x => by
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hxn
    refine χ₀.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hn n).le, inv_mul_le_iff₀
      (by positivity)]
    have : ‖x‖ ≤ n := Nat.ceil_le.1 hxn
    change ‖x‖ ≤ ((n : ℝ) + 1) * 1
    linarith
  have hχle : ∀ n x, |χ n x - 1| ≤ 1 := fun n x => by
    have h1 : 0 ≤ χ n x := χ₀.nonneg
    have h2 : χ n x ≤ 1 := χ₀.le_one
    rw [abs_le]
    constructor <;> linarith
  refine IsH10.of_tendsto hχv (hv.restrict U) (hp.restrict U) ?_ ?_
  · have t : Tendsto (fun n => eLpNorm (fun x => χ n x * v x - v x) 2 (volume.restrict U)) atTop
        (𝓝 0) := by
      refine Spaces.tendsto_eLpNorm_of_ae_tendsto_of_norm_le (p := v)
        (fun n => (((hχ n).continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable).sub
          hv.aestronglyMeasurable).restrict) (hv.restrict U) (fun n x => ?_)
        (.of_forall fun x => ?_)
      · rw [← sub_one_mul, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχle n x)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hχ1 x] with n hn
        rw [hn, one_mul, sub_self]
    exact t
  · have hpm := hp.aestronglyMeasurable
    have t1 : Tendsto (fun n => eLpNorm (fun x => χ n x • p x - p x) 2 (volume.restrict U)) atTop
        (𝓝 0) := by
      refine Spaces.tendsto_eLpNorm_of_ae_tendsto_of_norm_le (p := p)
        (fun n => (((hχ n).continuous.aestronglyMeasurable.smul hpm).sub hpm).restrict)
        (hp.restrict U) (fun n x => ?_) (.of_forall fun x => ?_)
      · have e : χ n x • p x - p x = (χ n x - 1) • p x := by rw [sub_smul, one_smul]
        rw [e, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχle n x)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hχ1 x] with n hn
        rw [hn, one_smul, sub_self]
    have hg : ∀ n x, ‖∇ (χ n) x‖ ≤ ((n : ℝ) + 1)⁻¹ * M := fun n x => by
      rw [hgr, norm_smul, Real.norm_of_nonneg (hn n).le]
      exact mul_le_mul_of_nonneg_left (hM _) (hn n).le
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have t2 : Tendsto (fun n => eLpNorm (fun x => v x • ∇ (χ n) x) 2 (volume.restrict U)) atTop
        (𝓝 0) := by
      refine Spaces.tendsto_eLpNorm_of_ae_tendsto_of_norm_le (p := fun x => M * v x)
        (fun n => (hv.aestronglyMeasurable.smul
          (hχ n).continuous_gradient.aestronglyMeasurable).restrict)
        ((hv.const_mul M).restrict U) (fun n x => ?_) (.of_forall fun x => ?_)
      · rw [norm_smul, norm_mul, Real.norm_of_nonneg hM0, mul_comm]
        refine mul_le_mul_of_nonneg_right ((hg n x).trans ?_) (norm_nonneg _)
        exact mul_le_of_le_one_left hM0 (inv_le_one_of_one_le₀ (by simp))
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        have t3 : Tendsto (fun n : ℕ => ‖v x‖ * (((n : ℝ) + 1)⁻¹ * M)) atTop (𝓝 0) := by
          simpa using (hlim.mul_const M).const_mul ‖v x‖
        refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) t3
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hg n x) (norm_nonneg _)
    refine (Spaces.tendsto_eLpNorm_add one_le_two t1 t2).congr fun n => ?_
    congr 1
    funext x
    simp only [Pi.add_apply]
    abel

end PlanarDrift.KilledAux
