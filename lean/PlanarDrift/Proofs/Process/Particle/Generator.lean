module

public import PlanarDrift.Defs.Particle
public import PlanarDrift.Proofs.Bg.Spaces.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import PlanarDrift.Proofs.Bg.Basic.Laplacian

/-! The function `generator η β φ = Δφ - η β·∇φ` for a test function `φ` and a measurable field
`β` with `|β| ≤ 1` (§1.1): it is measurable and bounded. Shifts, squares and cutoffs. Used for
all statements of `Statements/Process/`. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace Laplacian

namespace PlanarDrift.Particle

variable {η : ℝ} {β : Plane → Plane} {φ ψ : Plane → ℝ}

theorem continuous_gradient (h : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous (∇ φ) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (h.continuous_fderiv (by simp))

theorem measurable_generator (h : ContDiff ℝ (⊤ : ℕ∞) φ) (hβ : Measurable β) :
    Measurable (generator η β φ) := by
  have h1 := (Basic.continuous_laplacian h).measurable
  have h2 := (continuous_gradient h).measurable
  unfold generator
  exact h1.sub ((Measurable.inner hβ h2).const_mul η)

theorem abs_generator_le (hβ : ∀ x, ‖β x‖ ≤ 1) (x : Plane) :
    |generator η β φ x| ≤ |Δ φ x| + |η| * ‖∇ φ x‖ := by
  unfold generator
  refine (abs_sub _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
  exact mul_le_of_le_one_left (norm_nonneg _) (hβ x)

theorem hasCompactSupport_laplacian (h : HasCompactSupport φ) : HasCompactSupport (Δ φ) := by
  refine h.mono' fun x hx => ?_
  by_contra hx'
  refine hx ?_
  have h1 : φ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
  rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds]
  simp

/-- A bound for `Δφ` and `∇φ`, which bounds `generator η β φ` for all fields `β`. -/
theorem exists_bound (h : IsTest univ φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |φ x| ≤ C ∧ ‖∇ φ x‖ ≤ C ∧
    |Δ φ x| ≤ C := by
  obtain ⟨A, hA⟩ := h.compact.exists_bound_of_continuous h.continuous
  obtain ⟨B, hB⟩ := h.hasCompactSupport_gradient.exists_bound_of_continuous h.continuous_gradient
  obtain ⟨D, hD⟩ := (hasCompactSupport_laplacian h.compact).exists_bound_of_continuous
    (Basic.continuous_laplacian h.contDiff)
  refine ⟨|A| + |B| + |D|, by positivity, fun x => ⟨?_, ?_, ?_⟩⟩
  · have := hA x; rw [Real.norm_eq_abs] at this
    linarith [le_abs_self A, abs_nonneg B, abs_nonneg D]
  · linarith [hB x, le_abs_self B, abs_nonneg A, abs_nonneg D]
  · have := hD x; rw [Real.norm_eq_abs] at this
    linarith [le_abs_self D, abs_nonneg B, abs_nonneg A]

theorem exists_generator_bound (h : IsTest univ φ) (η : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ β : Plane → Plane, (∀ x, ‖β x‖ ≤ 1) → ∀ x, |generator η β φ x| ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_bound h
  exact ⟨C + |η| * C, by positivity, fun β hβ x => (abs_generator_le hβ x).trans
    (add_le_add (hb x).2.2 (mul_le_mul_of_nonneg_left (hb x).2.1 (abs_nonneg _)))⟩

theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (.of_forall h)

theorem integrable_generator (μ : Measure Plane) [IsFiniteMeasure μ] (h : IsTest univ φ)
    (hβ : Measurable β) (hβ1 : ∀ x, ‖β x‖ ≤ 1) : Integrable (generator η β φ) μ := by
  obtain ⟨C, _, hC⟩ := exists_generator_bound h η
  exact integrable_of_abs_le (measurable_generator h.contDiff hβ) (hC β hβ1)

theorem integrable_test (μ : Measure Plane) [IsFiniteMeasure μ] (h : IsTest univ φ) :
    Integrable φ μ := memLp_one_iff_integrable.1 (h.memLp 1 μ)

/-- `generator` at a point depends only on the function near the point. -/
theorem generator_congr {x : Plane} (h : φ =ᶠ[𝓝 x] ψ) :
    generator η β φ x = generator η β ψ x := by
  unfold generator gradient
  rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds, h.fderiv_eq]

/-! ### Products -/

theorem generator_mul (h : ContDiff ℝ (⊤ : ℕ∞) φ) (h' : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Plane) :
    generator η β (fun y => φ y * ψ y) x =
      φ x * generator η β ψ x + 2 * ⟪∇ φ x, ∇ ψ x⟫ + ψ x * generator η β φ x := by
  have h1 := Spaces.gradient_mul (h.differentiable (by simp) x) (h'.differentiable (by simp) x)
  unfold generator
  rw [Basic.laplacian_mul h h', h1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

theorem generator_add (h : ContDiff ℝ (⊤ : ℕ∞) φ) (h' : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Plane) :
    generator η β (φ + ψ) x = generator η β φ x + generator η β ψ x := by
  have h1 : ContDiffAt ℝ 2 φ x := (h.of_le (by simp)).contDiffAt
  have h2 : ContDiffAt ℝ 2 ψ x := (h'.of_le (by simp)).contDiffAt
  have h3 : ∇ (φ + ψ) x = ∇ φ x + ∇ ψ x := by
    unfold gradient
    rw [fderiv_add (h.differentiable (by simp) x) (h'.differentiable (by simp) x), map_add]
  unfold generator
  rw [h1.laplacian_add h2, h3, inner_add_right]
  ring

theorem generator_const_mul (h : ContDiff ℝ (⊤ : ℕ∞) φ) (c : ℝ) (x : Plane) :
    generator η β (fun y => c * φ y) x = c * generator η β φ x := by
  have h1 : ContDiffAt ℝ 2 φ x := (h.of_le (by simp)).contDiffAt
  have h2 : Δ (fun y => c * φ y) x = c * Δ φ x := InnerProductSpace.laplacian_smul c h1
  have h3 : ∇ (fun y => c * φ y) x = c • ∇ φ x := by
    unfold gradient
    rw [fderiv_const_mul (h.differentiable (by simp) x), map_smulₛₗ]
    simp
  unfold generator
  rw [h2, h3, inner_smul_right]
  ring

/-! ### Changes of variables -/

/-- The function `φ(s(y - x))`. -/
theorem isTest_comp (h : IsTest univ φ) (x : Plane) {s : ℝ} (hs : s ≠ 0) :
    IsTest univ (fun y => φ (s • (y - x))) := by
  refine ⟨h.contDiff.comp (by fun_prop), ?_, subset_univ _⟩
  exact h.compact.comp_homeomorph ((Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero s hs))

theorem fderiv_comp_affine (h : Differentiable ℝ φ) (x : Plane) (s : ℝ) (y : Plane) :
    fderiv ℝ (fun y => φ (s • (y - x))) y = s • fderiv ℝ φ (s • (y - x)) := by
  have h1 : HasFDerivAt (fun y : Plane => s • (y - x)) (s • ContinuousLinearMap.id ℝ Plane) y :=
    ((hasFDerivAt_id y).sub_const x).const_smul s
  have h2 := ((h _).hasFDerivAt.comp y h1).fderiv
  change fderiv ℝ (fun y => φ (s • (y - x))) y = _ at h2
  rw [h2]
  ext v
  simp

theorem gradient_comp_affine (h : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Plane) (s : ℝ) (y : Plane) :
    ∇ (fun y => φ (s • (y - x))) y = s • ∇ φ (s • (y - x)) := by
  unfold gradient
  rw [fderiv_comp_affine (h.differentiable (by simp)), map_smulₛₗ]
  simp

theorem laplacian_comp_affine (h : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Plane) (s : ℝ) (y : Plane) :
    Δ (fun y => φ (s • (y - x))) y = s ^ 2 * Δ φ (s • (y - x)) := by
  have e1 : Differentiable ℝ (fderiv ℝ φ) :=
    (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have h1 : fderiv ℝ (fun y => φ (s • (y - x))) = fun y => s • fderiv ℝ φ (s • (y - x)) :=
    funext fun y => fderiv_comp_affine (h.differentiable (by simp)) x s y
  have h0 : HasFDerivAt (fun y : Plane => s • (y - x)) (s • ContinuousLinearMap.id ℝ Plane) y :=
    ((hasFDerivAt_id y).sub_const x).const_smul s
  have h2 := (((e1 _).hasFDerivAt.comp y h0).const_smul s).fderiv
  simp only [Basic.laplacian_eq_sum, h1]
  have h3 : fderiv ℝ (fun y => s • fderiv ℝ φ (s • (y - x))) y =
    s • (fderiv ℝ (fderiv ℝ φ) (s • (y - x))).comp (s • ContinuousLinearMap.id ℝ Plane) := h2
  rw [h3]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- The bound of `generator` for the function `φ(s(y - x))`, for all fields and centres. -/
theorem exists_generator_affine_bound (h : IsTest univ φ) (η : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (β : Plane → Plane), (∀ x, ‖β x‖ ≤ 1) → ∀ (x : Plane) (s : ℝ) (y : Plane),
      |generator η β (fun y => φ (s • (y - x))) y| ≤ C * (s ^ 2 + |s|) := by
  obtain ⟨C, hC, hb⟩ := exists_bound h
  refine ⟨C * (1 + |η|), by positivity, fun β hβ x s y => (abs_generator_le hβ y).trans ?_⟩
  rw [laplacian_comp_affine h.contDiff, gradient_comp_affine h.contDiff, abs_mul, norm_smul,
    abs_of_nonneg (sq_nonneg s), Real.norm_eq_abs]
  have h1 : s ^ 2 * |Δ φ (s • (y - x))| ≤ s ^ 2 * C :=
    mul_le_mul_of_nonneg_left (hb _).2.2 (sq_nonneg s)
  have h2 : |η| * (|s| * ‖∇ φ (s • (y - x))‖) ≤ |η| * (|s| * C) := by
    gcongr; exact (hb _).2.1
  have h3 : 0 ≤ C * |s| := by positivity
  have h4 : 0 ≤ C * |η| * s ^ 2 := by positivity
  linarith

/-- A smooth cutoff: one in the unit disk, zero outside of the disk of radius two. -/
theorem exists_cutoff : ∃ χ : Plane → ℝ, IsTest univ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x, ‖x‖ ≤ 1 → χ x = 1) ∧ ∀ x, 2 ≤ ‖x‖ → χ x = 0 := by
  let f : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport, subset_univ _⟩, fun x => ⟨f.nonneg, f.le_one⟩,
    fun x hx => f.one_of_mem_closedBall (by simpa using hx), fun x hx => ?_⟩
  exact f.zero_of_le_dist (by simpa using hx)

end PlanarDrift.Particle
