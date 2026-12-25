module

public import PlanarDrift.Statements.Bg.Kernels
public import PlanarDrift.Proofs.Bg.Mean.Cells
import PlanarDrift.Proofs.Bg.Harmonic.PeriodicPoisson
import PlanarDrift.Proofs.Bg.Kernels.ResolventUnique
import Mathlib.MeasureTheory.Function.Floor
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The convolution of the kernel of `(θ-Δ)⁻¹` with a periodic function of mean zero, §5.1: it
is bounded with its gradient uniformly in `θ ≤ 1`. If `f = ΔM`, then `(θ-Δ)⁻¹f = θ(θ-Δ)⁻¹M - M`. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.SmallB

/-- The convolution with the kernel of `(θ-Δ)⁻¹`. -/
@[expose] noncomputable def yconv (θ : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, yukawa θ (x - y) * f y

theorem yconv_facts {θ : ℝ} (hθ : 0 < θ) {f : Plane → ℝ} {B : ℝ}
    (hf : AEStronglyMeasurable f volume) (hB : ∀ x, |f x| ≤ B) :
    ContDiff ℝ 1 (yconv θ f) ∧ (∀ x, |yconv θ f x| ≤ B / θ) ∧
      ∀ x, ‖fderiv ℝ (yconv θ f) x‖ ≤ B * (Real.pi / 2 / √θ) := by
  obtain ⟨h1, h2, _, h4, _⟩ := (Bg.YukawaConv.proof θ hθ).1 f (yconv θ f) B hf (.of_forall hB)
    fun x => rfl
  exact ⟨h1, h2, fun x => (Basic.norm_gradient_eq _ x).symm.trans_le (h4 x)⟩

private theorem compact_laplacian {φ : Plane → ℝ} (hφ : IsTest univ φ) :
    HasCompactSupport (Δ φ) := by
  refine hφ.compact.mono' fun z hz => ?_
  by_contra hz'
  have : φ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
  refine hz ?_
  rw [(InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds, InnerProductSpace.laplacian_const]
  rfl

/-- The weak equation of the convolution, tested with the Laplacian. -/
private theorem yconv_weak {θ : ℝ} (hθ : 0 < θ) {f : Plane → ℝ} {B : ℝ}
    (hf : AEStronglyMeasurable f volume) (hB : ∀ x, |f x| ≤ B) {φ : Plane → ℝ}
    (hφ : IsTest univ φ) :
    θ * (∫ x, yconv θ f x * φ x) - ∫ x, yconv θ f x * Δ φ x = ∫ x, f x * φ x := by
  obtain ⟨h1, _, _, _, h5⟩ := (Bg.YukawaConv.proof θ hθ).1 f (yconv θ f) B hf (.of_forall hB)
    fun x => rfl
  have i1 : Integrable fun x => yconv θ f x * φ x :=
    (h1.continuous.mul hφ.contDiff.continuous).integrable_of_hasCompactSupport hφ.compact.mul_left
  have hg : Continuous (∇ (yconv θ f)) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (h1.continuous_fderiv one_ne_zero)
  have hg' : Continuous (∇ φ) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hφ.contDiff.continuous_fderiv (by simp))
  have i2 : Integrable fun x => ⟪∇ (yconv θ f) x, ∇ φ x⟫ := by
    refine (hg.inner hg').integrable_of_hasCompactSupport ((hφ.compact.fderiv ℝ).mono ?_)
    intro x hx h0
    refine hx ?_
    have : ∇ φ x = 0 := by rw [gradient, h0, map_zero]
    simp only [this, inner_zero_right]
  rw [← h5 φ hφ, integral_add (i1.const_mul θ) i2, integral_const_mul,
    Kernels.integral_inner_gradient_test h1 hφ]
  ring

/-- Periodic functions with mean zero. -/
theorem exists_periodic_bound : ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (f : Plane → ℝ), 0 < θ → θ ≤ 1 →
    Measurable f → (∀ x, |f x| ≤ 1) → (∀ x (k : Fin 2 → ℤ), f (x + latticePoint k) = f x) →
    ∫ x in unitCell, f x = 0 →
    ∀ x, |yconv θ f x| ≤ C ∧ ‖fderiv ℝ (yconv θ f) x‖ ≤ C := by
  obtain ⟨C₀, hP⟩ := Bg.PeriodicPoisson.proof
  set C := max C₀ 1 with hC
  have hC0 : 0 < C := lt_max_of_lt_right one_pos
  refine ⟨4 * C, by positivity, fun θ f hθ hθ1 hfm hf1 hfp hf0 => ?_⟩
  obtain ⟨M, hM, _, hMb, hMw⟩ := hP f 1 hfm hf1 hfp hf0
  have hMb1 (x : Plane) : |M x| ≤ C := (hMb x).1.trans (by simp [hC])
  have hMb2 (x : Plane) : ‖fderiv ℝ M x‖ ≤ C := by
    rw [← Basic.norm_gradient_eq]
    exact (hMb x).2.trans (by simp [hC])
  obtain ⟨v1, v2, _⟩ := yconv_facts hθ hfm.aestronglyMeasurable hf1
  have hMm := hM.continuous.aestronglyMeasurable (μ := (volume : Measure Plane))
  obtain ⟨w1, w2, w3⟩ := yconv_facts hθ hMm hMb1
  set u : Plane → ℝ := fun x => yconv θ f x - θ * yconv θ M x + M x with hu
  have huc : Continuous u := (v1.continuous.sub (continuous_const.mul w1.continuous)).add
    hM.continuous
  have hz : u = 0 := by
    have hub (x : Plane) : |u x| ≤ 1 / θ + θ * (C / θ) + C := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (v2 x) ?_))
        (hMb1 x))
      rw [abs_mul, abs_of_pos hθ]
      exact mul_le_mul_of_nonneg_left (w2 x) hθ.le
    have h := Bg.ResolventUnique.proof θ⁻¹ (1 / θ + θ * (C / θ) + C) u (by positivity)
      huc.aestronglyMeasurable (.of_forall fun x => (hub x).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))))
      fun φ hφ => ?_
    · exact (Continuous.ae_eq_iff_eq volume huc continuous_const).1 h
    have hLc := Basic.continuous_laplacian hφ.contDiff
    have hLs := compact_laplacian hφ
    have i1 {g : Plane → ℝ} (hg : Continuous g) : Integrable fun x => g x * φ x :=
      (hg.mul hφ.contDiff.continuous).integrable_of_hasCompactSupport hφ.compact.mul_left
    have i2 {g : Plane → ℝ} (hg : Continuous g) : Integrable fun x => g x * Δ φ x :=
      (hg.mul hLc).integrable_of_hasCompactSupport hLs.mul_left
    have key {g : Plane → ℝ} (hg : Continuous g) : ∫ x, g x * (φ x - θ⁻¹ * Δ φ x) =
        (∫ x, g x * φ x) - θ⁻¹ * ∫ x, g x * Δ φ x := by
      rw [← integral_const_mul, ← integral_sub (i1 hg) ((i2 hg).const_mul _)]
      exact integral_congr_ae (.of_forall fun x => by ring)
    have i3 {g : Plane → ℝ} (hg : Continuous g) :
        Integrable fun x => g x * (φ x - θ⁻¹ * Δ φ x) :=
      ((i1 hg).sub ((i2 hg).const_mul θ⁻¹)).congr (.of_forall fun x => by
        simp only [Pi.sub_apply]; ring)
    have e : ∫ x, u x * (φ x - θ⁻¹ * Δ φ x) =
        (∫ x, yconv θ f x * (φ x - θ⁻¹ * Δ φ x)) -
          θ * (∫ x, yconv θ M x * (φ x - θ⁻¹ * Δ φ x)) + ∫ x, M x * (φ x - θ⁻¹ * Δ φ x) := by
      have j1 := i3 v1.continuous
      have j2 := (i3 w1.continuous).const_mul θ
      rw [← integral_const_mul, ← integral_sub j1 j2]
      refine Eq.trans ?_ (integral_add (j1.sub j2) (i3 hM.continuous))
      exact integral_congr_ae (.of_forall fun x => by simp only [hu]; ring)
    have q1 := yconv_weak hθ hfm.aestronglyMeasurable hf1 hφ
    have q2 := yconv_weak hθ hMm hMb1 hφ
    have q3 := (Kernels.integral_inner_gradient_test hM hφ).symm.trans (hMw φ hφ)
    rw [e, key v1.continuous, key w1.continuous, key hM.continuous]
    field_simp
    linear_combination q1 - θ * q2 + q3
  have he : yconv θ f = fun x => θ * yconv θ M x - M x := by
    funext x
    have := congrFun hz x
    simp only [hu, Pi.zero_apply] at this
    linarith
  intro x
  constructor
  · rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hθ]
    have h1 := mul_le_mul_of_nonneg_left (w2 x) hθ.le
    rw [mul_div_cancel₀ _ hθ.ne'] at h1
    linarith [hMb1 x]
  · rw [he, fderiv_fun_sub ((w1.differentiable one_ne_zero x).const_mul θ)
      (hM.differentiable one_ne_zero x), fderiv_const_mul (w1.differentiable one_ne_zero x)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hθ.le]
    have h1 := mul_le_mul_of_nonneg_left (w3 x) hθ.le
    have h2 : θ * (C * (Real.pi / 2 / √θ)) = C * (Real.pi / 2) * √θ := by
      have hs := Real.sq_sqrt hθ.le
      have hs0 := Real.sqrt_pos.2 hθ
      field_simp
      rw [hs]
    have h3 : √θ ≤ 1 := Real.sqrt_le_one.2 hθ1
    have h4 : C * (Real.pi / 2) * √θ ≤ C * 2 * 1 := by
      have := Real.pi_le_four
      gcongr
      linarith
    linarith [hMb2 x]

/-- A function which is periodic almost everywhere agrees almost everywhere with a periodic one. -/
theorem exists_periodic {f : Plane → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (hp : ∀ k : Fin 2 → ℤ, ∀ᵐ x, f (x + latticePoint k) = f x) :
    ∃ g : Plane → ℝ, Measurable g ∧ (∀ x, |g x| ≤ B) ∧
      (∀ x (k : Fin 2 → ℤ), g (x + latticePoint k) = g x) ∧ g =ᵐ[volume] f := by
  have hm : Measurable fun x : Plane => latticePoint fun i => -⌊x i⌋ := by
    have h1 : Measurable fun x : Plane => fun i : Fin 2 => -⌊x i⌋ :=
      .of_eval fun i => ((by fun_prop : Measurable fun x : Plane => x i).floor).neg
    exact (measurable_of_countable latticePoint).comp h1
  refine ⟨fun x => f (x + latticePoint fun i => -⌊x i⌋), hf.comp (measurable_id.add hm),
    fun x => hB _, fun x k => ?_, ?_⟩
  · refine congrArg f ?_
    ext i
    simp only [latticePoint, PiLp.add_apply, Int.floor_add_intCast]
    push_cast
    ring
  · filter_upwards [ae_all_iff.2 hp] with x hx
    exact hx _

end PlanarDrift.SmallB
