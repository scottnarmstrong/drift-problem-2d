module

public import PlanarDrift.Statements.Bg.Harmonic
public import PlanarDrift.Proofs.Bg.Harmonic.PeriodicOp
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Real.Pi.Bounds
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! `Bg.PeriodicPoisson` (§5.1): `M = -∑_{n≥1} Tⁿf` with `T = (1-Δ)⁻¹`. The series and that of the
gradients converge uniformly, since `T` is a contraction on the bounded periodic functions with mean
zero, and `-Δ(f₁ + ⋯ + f_N) = f - f_N` for `fₙ = Tⁿf`. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.Harmonic

/-- The iterates `Tⁿ f`. -/
private noncomputable def iter (f : Plane → ℝ) (n : ℕ) : Plane → ℝ := resolve^[n] f

private theorem iter_succ (f : Plane → ℝ) (n : ℕ) : iter f (n + 1) = resolve (iter f n) :=
  Function.iterate_succ_apply' _ _ _

variable {f : Plane → ℝ} {B c : ℝ}

private theorem iter_prop (hc : ∀ z : Plane, ‖z‖ ≤ 4 → z ≠ 0 → c ≤ yukawa 1 z)
    (h : PerMeanZero f B) (n : ℕ) : PerMeanZero (iter f n) ((1 - c) ^ n * B) := by
  induction n with
  | zero => simpa [iter] using h
  | succ n ih =>
    rw [iter_succ, pow_succ', mul_assoc]
    exact ih.resolve hc

private theorem resolve_facts (h : PerMeanZero f B) : ContDiff ℝ 1 (resolve f) ∧
    (∀ x, ‖fderiv ℝ (resolve f) x‖ ≤ B * (Real.pi / 2)) ∧
    ∀ φ, IsTest univ φ → ∫ x, ⟪∇ (resolve f) x, ∇ φ x⟫ =
      (∫ x, f x * φ x) - ∫ x, resolve f x * φ x := by
  obtain ⟨h1, _, _, h4, h5⟩ := (Bg.YukawaConv.proof 1 one_pos).1 f (resolve f) B
    h.meas.aestronglyMeasurable (.of_forall h.bound) fun x => rfl
  refine ⟨h1, fun x => ?_, fun φ hφ => ?_⟩
  · rw [← Basic.norm_gradient_eq]
    simpa using h4 x
  · have i1 : Integrable fun x => resolve f x * φ x :=
      (h1.continuous.mul hφ.contDiff.continuous).integrable_of_hasCompactSupport
        hφ.compact.mul_left
    have hg : Continuous (∇ (resolve f)) :=
      (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (h1.continuous_fderiv one_ne_zero)
    have i2 : Integrable fun x => ⟪∇ (resolve f) x, ∇ φ x⟫ := by
      refine (hg.inner hφ.continuous_gradient).integrable_of_hasCompactSupport ?_
      exact hφ.hasCompactSupport_gradient.mono fun x hx h0 =>
        hx (by simp only [h0, inner_zero_right])
    have i3 : Integrable fun x => 1 * (resolve f x * φ x) + ⟪∇ (resolve f) x, ∇ φ x⟫ := by
      simp only [one_mul]
      exact i1.add i2
    rw [← h5 φ hφ, ← integral_sub i3 i1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [one_mul, add_sub_cancel_left]

end PlanarDrift.Harmonic

namespace PlanarDrift

open Harmonic

/-- The Poisson equation for periodic functions, §5.1. -/
theorem Bg.PeriodicPoisson.proof : Bg.PeriodicPoisson.Stmt := by
  obtain ⟨c, hc0, hc2, hc⟩ := exists_lower_bound
  have hr0 : 0 ≤ 1 - c := by linarith
  have hr1 : 1 - c < 1 := by linarith
  refine ⟨Real.pi / 2 / c, fun f B hfm hfB hfp hf0 => ?_⟩
  have h : PerMeanZero f B := ⟨hfm, hfB, hfp, hf0⟩
  have hB := h.nonneg
  have hπ : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  set u : ℕ → Plane → ℝ := fun n => iter f (n + 1) with hu
  have hit := iter_prop hc h
  have hub : ∀ n x, |u n x| ≤ (1 - c) ^ n * B := fun n x => by
    refine ((hit (n + 1)).bound x).trans (mul_le_mul_of_nonneg_right ?_ hB)
    exact pow_le_pow_of_le_one hr0 hr1.le n.le_succ
  have hfacts : ∀ n, ContDiff ℝ 1 (u n) ∧
      (∀ x, ‖fderiv ℝ (u n) x‖ ≤ (1 - c) ^ n * B * (Real.pi / 2)) ∧
      ∀ φ, IsTest univ φ → ∫ x, ⟪∇ (u n) x, ∇ φ x⟫ =
        (∫ x, iter f n x * φ x) - ∫ x, iter f (n + 1) x * φ x := fun n => by
    have := resolve_facts (hit n)
    simpa only [hu, iter_succ] using this
  have hgeo := (hasSum_geometric_of_lt_one hr0 hr1).mul_right B
  rw [sub_sub_cancel] at hgeo
  have hgeo' := hgeo.mul_right (Real.pi / 2)
  have hsum : ∀ x, Summable fun n => u n x := fun x =>
    Summable.of_norm_bounded hgeo.summable fun n => hub n x
  have hsm : ContDiff ℝ 1 fun x => ∑' n, u n x := by
    refine contDiff_tsum (v := fun _ n => (1 - c) ^ n * B * (Real.pi / 2)) (fun n => (hfacts n).1)
      (fun _ _ => hgeo'.summable) fun k n x hk => ?_
    have hk' : k ≤ 1 := by exact_mod_cast hk
    interval_cases k
    · rw [norm_iteratedFDeriv_zero]
      refine (hub n x).trans (le_mul_of_one_le_right (by positivity) hπ)
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
      exact (hfacts n).2.1 x
  have hfd : ∀ x, HasSum (fun n => fderiv ℝ (u n) x) (fderiv ℝ (fun x => ∑' n, u n x) x) :=
      fun x => by
    rw [fderiv_tsum hgeo'.summable (fun n => (hfacts n).1.differentiable one_ne_zero)
      (fun n x => (hfacts n).2.1 x) (hsum 0)]
    exact (Summable.of_norm_bounded hgeo'.summable fun n => (hfacts n).2.1 x).hasSum
  have hneg : ∀ x, ∇ (fun x => -∑' n, u n x) x = -∇ (fun x => ∑' n, u n x) x := fun x => by
    rw [gradient, gradient, fderiv_fun_neg, map_neg]
  have hgr : ∀ x, HasSum (fun n => ∇ (u n) x) (∇ (fun x => ∑' n, u n x) x) := fun x =>
    (hfd x).mapL
      (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun x => -∑' n, u n x, hsm.neg, fun x k => ?_, fun x => ⟨?_, ?_⟩, fun φ hφ => ?_⟩
  · simp only [hu, (hit _).per]
  · rw [abs_neg]
    refine (tsum_of_norm_bounded (f := fun n => u n x) hgeo fun n => hub n x).trans ?_
    rw [div_mul_eq_mul_div, inv_mul_eq_div]
    gcongr
    exact le_mul_of_one_le_left hB hπ
  · rw [hneg, norm_neg, Basic.norm_gradient_eq, ← (hfd x).tsum_eq]
    refine (tsum_of_norm_bounded hgeo' fun n => (hfacts n).2.1 x).trans_eq ?_
    ring
  · -- the equation: a telescoping sum
    have hgφ : Integrable fun x => ‖∇ φ x‖ :=
      (hφ.continuous_gradient.integrable_of_hasCompactSupport hφ.hasCompactSupport_gradient).norm
    have hle : ∀ n x, ‖⟪∇ (u n) x, ∇ φ x⟫‖ ≤ (1 - c) ^ n * B * (Real.pi / 2) * ‖∇ φ x‖ :=
      fun n x => (norm_inner_le_norm _ _).trans <| by
        rw [Basic.norm_gradient_eq (u n)]
        exact mul_le_mul_of_nonneg_right ((hfacts n).2.1 x) (norm_nonneg _)
    have hi : ∀ n, Integrable fun x => ⟪∇ (u n) x, ∇ φ x⟫ := fun n => by
      have hg : Continuous (∇ (u n)) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
        ((hfacts n).1.continuous_fderiv one_ne_zero)
      exact (hgφ.const_mul _).mono' (hg.inner hφ.continuous_gradient).aestronglyMeasurable
        (.of_forall (hle n))
    have h1 := hasSum_integral_of_summable_integral_norm hi <| by
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
        (fun n => ?_)
        (hgeo'.mul_right (∫ x, ‖∇ φ x‖)).summable
      rw [← integral_const_mul]
      exact integral_mono (hi n).norm (hgφ.const_mul _) (hle n)
    have e1 : ∀ x, ∑' n, ⟪∇ (u n) x, ∇ φ x⟫ = ⟪∇ (fun x => ∑' n, u n x) x, ∇ φ x⟫ := fun x => by
      have := (hgr x).mapL (innerSL ℝ (∇ φ x))
      simp only [innerSL_apply_apply] at this
      simp only [real_inner_comm (∇ φ x)]
      exact this.tsum_eq
    simp only [e1] at h1
    have h2 : Tendsto (fun N => ∑ n ∈ Finset.range N, ∫ x, ⟪∇ (u n) x, ∇ φ x⟫) atTop
        (𝓝 (∫ x, f x * φ x)) := by
      have e2 : ∀ N, ∑ n ∈ Finset.range N, ∫ x, ⟪∇ (u n) x, ∇ φ x⟫ =
          (∫ x, f x * φ x) - ∫ x, iter f N x * φ x := fun N => by
        simp only [(hfacts _).2.2 φ hφ]
        rw [Finset.sum_range_sub' fun n => ∫ x, iter f n x * φ x]
        rfl
      simp only [e2]
      have hφi : Integrable fun x => ‖φ x‖ :=
        (hφ.contDiff.continuous.integrable_of_hasCompactSupport hφ.compact).norm
      have h3 : Tendsto (fun N => ∫ x, iter f N x * φ x) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun N => (1 - c) ^ N * B * ∫ x, ‖φ x‖) (fun N => ?_) ?_
        · rw [← integral_const_mul]
          refine norm_integral_le_of_norm_le (hφi.const_mul _) (.of_forall fun x => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hit N).bound x) (norm_nonneg _)
        · simpa using (hgeo.summable.tendsto_atTop_zero).mul_const (∫ x, ‖φ x‖)
      simpa using h3.const_sub (∫ x, f x * φ x)
    simp only [hneg, inner_neg_left, integral_neg]
    rw [tendsto_nhds_unique h1.tendsto_sum_nat h2]

end PlanarDrift
