module

public import PlanarDrift.Proofs.Density.Disk.Levels
public import PlanarDrift.Statements.Density.Disk

/-! Proof of the target `Density.Truncation`, (10.4), §10.1: the bound of
`Levels.lean` in a disk, with averages. -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensityDisk

theorem integral_disk_eq (x : Plane) {d : ℝ} (hd : 0 < d) (g : Plane → ℝ) :
    ∫ y in ball x d, g y = Real.pi * d ^ 2 * ⨍ y in ball x d, g y := by
  rw [setAverage_eq, volume_real_ball x hd.le, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]

theorem rpow_quarter {a : ℝ} (ha : 0 ≤ a) : a ^ (1 / 4 : ℝ) = √(√a) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha]
  norm_num

theorem isFiniteMeasure_disk (x : Plane) (d : ℝ) : IsFiniteMeasure (volume.restrict (ball x d)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

/-- The square of a function in `L⁴` is in `L²`. -/
theorem memLp_sq {μ : Measure Plane} {f : Plane → ℝ} (hf : MemLp f 4 μ) :
    MemLp (fun x => f x ^ 2) 2 μ := by
  have h := hf.mul (p := 4) (q := 4) (r := 2) (hpqr := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩) hf
  exact h.congr_norm (hf.aestronglyMeasurable.pow 2) (.of_forall fun x => by simp [sq])

end DensityDisk

open DensityDisk

theorem Density.Truncation.proof : Density.Truncation.Stmt := by
  obtain ⟨C, hC⟩ := Bg.SobolevW11.proof
  have hC' : ∀ (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane), IsOpen U → IsH10 U u p →
      eLpNorm u 2 (volume.restrict U) ≤
        ENNReal.ofReal (max C 0) * eLpNorm p 1 (volume.restrict U) := fun U u p hU hu =>
    (hC U u p hU hu).trans (by gcongr; exact le_max_left _ _)
  refine ⟨4 * max C 0 ^ 2 * Real.pi, fun x d w f v p F hd hwc hw0 hF hdiv hf0 hf hv hvb heq => ?_⟩
  have := isFiniteMeasure_disk x d
  have hne : (closedBall x d).Nonempty := ⟨x, mem_closedBall_self hd.le⟩
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_closedBall x d).exists_isMinOn hne hwc
  obtain ⟨y₁, hy₁, hmax⟩ := (isCompact_closedBall x d).exists_isMaxOn hne hwc
  have hsub : ball x d ⊆ closedBall x d := ball_subset_closedBall
  have hwm : AEStronglyMeasurable w (volume.restrict (ball x d)) :=
    (hwc.mono hsub).aestronglyMeasurable measurableSet_ball
  have hw : ∀ᵐ y ∂volume.restrict (ball x d), w y₀ ≤ w y ∧ w y ≤ w y₁ :=
    (ae_restrict_mem measurableSet_ball).mono fun y hy => ⟨hmin (hsub hy), hmax (hsub hy)⟩
  have hf4 : MemLp f 2 (volume.restrict (ball x d)) := hf.mono_exponent (by norm_num)
  refine (le_of_truncation (le_max_right _ _) hC' isOpen_ball isBounded_ball (hw0 y₀ hy₀) hwm hw hF
    hdiv hf4 (memLp_sq hf) hv hvb heq).mono fun y hy => hy.trans (le_of_eq ?_)
  have hV : 0 ≤ Real.pi * d ^ 2 := by positivity
  have nn : ∀ g : Plane → ℝ, 0 ≤ ⨍ y in ball x d, g y ^ 4 := fun g => by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (by positivity) (integral_nonneg fun y => by positivity)
  rw [integral_disk_eq x hd, integral_disk_eq x hd, volume_real_ball x hd.le,
    rpow_quarter (nn _), rpow_quarter (nn _)]
  set a := ⨍ y in ball x d, f y ^ 4
  set b := ⨍ y in ball x d, (w y)⁻¹ ^ 4
  have e : √(√(Real.pi * d ^ 2 * a) * √(Real.pi * d ^ 2 * b)) =
      √(Real.pi * d ^ 2) * (√(√a) * √(√b)) := by
    rw [Real.sqrt_mul hV, Real.sqrt_mul hV, mul_mul_mul_comm, Real.mul_self_sqrt hV,
      Real.sqrt_mul hV, Real.sqrt_mul (Real.sqrt_nonneg _)]
  rw [e]
  linear_combination (4 * max C 0 ^ 2 * (√(√a) * √(√b))) * Real.mul_self_sqrt hV

end PlanarDrift
