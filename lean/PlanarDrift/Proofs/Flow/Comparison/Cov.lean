module

public import Mathlib.Probability.Moments.Variance
public import PlanarDrift.Proofs.Bg.SpacesNew.Shift

/-! The inequality of Cauchy and Schwarz for covariances, for (7.31) and the assembly of
Proposition 7.13, §7.7. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowComparison

open PlanarDrift.Spaces

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

/-- A bound of the second moment. -/
theorem eLpNorm_two_le {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (A ^ 2)) : eLpNorm f 2 μ ≤ ENNReal.ofReal A := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 ?_
  rwa [eLpNorm_two_sq hf, ← ENNReal.ofReal_pow hA]

theorem memLp_of_le {f : Ω → ℝ} {A : ℝ} (h : eLpNorm f 2 μ ≤ ENNReal.ofReal A) : MemLp f 2 μ :=
  memLp_iff.2 (h.trans_lt ENNReal.ofReal_lt_top)

variable [IsProbabilityMeasure μ]

private lemma variance_le_sq {A : ℝ} (hX : MemLp X 2 μ) (hA : 0 ≤ A)
    (h : eLpNorm X 2 μ ≤ ENNReal.ofReal A) : Var[X; μ] ≤ A ^ 2 := by
  rw [hX.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff hA] at h
  norm_num only [ENNReal.toReal_ofNat] at h
  have h0 : 0 ≤ ∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun _ => by positivity
  refine (variance_le_expectation_sq hX.aestronglyMeasurable).trans ?_
  have e : ∫ ω, (X ^ 2) ω ∂μ = ∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ := by
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp
  rw [e]
  calc _ = ((∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h0]
    _ ≤ A ^ 2 := by gcongr

/-- The inequality of Cauchy and Schwarz for a covariance. -/
theorem abs_cov_le_mul {A B : ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hXA : eLpNorm X 2 μ ≤ ENNReal.ofReal A) (hYB : eLpNorm Y 2 μ ≤ ENNReal.ofReal B) :
    |cov[X, Y; μ]| ≤ A * B := by
  have h1 : ∀ t : ℝ, 0 ≤ Var[X; μ] * (t * t) + 2 * cov[X, Y; μ] * t + Var[Y; μ] := fun t => by
    have h2 := variance_add (hX.const_mul t) hY
    rw [show Var[fun ω => t * X ω; μ] = t ^ 2 * Var[X; μ] from variance_const_mul t X μ,
      show cov[fun ω => t * X ω, Y; μ] = t * cov[X, Y; μ] from covariance_const_mul_left t] at h2
    have h3 := variance_nonneg ((fun ω => t * X ω) + Y) μ
    rw [h2] at h3
    linarith
  have h4 := discrim_le_zero h1
  rw [discrim] at h4
  have h5 := variance_le_sq hX hA hXA
  have h6 := variance_le_sq hY hB hYB
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by linarith
    _ ≤ A ^ 2 * B ^ 2 := mul_le_mul h5 h6 (variance_nonneg _ _) (by positivity)
    _ = _ := by ring

/-- Two pairs of variables which are close in `L²` have close covariances. -/
theorem abs_cov_sub_le {X' Y' : Ω → ℝ} {M ε : ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hX' : MemLp X' 2 μ) (hY' : MemLp Y' 2 μ) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hXM : eLpNorm X 2 μ ≤ ENNReal.ofReal M) (hYM : eLpNorm Y 2 μ ≤ ENNReal.ofReal M)
    (h1 : eLpNorm (fun ω => X ω - X' ω) 2 μ ≤ ENNReal.ofReal ε)
    (h2 : eLpNorm (fun ω => Y ω - Y' ω) 2 μ ≤ ENNReal.ofReal ε) :
    |cov[X, Y; μ] - cov[X', Y'; μ]| ≤ ε * (2 * M + ε) := by
  have hX'M : eLpNorm X' 2 μ ≤ ENNReal.ofReal (M + ε) := by
    have e : X' = X - fun ω => X ω - X' ω := by ext ω; simp
    rw [e, ENNReal.ofReal_add hM hε]
    exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add hXM h1)
  have e : cov[X, Y; μ] - cov[X', Y'; μ] =
      cov[X - X', Y; μ] + cov[X', Y - Y'; μ] := by
    rw [covariance_sub_left hX hX' hY, covariance_sub_right hX' hY hY']
    ring
  rw [e]
  have h3 := abs_cov_le_mul (hX.sub hX') hY hε hM h1 hYM
  have h4 := abs_cov_le_mul hX' (hY.sub hY') (by positivity) hε hX'M h2
  calc _ ≤ ε * M + (M + ε) * ε := (abs_add_le _ _).trans (add_le_add h3 h4)
    _ = _ := by ring

end PlanarDrift.FlowComparison

end
