module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Homogenization.Probability.IndependentSums.Rosenthal.Corollaries

/-! Bridge to CoarseGraining: Rosenthal's inequality for a finite sum of independent centered
variables, written as a bound in `L^q` by the square root of the sum of the squares of the norms.
Used for node `b.rosenthal` (target `Bg.ColoredMoments.Stmt`, §9.2 of the paper). The statement
here contains only notions of Mathlib. -/

public section

open MeasureTheory ProbabilityTheory
open Homogenization.IndependentSums
open scoped ENNReal

namespace PlanarDrift

/-- For `q ≥ 2` the `ℓ^q` norm of a finite family of nonnegative numbers is at most its
`ℓ^2` norm. -/
private theorem rpow_sum_rpow_inv_le_sqrt {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {q : ℝ} (hq : 2 ≤ q) :
    (∑ i ∈ s, a i ^ q) ^ q⁻¹ ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) := by
  set b := Real.sqrt (∑ i ∈ s, a i ^ 2) with hb
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hq0 : (0 : ℝ) < q := by linarith
  have hsq : b ^ 2 = ∑ i ∈ s, a i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have split : ∀ x : ℝ, 0 ≤ x → x ^ q = x ^ 2 * x ^ (q - 2) := by
    intro x hx
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add_of_nonneg hx (by norm_num) (by linarith)]
    congr 1
    push_cast
    ring
  have hle : ∑ i ∈ s, a i ^ q ≤ b ^ q := by
    calc ∑ i ∈ s, a i ^ q ≤ ∑ i ∈ s, a i ^ 2 * b ^ (q - 2) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [split _ (ha i hi)]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine Real.rpow_le_rpow (ha i hi) ?_ (by linarith)
          rw [hb]
          refine Real.le_sqrt_of_sq_le ?_
          exact Finset.single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg _) hi
      _ = b ^ q := by rw [← Finset.sum_mul, ← hsq, ← split _ hb0]
  have h0 : 0 ≤ ∑ i ∈ s, a i ^ q :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _
  calc (∑ i ∈ s, a i ^ q) ^ q⁻¹ ≤ (b ^ q) ^ q⁻¹ :=
        Real.rpow_le_rpow h0 hle (inv_nonneg.2 hq0.le)
    _ = b := Real.rpow_rpow_inv hb0 hq0.ne'

/-- Rosenthal's inequality in the form of §9.2: the norm in `L^q` of a finite sum of independent
centered variables is at most a constant, which depends on `q` only, times the square root of the
sum of the squares of their norms. -/
theorem Bg.rosenthal_eLpNorm {q : ℝ} (hq : 2 ≤ q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Ω ι : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ι → Ω → ℝ) (s : Finset ι), iIndepFun X P → (∀ i, Measurable (X i)) →
      (∀ i ∈ s, MemLp (X i) (ENNReal.ofReal q) P) → (∀ i ∈ s, ∫ ω, X i ω ∂P = 0) →
      eLpNorm (fun ω => ∑ i ∈ s, X i ω) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal A * (∑ i ∈ s, eLpNorm (X i) (ENNReal.ofReal q) P ^ 2) ^ (1 / 2 : ℝ) := by
  set K := rosenthalBennettIntegralConst with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    dsimp [rosenthalBennettIntegralConst]
    positivity
  have hq0 : (0 : ℝ) < q := by linarith
  refine ⟨2 * q + 4 * K * Real.sqrt q, by positivity, ?_⟩
  intro Ω ι _ P _ X s hind hX hLp h0
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hq00 : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  set a : ι → ℝ := fun i => (∫ ω, |X i ω| ^ q ∂P) ^ q⁻¹ with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i =>
    Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _) _
  have hnorm : ∀ i ∈ s, eLpNorm (X i) (ENNReal.ofReal q) P = ENNReal.ofReal (a i) := by
    intro i hi
    rw [(hLp i hi).eLpNorm_eq_integral_rpow_norm hq00 ENNReal.ofReal_ne_top, hqr]
    simp only [Real.norm_eq_abs, ha]
  have hint : ∀ i ∈ s, Integrable (fun ω => |X i ω| ^ q) P := by
    intro i hi
    have h := (hLp i hi).integrable_norm_rpow hq00 ENNReal.ofReal_ne_top
    simpa only [hqr, Real.norm_eq_abs] using h
  have hpow : ∀ i ∈ s, ∫ ω, |X i ω| ^ q ∂P = a i ^ q := fun i _ =>
    (Real.rpow_inv_rpow (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)
      hq0.ne').symm
  have htwo : ∀ i ∈ s, ProbabilityTheory.moment (X i) 2 P ≤ a i ^ 2 := by
    intro i hi
    have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      simpa using ENNReal.ofReal_le_ofReal hq
    have h2 : MemLp (X i) 2 P := (hLp i hi).mono_exponent h2q
    have hle := eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := X i) h2q
    rw [hnorm i hi, h2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at hle
    have hle' := (ENNReal.ofReal_le_ofReal_iff (ha0 i)).1 hle
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hle'
    have hn : 0 ≤ ∫ ω, X i ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hn _) hle' 2
    rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt hn] at h3
    simpa [ProbabilityTheory.moment] using h3
  have hR :=
    integral_abs_finsetSum_rpow_rpow_inv_le_rosenthal_polynomial_of_iIndepFun_of_integral_eq_zero
      (μ := P) (X := X) (s := s) hs hq hind hX hint h0
  set b := Real.sqrt (∑ i ∈ s, a i ^ 2) with hb
  have hfirst : (∑ i ∈ s, ∫ ω, |X i ω| ^ q ∂P) ^ q⁻¹ ≤ b := by
    rw [Finset.sum_congr rfl hpow]
    exact rpow_sum_rpow_inv_le_sqrt s a (fun i _ => ha0 i) hq
  have hsecond : Real.sqrt (∑ i ∈ s, ProbabilityTheory.moment (X i) 2 P) ≤ b :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum htwo)
  have hreal : (∫ ω, |∑ i ∈ s, X i ω| ^ q ∂P) ^ q⁻¹ ≤ (2 * q + 4 * K * Real.sqrt q) * b := by
    refine hR.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hfirst (show (0 : ℝ) ≤ 2 * q by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsecond
      (show (0 : ℝ) ≤ 4 * K * Real.sqrt q by positivity)
    rw [← hK]
    linarith
  have hsum : MemLp (fun ω => ∑ i ∈ s, X i ω) (ENNReal.ofReal q) P :=
    memLp_finsetSum s hLp
  have hrhs : (∑ i ∈ s, eLpNorm (X i) (ENNReal.ofReal q) P ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal b := by
    have h1 : ∑ i ∈ s, eLpNorm (X i) (ENNReal.ofReal q) P ^ 2 =
        ENNReal.ofReal (∑ i ∈ s, a i ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      exact Finset.sum_congr rfl fun i hi => by rw [hnorm i hi, ENNReal.ofReal_pow (ha0 i)]
    rw [h1, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (by norm_num), ← Real.sqrt_eq_rpow]
  rw [hrhs, ← ENNReal.ofReal_mul (by positivity),
    hsum.eLpNorm_eq_integral_rpow_norm hq00 ENNReal.ofReal_ne_top, hqr]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [Real.norm_eq_abs] using hreal

end PlanarDrift

end
