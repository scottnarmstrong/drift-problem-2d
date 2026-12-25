module

public import PlanarDrift.Defs.Sobolev
import PlanarDrift.Proofs.Bg.SquareH2.Tools
import PlanarDrift.Proofs.Bg.SquareH2.Profile
import PlanarDrift.Proofs.Bg.Spaces.Poincare

/-! A weak supersolution of `-Δy = 0` in `H¹₀` of the unit square is not negative. For the target
`Bg.GreenSquare` (§8.4). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.SquareH2

open Spaces

private theorem tendsto_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Plane} {f : ℕ → Plane → E} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).pow 2
  simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  refine h1.congr fun n => ?_
  rw [← norm_toLp_sq (hf n), Lp.norm_toLp]
  rfl

private theorem isTest_profile {U : Set Plane} {s a b : ℝ → ℝ} (hs : IsProfile s a b)
    {φ : Plane → ℝ} (hφ : IsTest U φ) : IsTest U (fun x => s (-φ x)) := by
  have h0 : s (-0) = 0 := (hs.zero _ (by simp)).1
  exact ⟨hs.contDiff.comp hφ.contDiff.neg,
    hφ.compact.comp_left (g := fun u => s (-u)) h0,
    (tsupport_comp_subset (g := fun u => s (-u)) h0 φ).trans hφ.support⟩

private theorem gradient_profile {U : Set Plane} {s a b : ℝ → ℝ} (hs : IsProfile s a b)
    {φ : Plane → ℝ} (hφ : IsTest U φ) (x : Plane) :
    ∇ (fun x => s (-φ x)) x = -(a (-φ x) • ∇ φ x) := by
  have h : HasFDerivAt (fun x => s (-φ x)) (a (-φ x) • -fderiv ℝ φ x) x :=
    (hs.deriv_s (-φ x)).comp_hasFDerivAt x (hφ.differentiable x).hasFDerivAt.neg
  ext i
  rw [gradient_apply, h.fderiv, PiLp.neg_apply, PiLp.smul_apply, gradient_apply]
  simp

/-- A function in `H¹₀` of the unit square with `∫ r·∇φ ≥ 0` for all test functions `φ ≥ 0` is not
negative. -/
theorem nonneg_of_supersolution {y : Plane → ℝ} {r : Plane → Plane}
    (hy : IsH10 (openSquare 0 1) y r)
    (h : ∀ φ, IsTest (openSquare 0 1) φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in openSquare 0 1, ⟪r x, ∇ φ x⟫) :
    ∀ᵐ x ∂volume.restrict (openSquare 0 1), 0 ≤ y x := by
  obtain ⟨s, a, b, hs⟩ := exists_isProfile
  obtain ⟨C, hC, hP⟩ := exists_poincare
  obtain ⟨φ, hφ, h1, h2⟩ := hy.approx
  have hψ := fun n => isTest_profile hs (hφ n)
  set μ := volume.restrict (openSquare 0 1) with hμ
  have m1 : ∀ n, MemLp (fun x => φ n x - y x) 2 μ := fun n => ((hφ n).memLp 2 _).sub hy.memLp
  have m2 : ∀ n, MemLp (fun x => ∇ (φ n) x - r x) 2 μ := fun n =>
    ((hφ n).memLp_gradient 2 _).sub hy.gradMemLp
  have m3 : ∀ n, MemLp (∇ fun x => s (-φ n x)) 2 μ := fun n => (hψ n).memLp_gradient 2 _
  have hE : ∀ n, ∫ x, ‖∇ (fun x => s (-φ n x)) x‖ ^ 2 ∂μ ≤ ∫ x, ‖∇ (φ n) x - r x‖ ^ 2 ∂μ := by
    intro n
    have h0 := h _ (hψ n) fun x => hs.nonneg _
    have i1 := (m2 n).integrable_norm_pow two_ne_zero
    have i2 := (m3 n).integrable_norm_pow two_ne_zero
    have i3 : Integrable (fun x => ⟪r x, ∇ (fun x => s (-φ n x)) x⟫) μ :=
      integrable_inner_of_memLp hy.gradMemLp (m3 n)
    have hle : ∫ x, (‖∇ (fun x => s (-φ n x)) x‖ ^ 2 + 2 * ⟪r x, ∇ (fun x => s (-φ n x)) x⟫) ∂μ ≤
        ∫ x, ‖∇ (φ n) x - r x‖ ^ 2 ∂μ := by
      refine integral_mono (i2.add (i3.const_mul 2)) i1 fun x => ?_
      simp only [gradient_profile hs (hφ n), norm_neg, inner_neg_right, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs.slope _).1, norm_sub_sq_real]
      rw [real_inner_comm]
      obtain ⟨ha0, ha1⟩ := hs.slope (-φ n x)
      have hsq : 0 ≤ ‖∇ (φ n) x - r x - a (-φ n x) • ∇ (φ n) x‖ ^ 2 := sq_nonneg _
      have hsq' : 0 ≤ ‖(1 - a (-φ n x)) • ∇ (φ n) x - r x‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs] at hsq'
      nlinarith [mul_nonneg ha0 (sub_nonneg.2 ha1), sq_nonneg ‖∇ (φ n) x‖,
        mul_nonneg (mul_nonneg ha0 (sub_nonneg.2 ha1)) (sq_nonneg ‖∇ (φ n) x‖)]
    rw [integral_add i2 (i3.const_mul 2), integral_const_mul] at hle
    linarith
  have hS : MemLp (fun x => s (-y x)) 2 μ := by
    refine hy.memLp.of_le (hs.contDiff.continuous.comp_aestronglyMeasurable
      hy.memLp.aestronglyMeasurable.neg) (Eventually.of_forall fun x => ?_)
    have h3 := hs.lipschitz (-y x) 0
    rwa [(hs.zero 0 le_rfl).1, sub_zero, sub_zero, abs_neg] at h3
  have hle : ∀ n, ∫ x, s (-y x) ^ 2 ∂μ ≤
      2 * (C * ∫ x, ‖∇ (φ n) x - r x‖ ^ 2 ∂μ) + 2 * ∫ x, ‖φ n x - y x‖ ^ 2 ∂μ := by
    intro n
    have h3 := (hP 0 1 one_pos _ _).1 (hψ n).isH10
    rw [one_pow, mul_one] at h3
    have h4 := h3.trans (mul_le_mul_of_nonneg_left (hE n) hC.le)
    have i1 := ((hψ n).memLp 2 μ).integrable_sq
    have i2 := (m1 n).integrable_norm_pow two_ne_zero
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left h4 zero_le_two) _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2)
      (i2.const_mul 2)]
    refine integral_mono hS.integrable_sq ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
    have h5 := hs.lipschitz (-φ n x) (-y x)
    have h6 : (s (-φ n x) - s (-y x)) ^ 2 ≤ (φ n x - y x) ^ 2 := by
      rw [← sq_abs, ← sq_abs (φ n x - y x)]
      refine pow_le_pow_left₀ (abs_nonneg _) (h5.trans (le_of_eq ?_)) 2
      rw [neg_sub_neg, abs_sub_comm]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (s (-φ n x) + (s (-φ n x) - s (-y x)))]
  have hlim := (((tendsto_integral_norm_sq m2 h2).const_mul C).const_mul 2).add
    ((tendsto_integral_norm_sq m1 h1).const_mul 2)
  simp only [mul_zero, add_zero] at hlim
  have h7 : ∫ x, s (-y x) ^ 2 ∂μ = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) (integral_nonneg fun x => sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hS.integrable_sq] at h7
  filter_upwards [h7] with x hx
  by_contra hneg
  exact (pow_pos (hs.pos (-y x) (by linarith)).1 2).ne' hx

end PlanarDrift.SquareH2
