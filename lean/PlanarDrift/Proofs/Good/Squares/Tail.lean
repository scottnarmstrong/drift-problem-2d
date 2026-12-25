module

public import PlanarDrift.Proofs.Good.Squares.Grid
public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Statements.Good.Squares

/-! Target `Good.ProbabilityTail`, the part of Lemma 8.3 without Proposition 4.3, §8.1: clauses
(R), with `q = P log g_r⁻¹`, and (E) of the induction statement for the squares of side `r` with
centres in `x + (r/2)ℤ²` near `□`, and the union bound. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

open GoodSquares

namespace GoodSquares

/-- One square of side `r`: the residual or the excess is large with probability at most
`2 g_r^P`. -/
lemma bad_square_le {μ : Measure Drift} {Q η Cst P r : ℝ} (hQ : 0 < Q) (hη : 0 < η)
    (hCst : 1 ≤ Cst) (hP : 1 ≤ P) (h : InductionAt μ Q η Cst P r)
    (hg1 : coupling η Q r ≤ Real.exp (-1)) (y : Plane) :
    μ ({b | ENNReal.ofReal (Cst * √(P * coupling η Q r) * Real.log (coupling η Q r)⁻¹) <
        residualNorm η r y b} ∪
      {b | ENNReal.ofReal (Cst * √(P * coupling η Q r) * Real.log (coupling η Q r)⁻¹) <
        gaugeExcess μ η r y r b}) ≤ ENNReal.ofReal (2 * coupling η Q r ^ P) := by
  have hg := coupling_pos hη hQ r
  have hL : 1 ≤ Real.log (coupling η Q r)⁻¹ := by
    have := Real.log_le_log hg hg1
    rw [Real.log_exp] at this
    rw [Real.log_inv]
    linarith
  set g := coupling η Q r
  set L := Real.log g⁻¹ with hLdef
  have hP0 : 0 < P := by linarith
  have h1 : μ {b | ENNReal.ofReal (Cst * √(P * g) * L) < residualNorm η r y b} ≤
      ENNReal.ofReal (g ^ P) := by
    have h2 := h.residual_tail y (P * L) (by nlinarith) (by nlinarith)
    have e1 : Real.exp (-(P * L)) = g ^ P := by
      rw [Real.rpow_def_of_pos hg, hLdef, Real.log_inv]
      congr 1
      ring
    rw [e1] at h2
    refine (measure_mono fun b hb => ?_).trans h2
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hb
    have h3 : √L ≤ L := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    rw [show P * L * g = P * g * L by ring, Real.sqrt_mul (by positivity), ← mul_assoc]
    gcongr
  refine (measure_union_le _ _).trans ((add_le_add h1 (h.excess_tail y)).trans_eq ?_)
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]

end GoodSquares

/-- The two bounds of Definition 3.5, §8.1. -/
theorem Good.ProbabilityTail.proof : Good.ProbabilityTail.Stmt := by
  refine ⟨98, by norm_num, fun μ _ Q η Cst P R hQ hη hCst hP hI r S δ x hr hrS hg1 hδ _ => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr.1
  have hg := coupling_pos hη hQ r
  have hs1 : 1 ≤ S / r := (one_le_div hr0).2 hrS
  have hL0 : 0 ≤ Real.log (coupling η Q r)⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ hg).2 (hg1.trans (Real.exp_le_one_iff.2 (by norm_num))))
  set K := Cst * √(P * coupling η Q r) * Real.log (coupling η Q r)⁻¹ with hKdef
  have hK : 0 ≤ K := by positivity
  have hδ' : δ = 98 * (S / r) ^ (9 / 8 : ℝ) * K := by rw [hδ, hKdef]; ring
  have hs2 : 1 ≤ (S / r) ^ (9 / 8 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
  have hsub : {b | ¬IsGoodAt μ η r δ x S b} ⊆ ⋃ z ∈ gridIndex S r,
      ({b | ENNReal.ofReal K < residualNorm η r (x + (r / 2) • latticePoint z) b} ∪
        {b | ENNReal.ofReal K < gaugeExcess μ η r (x + (r / 2) • latticePoint z) r b}) := by
    intro b hb
    by_contra hn
    simp only [mem_iUnion, mem_union, mem_ofPred_eq, not_exists, not_or, not_lt] at hn
    refine hb ⟨(holderNorm_patch hr0 hrS hK fun z hz => (hn z hz).1).trans
      (ENNReal.ofReal_le_ofReal ?_), fun z hz => ?_⟩
    · rw [hδ']
      gcongr
      norm_num
    · obtain ⟨w, hw, hw'⟩ := hz
      have e : r • latticePoint z = (r / 2) • latticePoint fun i => 2 * z i := by
        ext i
        simp only [latticePoint, PiLp.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [e]
      refine ((hn _ (mem_gridIndex fun i => ?_)).2).trans (ENNReal.ofReal_le_ofReal ?_)
      · have h1 := abs_lt.1 (mem_gridSquare.1 hw i)
        have h2 := abs_lt.1 (hw' i)
        have h3 : r * |((2 * z i : ℤ) : ℝ)| ≤ S + r := by
          rw [show r * |((2 * z i : ℤ) : ℝ)| = |r * (2 * z i : ℤ)| by rw [abs_mul, abs_of_pos hr0]]
          push_cast
          exact abs_le.2 ⟨by linarith, by linarith⟩
        rw [← sub_nonneg, show S / r + 1 - |((2 * z i : ℤ) : ℝ)| =
          (S + r - r * |((2 * z i : ℤ) : ℝ)|) / r by field_simp]
        exact div_nonneg (by linarith) hr0.le
      · rw [hδ']
        nlinarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun z _ =>
    bad_square_le hQ hη hCst hP (hI r hr) hg1 (x + (r / 2) • latticePoint z)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ 49 * (S / r) ^ 2 * (2 * coupling η Q r ^ P) := by
        gcongr
        exact card_gridIndex_le hr0 hrS
    _ = _ := by ring

end PlanarDrift
