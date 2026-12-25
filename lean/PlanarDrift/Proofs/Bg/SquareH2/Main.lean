module

public import PlanarDrift.Statements.Bg.Harmonic
import PlanarDrift.Proofs.Bg.SquareH2.Tools
import PlanarDrift.Bridge.SquareH2

/-! The target `Bg.SquareH2` (`b.square.h2`, Lemma 6.3 (ii)): the change of scale from the
unit square, where the bound comes from CoarseGraining. -/

public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift

open Spaces

/-- `b.square.h2`. The solution of `-Δy = F ∈ L²` in a square with zero boundary values is in `H²`,
with a bound which does not depend on the side. -/
theorem Bg.SquareH2.proof : Bg.SquareH2.Stmt := by
  obtain ⟨C, -, hC⟩ := Bridge.exists_squareH2_unit
  refine ⟨C, fun z l hl F y r hF hy h => ?_⟩
  have hl0 := hl.ne'
  have hy' := hy.comp_affine z hl0
  have hF' := (memLp_affine z hl0 hF).const_mul (l ^ 2)
  have heq : ∀ φ, IsTest ((fun y : Plane => z + l • y) ⁻¹' openSquare z l) φ →
      ∫ y in (fun y : Plane => z + l • y) ⁻¹' openSquare z l, ⟪l • r (z + l • y), ∇ φ y⟫ =
        ∫ y in (fun y : Plane => z + l • y) ⁻¹' openSquare z l,
          l ^ 2 * F (z + l • y) * φ y := fun φ hφ => by
    have hψ := isTest_comp_inv_affine hφ hl0
    have e := setIntegral_affine z hl0 (openSquare z l)
      fun x => l ^ 2 * (F x * φ (l⁻¹ • (-z + x)))
    rw [integral_const_mul (l ^ 2) fun x => F x * φ (l⁻¹ • (-z + x)),
      inv_mul_cancel_left₀ (pow_ne_zero 2 hl0)] at e
    simp only [neg_add_cancel_left, inv_smul_smul₀ hl0] at e
    rw [SquareH2.integral_inner_affine z hl0 r hφ.differentiable, h _ hψ, ← e]
    simp only [mul_assoc]
  rw [preimage_openSquare z hl] at hy' hF' heq
  obtain ⟨H, hH, hb⟩ := hC _ _ _ hF' hy' fun w q hw =>
    SquareH2.integral_inner_of_test hy'.gradMemLp hF' heq hw
  have hinv : ∀ x : Plane, -(l⁻¹ • z) + l⁻¹ • x = l⁻¹ • (-z + x) := fun x => by
    rw [smul_add, smul_neg]
  have hA : ∀ x : Plane, z + l • (-(l⁻¹ • z) + l⁻¹ • x) = x := fun x => by
    rw [hinv, smul_inv_smul₀ hl0, add_neg_cancel_left]
  have hU : (fun x : Plane => -(l⁻¹ • z) + l⁻¹ • x) ⁻¹' openSquare 0 1 = openSquare z l := by
    rw [← preimage_openSquare z hl, ← preimage_comp]
    exact (congrArg (· ⁻¹' openSquare z l) (funext hA)).trans preimage_id
  refine ⟨fun i x => (l ^ 2)⁻¹ • H i (-(l⁻¹ • z) + l⁻¹ • x), ⟨hy.toIsH1, fun i => ?_⟩, ?_⟩
  · have k := ((hH.grad i).comp_affine (-(l⁻¹ • z)) (inv_ne_zero hl0)).const_smul l⁻¹
    rw [hU] at k
    refine k.congr_ae (Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, hA]
      exact inv_mul_cancel_left₀ hl0 _
    · simp only [Pi.smul_apply, smul_smul]
      congr 1
      rw [sq, mul_inv]
  · have e1 : ∀ i, ∫ x in openSquare z l, ‖(l ^ 2)⁻¹ • H i (-(l⁻¹ • z) + l⁻¹ • x)‖ ^ 2 =
        (l ^ 2)⁻¹ * ∫ x in openSquare 0 1, ‖H i x‖ ^ 2 := fun i => by
      have k := setIntegral_affine (-(l⁻¹ • z)) (inv_ne_zero hl0) (openSquare 0 1)
        fun x => ((l ^ 2)⁻¹ * ‖H i x‖) ^ 2
      rw [hU] at k
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos hl 2))]
      rw [k]
      simp only [mul_pow, integral_const_mul]
      field_simp
    have e2 : ∫ x in openSquare 0 1, (l ^ 2 * F (z + l • x)) ^ 2 =
        l ^ 2 * ∫ x in openSquare z l, F x ^ 2 := by
      have k := setIntegral_affine z hl0 (openSquare z l) fun x => (l ^ 2 * F x) ^ 2
      rw [preimage_openSquare z hl] at k
      rw [k]
      simp only [mul_pow, integral_const_mul]
      field_simp
    rw [e2] at hb
    simp only [e1, ← Finset.mul_sum]
    have hl2 : 0 < l ^ 2 := pow_pos hl 2
    calc (l ^ 2)⁻¹ * ∑ i, ∫ x in openSquare 0 1, ‖H i x‖ ^ 2
        ≤ (l ^ 2)⁻¹ * (C * (l ^ 2 * ∫ x in openSquare z l, F x ^ 2)) :=
          mul_le_mul_of_nonneg_left hb (inv_pos.2 hl2).le
      _ = C * ∫ x in openSquare z l, F x ^ 2 := by field_simp

end PlanarDrift
