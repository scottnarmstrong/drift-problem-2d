module

public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Statements.Good.Ratios

/-! `Density.Ring.Stmt`, the facts on `ψ_s` and `φ_s` of §8.5, §9.1, derived from
`Good.RingDensity` and `Good.RingPotential`. What is added: `-∇·∇φ = -Δφ`, and the bounds
`C(i) s^{-2-i}` for the derivatives of `ψ_s`, by scaling. -/

public section

open MeasureTheory Set Metric
open scoped Gradient Laplacian

namespace PlanarDrift

namespace DensityAux

/-- `∇·∇f = Δf` for `f` of class `C²`. -/
lemma divergence_gradient {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (y : Plane) :
    divergence (∇ f) y = Δ f y := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hg : Differentiable ℝ (∇ f) := by
    have h : ∇ f = fun x => (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x) := rfl
    rw [h]
    exact (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.differentiable.comp hd
  have key (i : Fin 2) : fderiv ℝ (∇ f) y (EuclideanSpace.single i 1) i =
      fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    have e1 : (fun x => ∇ f x i) = fun x => fderiv ℝ f x (EuclideanSpace.single i 1) := by
      funext x
      rw [← inner_gradient_left (𝕜 := ℝ), EuclideanSpace.inner_single_right]
      simp
    have e2 : HasFDerivAt (fun x => ∇ f x i)
        ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).comp (fderiv ℝ (∇ f) y)) y :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp y (hg y).hasFDerivAt
    have e3 : HasFDerivAt (fun x => fderiv ℝ f x (EuclideanSpace.single i 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ) : Plane)).comp
          (fderiv ℝ (fderiv ℝ f) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ) : Plane)).hasFDerivAt.comp
        y (hd y).hasFDerivAt
    rw [e1] at e2
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (e2.unique e3)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [divergence, key, Fin.sum_univ_two, iteratedFDeriv_two_apply,
    EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The derivatives of `ψ_s` from those of `ψ_1`, by scaling. -/
lemma norm_iteratedFDeriv_scaled {f g : Plane → ℝ} {s : ℝ} (hs : 0 < s) {i : ℕ}
    (hf : ContDiff ℝ i f) (hg : g = fun y => (s ^ 2)⁻¹ * f (s⁻¹ • y)) (y : Plane) :
    ‖iteratedFDeriv ℝ i g y‖ = (s ^ (2 + i))⁻¹ * ‖iteratedFDeriv ℝ i f (s⁻¹ • y)‖ := by
  have h1 : ContDiff ℝ i fun y : Plane => f (s⁻¹ • y) := hf.comp (contDiff_const_smul _)
  have h2 : g = (s ^ 2)⁻¹ • fun y : Plane => f (s⁻¹ • y) := by
    rw [hg]; rfl
  rw [h2, iteratedFDeriv_const_smul_apply h1.contDiffAt, iteratedFDeriv_comp_const_smul _ hf]
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_pos hs]
  rw [pow_add, mul_inv, inv_pow, mul_assoc]

end DensityAux

open DensityAux

theorem Density.Ring.proof_of (hD : Good.RingDensity.Stmt) (hP : Good.RingPotential.Stmt) :
    Density.Ring.Stmt := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨fun s hs => ?_, fun i => ?_⟩
  · obtain ⟨ht, h0, hrad, hint, hsc⟩ := hD s hs
    obtain ⟨p1, p2, p3, p4, -⟩ := hC s hs
    refine ⟨ht.contDiff, h0, fun y hy => ?_, hint, hrad, hsc, p1, p2, p3, fun y => ?_⟩
    · have := ht.support (subset_tsupport _ (Function.mem_support.2 hy))
      simpa [annulus] using this
    · rw [divergence_gradient (p1.of_le (WithTop.coe_le_coe.2 le_top)), p4 y]
      ring
  · have h1 := (hD 1 one_pos).1
    obtain ⟨M, hM⟩ := (h1.contDiff.continuous_iteratedFDeriv
      (m := i) (WithTop.coe_le_coe.2 le_top)).bounded_above_of_compact_support
      (h1.compact.iteratedFDeriv i)
    refine ⟨max M (C i), fun s hs y => ⟨?_, ?_⟩⟩
    · rw [norm_iteratedFDeriv_scaled hs (h1.contDiff.of_le (WithTop.coe_le_coe.2 le_top))
        (funext (hD s hs).2.2.2.2), mul_comm]
      gcongr
      exact (hM _).trans (le_max_left _ _)
    · refine ((hC s hs).2.2.2.2.2 i y).trans ?_
      rw [div_eq_mul_inv]
      gcongr
      exact le_max_right _ _

end PlanarDrift
