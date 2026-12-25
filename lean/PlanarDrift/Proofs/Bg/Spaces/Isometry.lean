module

public import PlanarDrift.Proofs.Bg.Spaces.Basic

/-! Node `b.h1`: the change of variables `y ↦ O y` in `H¹` and `H¹₀`, for a linear isometry `O` of
the plane (the symmetries of (P3)). Together with `Spaces.Affine` it gives the target
`Bg.H1Affine` (§6.1). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

namespace Spaces

variable {U : Set Plane}

/-- A linear isometry preserves Lebesgue measure, also between `O⁻¹ U` and `U`. -/
theorem measurePreserving_isometry_restrict (O : Plane ≃ₗᵢ[ℝ] Plane) (U : Set Plane) :
    MeasurePreserving O (volume.restrict (O ⁻¹' U)) (volume.restrict U) :=
  O.measurePreserving.restrict_preimage_emb O.toHomeomorph.measurableEmbedding U

/-- A test function on `U` composed with `O` is a test function on `O⁻¹ U`. -/
theorem isTest_comp_isometry (O : Plane ≃ₗᵢ[ℝ] Plane) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    IsTest (O ⁻¹' U) (fun y => φ (O y)) :=
  ⟨hφ.contDiff.comp O.toContinuousLinearEquiv.contDiff,
    hφ.compact.comp_homeomorph O.toHomeomorph,
    fun _ hy => hφ.support (tsupport_comp_subset_preimage φ O.continuous hy)⟩

/-- A test function on `O⁻¹ U` composed with the inverse of `O` is a test function on `U`. -/
theorem isTest_comp_isometry_symm (O : Plane ≃ₗᵢ[ℝ] Plane) {φ : Plane → ℝ}
    (hφ : IsTest (O ⁻¹' U) φ) : IsTest U (fun x => φ (O.symm x)) :=
  (isTest_comp_isometry O.symm hφ).mono fun x (hx : O (O.symm x) ∈ U) => by
    rwa [O.apply_symm_apply] at hx

theorem fderiv_comp_isometry (O : Plane ≃ₗᵢ[ℝ] Plane) (φ : Plane → ℝ) (y v : Plane) :
    fderiv ℝ (fun y => φ (O y)) y v = fderiv ℝ φ (O y) (O v) := by
  have h : fderiv ℝ (φ ∘ O.toContinuousLinearEquiv) y =
      (fderiv ℝ φ (O.toContinuousLinearEquiv y)).comp
        (O.toContinuousLinearEquiv : Plane →L[ℝ] Plane) :=
    O.toContinuousLinearEquiv.comp_right_fderiv
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) h

theorem gradient_comp_isometry (O : Plane ≃ₗᵢ[ℝ] Plane) (φ : Plane → ℝ) (y : Plane) :
    ∇ (fun y => φ (O y)) y = O.symm (∇ φ (O y)) := by
  refine ext_inner_right ℝ fun v => ?_
  have h : ⟪O.symm (∇ φ (O y)), v⟫ = ⟪∇ φ (O y), O v⟫ := by
    rw [← O.inner_map_map, O.apply_symm_apply]
  rw [h, gradient, gradient, InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply, fderiv_comp_isometry]

/-- `Lᵖ` of `U` composed with `O`. -/
theorem memLp_comp_isometry (O : Plane ≃ₗᵢ[ℝ] Plane) {E : Type*} [NormedAddCommGroup E]
    {q : ℝ≥0∞} {f : Plane → E} (hf : MemLp f q (volume.restrict U)) :
    MemLp (fun y => f (O y)) q (volume.restrict (O ⁻¹' U)) :=
  hf.comp_measurePreserving (measurePreserving_isometry_restrict O U)

theorem setIntegral_comp_isometry (O : Plane ≃ₗᵢ[ℝ] Plane) (U : Set Plane) (f : Plane → ℝ) :
    ∫ y in O ⁻¹' U, f (O y) = ∫ x in U, f x :=
  (measurePreserving_isometry_restrict O U).integral_comp
    O.toHomeomorph.measurableEmbedding f

end Spaces

open Spaces

variable {U : Set Plane} {u : Plane → ℝ} {p : Plane → Plane}

/-- `H¹` under a linear isometry of the plane. -/
theorem IsH1.comp_isometry (h : IsH1 U u p) (O : Plane ≃ₗᵢ[ℝ] Plane) :
    IsH1 (O ⁻¹' U) (fun y => u (O y)) (fun y => O.symm (p (O y))) where
  memLp := memLp_comp_isometry O h.memLp
  gradMemLp := O.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
    (memLp_comp_isometry O h.gradMemLp)
  weakGrad φ hφ i := by
    set ψ : Plane → ℝ := fun x => φ (O.symm x) with hψdef
    have hψ : IsTest U ψ := isTest_comp_isometry_symm O hφ
    have hφψ : φ = fun y => ψ (O y) := by
      funext y; simp [hψdef]
    set v : Plane := O (EuclideanSpace.single i 1) with hv
    have hdec : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext j; fin_cases j <;> simp
    have hd : ∀ x, fderiv ℝ ψ x v = v 0 * fderiv ℝ ψ x (EuclideanSpace.single 0 1) +
        v 1 * fderiv ℝ ψ x (EuclideanSpace.single 1 1) := fun x => by
      conv_lhs => rw [hdec]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have a : ∫ y in O ⁻¹' U, u (O y) * fderiv ℝ φ y (EuclideanSpace.single i 1) =
        ∫ x in U, u x * fderiv ℝ ψ x v := by
      rw [← setIntegral_comp_isometry O U]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      conv_lhs => rw [hφψ, fderiv_comp_isometry, ← hv]
    have b : ∫ y in O ⁻¹' U, (O.symm (p (O y))) i * φ y = ∫ x in U, ⟪p x, v⟫ * ψ x := by
      rw [← setIntegral_comp_isometry O U]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have e : (O.symm (p (O y))) i = ⟪p (O y), v⟫ := by
        rw [hv, ← O.symm.inner_map_map, O.symm_apply_apply, EuclideanSpace.inner_single_right]
        simp
      simp only [e, hψdef, O.symm_apply_apply]
    have i1 : ∀ j : Fin 2, Integrable
        (fun x => u x * fderiv ℝ ψ x (EuclideanSpace.single j 1)) (volume.restrict U) := fun j =>
      h.memLp.integrable_mul (hψ.memLp_fderiv_apply _ 2 _)
    have i2 : ∀ j : Fin 2, Integrable (fun x => p x j * ψ x) (volume.restrict U) := fun j =>
      (memLp_apply h.gradMemLp j).integrable_mul (hψ.memLp 2 _)
    have l : ∫ x in U, u x * fderiv ℝ ψ x v =
        v 0 * (∫ x in U, u x * fderiv ℝ ψ x (EuclideanSpace.single 0 1)) +
          v 1 * ∫ x in U, u x * fderiv ℝ ψ x (EuclideanSpace.single 1 1) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((i1 0).const_mul _) ((i1 1).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hd]
      ring
    have r : ∫ x in U, ⟪p x, v⟫ * ψ x =
        v 0 * (∫ x in U, p x 0 * ψ x) + v 1 * ∫ x in U, p x 1 * ψ x := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((i2 0).const_mul _) ((i2 1).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have e : ⟪p x, v⟫ = v 0 * p x 0 + v 1 * p x 1 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [e]
      ring
    rw [a, b, l, r, h.weakGrad ψ hψ 0, h.weakGrad ψ hψ 1]
    ring

/-- `H¹₀` under a linear isometry of the plane. -/
theorem IsH10.comp_isometry (h : IsH10 U u p) (O : Plane ≃ₗᵢ[ℝ] Plane) :
    IsH10 (O ⁻¹' U) (fun y => u (O y)) (fun y => O.symm (p (O y))) := by
  obtain ⟨φ, hφ, h1, h2⟩ := h.approx
  have h' := h.toIsH1.comp_isometry O
  have hmp := measurePreserving_isometry_restrict O U
  refine IsH10.of_tendsto_test (fun n => isTest_comp_isometry O (hφ n)) h'.memLp h'.gradMemLp ?_ ?_
  · refine h1.congr fun n => ?_
    exact (eLpNorm_comp_measurePreserving
      (((hφ n).memLp 2 _).sub h.memLp).aestronglyMeasurable hmp).symm
  · refine h2.congr fun n => ?_
    have hm : MemLp (fun x => ∇ (φ n) x - p x) 2 (volume.restrict U) :=
      ((hφ n).memLp_gradient 2 _).sub h.gradMemLp
    rw [← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hmp]
    have hg : (fun y => ∇ (fun y => φ n (O y)) y - O.symm (p (O y))) =
        fun y => O.symm (∇ (φ n) (O y) - p (O y)) := by
      funext y
      rw [gradient_comp_isometry, map_sub]
    have hO := (memLp_comp_isometry O hm).aestronglyMeasurable
    rw [hg]
    exact eLpNorm_congr_norm_ae hO (O.symm.continuous.comp_aestronglyMeasurable hO)
      (Eventually.of_forall fun y => (O.symm.norm_map _).symm)

end PlanarDrift
