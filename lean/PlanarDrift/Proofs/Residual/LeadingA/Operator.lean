module

public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Proofs.Residual.LeadingB.Op

/-! The operator `𝓑φ = φ - Δφ - (σ-1)∇∇·φ` of §11.1, for the local residual, §11.4: it is
continuous for `φ ∈ C²`, it has the support of `φ`, it is bounded by the norm of `C²`, uniformly for
bounded `σ`, and it commutes with translations. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.LeadingLocal

/-- The divergence as a linear function of the derivative. -/
private noncomputable def divL : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.apply ℝ Plane (EuclideanSpace.single 0 1)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.apply ℝ Plane (EuclideanSpace.single 1 1))

private lemma divergence_eq (φ : Plane → Plane) : divergence φ = fun x => divL (fderiv ℝ φ x) := by
  funext x
  simp [divergence, divL]

private lemma laplacian_eq (φ : Plane → Plane) (x : Plane) :
    Δ φ x = ∑ i : Fin 2, iteratedFDeriv ℝ 2 φ x
      ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i] := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 2) ℝ)]

variable {φ : Plane → Plane}

private lemma fderiv_div (h : ContDiff ℝ 2 φ) (x : Plane) :
    fderiv ℝ (divergence φ) x = divL.comp (fderiv ℝ (fderiv ℝ φ) x) := by
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [divergence_eq]
  exact (divL.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

theorem continuous_op (h : ContDiff ℝ 2 φ) (σ : ℝ) : Continuous (resolventOp σ φ) := by
  have h1 : Continuous (Δ φ) := by
    rw [funext (laplacian_eq φ)]
    have := h.continuous_iteratedFDeriv (m := 2) le_rfl
    fun_prop
  have h2 : Continuous (∇ (divergence φ)) := by
    have h3 := (h.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
    have e : ∇ (divergence φ) = fun x =>
        (InnerProductSpace.toDual ℝ Plane).symm (divL.comp (fderiv ℝ (fderiv ℝ φ) x)) := by
      funext x
      rw [gradient, fderiv_div h]
    rw [e]
    exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (continuous_const.clm_comp h3)
  have h4 : Continuous fun x => (σ - 1) • ∇ (divergence φ) x := by fun_prop
  exact (h.continuous.sub h1).sub h4

/-- The bound of `𝓑φ` at a point by `φ` and its second derivative there. -/
theorem exists_norm_op_le (s : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ σ : ℝ, |σ - 1| ≤ s → ∀ φ : Plane → Plane,
    ContDiff ℝ 2 φ → ∀ x, ‖resolventOp σ φ x‖ ≤ K * (‖φ x‖ + ‖iteratedFDeriv ℝ 2 φ x‖) := by
  refine ⟨3 + |s| * ‖divL‖, by positivity, fun σ hσ φ h x => ?_⟩
  set M := ‖iteratedFDeriv ℝ 2 φ x‖ with hM
  have h1 : ‖Δ φ x‖ ≤ 2 * M := by
    rw [laplacian_eq, Fin.sum_univ_two, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    · refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
      simp [Fin.prod_univ_two, hM]
  have h2 : ‖∇ (divergence φ) x‖ ≤ ‖divL‖ * M := by
    rw [gradient, LinearIsometryEquiv.norm_map, fderiv_div h, hM, ← LeadingB.norm_fderiv_fderiv]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have h3 : |σ - 1| ≤ |s| := hσ.trans (le_abs_self s)
  have hM0 : 0 ≤ M := norm_nonneg _
  have hD := norm_nonneg divL
  calc ‖resolventOp σ φ x‖ ≤ ‖φ x‖ + ‖Δ φ x‖ + ‖(σ - 1) • ∇ (divergence φ) x‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ ‖φ x‖ + 2 * M + |s| * (‖divL‖ * M) := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
    _ ≤ _ := by
        nlinarith [norm_nonneg (φ x), mul_nonneg (mul_nonneg (abs_nonneg s) hD)
          (norm_nonneg (φ x))]

/-- `𝓑` commutes with translations. -/
theorem op_translate (σ : ℝ) (φ : Plane → Plane) (w y : Plane) :
    resolventOp σ (fun u => φ (u + w)) y = resolventOp σ φ (y + w) := by
  have h1 : divergence (fun u => φ (u + w)) = fun u => divergence φ (u + w) := by
    funext u
    simp only [divergence, fderiv_comp_add_right]
  have h2 : Δ (fun u => φ (u + w)) y = Δ φ (y + w) := by
    simp only [laplacian_eq, iteratedFDeriv_comp_add_right]
  simp only [resolventOp, h1, h2, gradient, fderiv_comp_add_right]

/-- A constant `K` for the bounds with test functions. -/
theorem exists_op_test_le (s : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ σ : ℝ, |σ - 1| ≤ s →
    ∀ (U : Set Plane) (B : ℝ) (φ : Plane → Plane), IsCkTest 2 1 U B φ →
      0 ≤ B ∧ (∀ x, ‖resolventOp σ φ x‖ ≤ K * B) ∧ ∀ x ∉ U, resolventOp σ φ x = 0 := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_op_le s
  refine ⟨2 * K, by positivity, fun σ hσ U B φ h => ?_⟩
  have h0 : ∀ x, ‖φ x‖ ≤ B := fun x => by simpa using h.bound 0 (by norm_num) x
  have h2 : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ B := fun x => by simpa using h.bound 2 le_rfl x
  refine ⟨(norm_nonneg _).trans (h0 0), fun x => (hK σ hσ φ h.contDiff x).trans ?_,
    fun x hx => LeadingB.resolventOp_eq_zero h.contDiff σ fun h' => hx (h.support h')⟩
  nlinarith [h0 x, h2 x]

/-- A test function after a translation. -/
theorem isCkTest_translate {n : ℕ} {B l : ℝ} {c w : Plane}
    (h : IsCkTest n 1 (openSquare (c + w) l) B φ) :
    IsCkTest n 1 (openSquare c l) B fun y => φ (y + w) := by
  have e : (fun y => φ (y + w)) = φ ∘ (Homeomorph.addRight w) := rfl
  refine ⟨h.contDiff.comp (contDiff_id.add contDiff_const), ?_, ?_, fun j hj y => ?_⟩
  · rw [e]; exact h.compact.comp_homeomorph _
  · rw [e, tsupport_comp_eq_preimage]
    intro y hy i
    have := h.support hy i
    simpa [add_sub_add_right_eq_sub] using this
  · rw [iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := φ) j w]
    exact h.bound j hj _

/-- The integral of a field against `𝓑φ`, by the integral of the field over the support. -/
theorem exists_integral_op_le (s : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ σ : ℝ, |σ - 1| ≤ s →
    ∀ (c : Plane) (B : ℝ) (φ : Plane → Plane), IsCkTest 2 1 (openSquare c 4) B φ →
      ∀ f : Plane → Plane, IntegrableOn f (openSquare c 4) →
      |∫ y, ⟪f y, resolventOp σ φ y⟫| ≤ K * B * ∫ y in openSquare c 4, ‖f y‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_op_test_le s
  refine ⟨K, hK0, fun σ hσ c B φ h f hf => ?_⟩
  obtain ⟨hB, h1, h2⟩ := hK σ hσ _ B φ h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openSquare c 4)
    fun y hy => by rw [h2 y hy, inner_zero_right], ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (.of_forall fun y => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _)

end PlanarDrift.LeadingLocal
