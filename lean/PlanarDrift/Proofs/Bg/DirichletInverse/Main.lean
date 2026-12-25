module

public import PlanarDrift.Statements.Bg.Eigenvalue
public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
public import PlanarDrift.Proofs.Bg.Dirichlet.Space
public import PlanarDrift.Proofs.Bg.DirichletInverse.Compact
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! The target `Bg.DirichletInverse` (Theorem C, §13.3): the solution operator of
`-Δψ = F`, `ψ ∈ H¹₀(U)`, in `L²(U)`. With the embedding `J : H¹₀(U) → L²(U)` and the operator `A`
of the Dirichlet form it is `T = J A⁻¹ J*`. So it is bounded and linear, it is symmetric as the form
is, and it is compact as `J` is. As in `Bg.LaxMilgram`, the Hilbert space `H¹₀(U)` is an abstract
space `H` with the projections `P₁` to the function and `P₂` to the gradient. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

open DirichletAux Spaces

namespace DirichletInverse

variable {U : Set Plane} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Dirichlet form `∫ ∇u·∇v`. -/
theorem exists_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : H →L[ℝ] E) :
    ∃ B : H →L[ℝ] H →L[ℝ] ℝ, ∀ x y, B x y = ⟪P x, P y⟫ :=
  ⟨(innerSL ℝ).bilinearComp P P, fun _ _ => rfl⟩

/-- The Dirichlet form is coercive, by Poincaré's inequality. -/
theorem isCoercive_form (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (P₁ : H →L[ℝ] Lp ℝ 2 (volume.restrict U)) (P₂ : H →L[ℝ] Lp Plane 2 (volume.restrict U))
    (hH : ∀ x, IsH10 U (P₁ x) (P₂ x)) (hnorm : ∀ x, ‖x‖ ^ 2 = ‖P₁ x‖ ^ 2 + ‖P₂ x‖ ^ 2)
    {B : H →L[ℝ] H →L[ℝ] ℝ} (hB : ∀ x y, B x y = ⟪P₂ x, P₂ y⟫) : IsCoercive B := by
  obtain ⟨C, hC, hPo⟩ := Bg.Poincare.proof
  obtain ⟨l, hl, hUl⟩ := exists_subset_openSquare hb
  refine ⟨1 / (C * l ^ 2 + 1), by positivity, fun x => ?_⟩
  have hp := (hPo 0 l hl _ _).1 U hU hUl (hH x)
  have e1 := norm_toLp_sq (Lp.memLp (P₁ x))
  have e2 := norm_toLp_sq (Lp.memLp (P₂ x))
  rw [Lp.toLp_coeFn] at e1 e2
  simp only [Real.norm_eq_abs, sq_abs] at e1
  rw [← e1, ← e2] at hp
  rw [hB, real_inner_self_eq_norm_sq, mul_assoc, ← sq, hnorm, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith

/-- The integral of a product as the inner product in `L²`. -/
theorem inner_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F G : Lp E 2 (volume.restrict U)} {f g : Plane → E} (hF : F =ᵐ[volume.restrict U] f)
    (hG : G =ᵐ[volume.restrict U] g) : ⟪F, G⟫ = ∫ x in U, ⟪f x, g x⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF, hG] with x h1 h2
  rw [h1, h2]

/-- The solution operator, for a Hilbert space `H` which represents the pairs of `H¹₀(U)`. -/
theorem exists_operator [CompleteSpace H] (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (P₁ : H →L[ℝ] Lp ℝ 2 (volume.restrict U)) (P₂ : H →L[ℝ] Lp Plane 2 (volume.restrict U))
    (hH : ∀ x, IsH10 U (P₁ x) (P₂ x)) (hnorm : ∀ x, ‖x‖ ^ 2 = ‖P₁ x‖ ^ 2 + ‖P₂ x‖ ^ 2)
    (hrep : ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH10 U u p →
      ∃ x, P₁ x =ᵐ[volume.restrict U] u ∧ P₂ x =ᵐ[volume.restrict U] p) :
    ∃ T : Lp ℝ 2 (volume.restrict U) →L[ℝ] Lp ℝ 2 (volume.restrict U),
      IsCompactOperator T ∧ (∀ F G, ⟪T F, G⟫ = ⟪F, T G⟫) ∧
      ∀ F : Lp ℝ 2 (volume.restrict U),
        (∃ p, IsH10 U (T F) p ∧
          ∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x) ∧
        ∀ ψ p, IsH10 U ψ p →
          (∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x) →
          ψ =ᵐ[volume.restrict U] T F := by
  obtain ⟨B, hB⟩ := exists_form P₂
  have co := isCoercive_form hU hb P₁ P₂ hH hnorm hB
  let A : Lp ℝ 2 (volume.restrict U) →L[ℝ] H :=
    (co.continuousLinearEquivOfBilin.symm : H →L[ℝ] H).comp (ContinuousLinearMap.adjoint P₁)
  have hA : ∀ F y, B (A F) y = ⟪F, P₁ y⟫ := fun F y => by
    rw [← co.continuousLinearEquivOfBilin_apply]
    change ⟪co.continuousLinearEquivOfBilin (co.continuousLinearEquivOfBilin.symm _), y⟫ = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ContinuousLinearMap.adjoint_inner_left P₁ y F
  have hmul : ∀ (F : Lp ℝ 2 (volume.restrict U)) (φ : Plane → ℝ),
      ∫ x in U, ⟪F x, φ x⟫ = ∫ x in U, F x * φ x := fun F φ =>
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [RCLike.inner_apply, conj_trivial, mul_comm])
  refine ⟨P₁.comp A, (isCompactOperator_of_isH10 hU hb P₁ P₂ hH hnorm).comp_clm A,
    fun F G => ?_, fun F => ⟨⟨P₂ (A F), hH (A F), fun φ hφ => ?_⟩, fun ψ p h heq => ?_⟩⟩
  · change ⟪P₁ (A F), G⟫ = ⟪F, P₁ (A G)⟫
    exact (real_inner_comm _ _).trans ((hA G (A F)).symm.trans ((hB _ _).trans
      ((real_inner_comm _ _).trans ((hB _ _).symm.trans (hA F (A G))))))
  · obtain ⟨y, h1, h2⟩ := hrep φ (∇ φ) hφ.isH10
    rw [← inner_eq_integral .rfl h2, ← hB, hA, inner_eq_integral .rfl h1, hmul]
  · obtain ⟨x, h1, h2⟩ := hrep ψ p h
    have h3 : x = A F := by
      refine co.continuousLinearEquivOfBilin.injective (ext_inner_right ℝ fun y => ?_)
      rw [co.continuousLinearEquivOfBilin_apply, co.continuousLinearEquivOfBilin_apply, hA, hB,
        inner_eq_integral h2 .rfl, inner_eq_integral .rfl .rfl, hmul]
      have h4 := eq_of_isTest (g := 0) (h := 0) h.gradMemLp MemLp.zero MemLp.zero (Lp.memLp F)
        (fun φ hφ => by simpa using heq φ hφ) (hH y)
      simpa using h4
    change ψ =ᵐ[volume.restrict U] P₁ (A F)
    rw [← h3]
    exact h1.symm

end DirichletInverse

/-- The solution operator of the Dirichlet problem is linear, bounded, symmetric and compact. -/
theorem Bg.DirichletInverse.proof : Bg.DirichletInverse.Stmt := fun U hU hb =>
  PlanarDrift.DirichletInverse.exists_operator hU hb (H10Space.fst U) (H10Space.snd U)
    H10Space.isH10 H10Space.norm_sq
    fun _ _ h => ⟨H10Space.mk h, H10Space.coeFn_fst_mk h, H10Space.coeFn_snd_mk h⟩

end PlanarDrift
