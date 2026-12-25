module

public import PlanarDrift.Statements.Bg.Spaces
public import PlanarDrift.Proofs.Bg.Spaces.Basic

/-! Target `Bg.H1OfContDiff`, node `b.h1` (used without a proof at §6.1): a function of class
`C¹` is in `H¹` with its classical gradient. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift

open Spaces

theorem Bg.H1OfContDiff.proof : Bg.H1OfContDiff.Stmt := by
  intro U hU u hu h2 h2'
  refine ⟨h2, h2', fun φ hφ i => ?_⟩
  have hs1 : ∀ x ∉ U, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := fun x hx => by
    rw [hφ.fderiv_eq_zero_of_notMem hx]; simp
  have hs2 : ∀ x ∉ U, ∇ u x i * φ x = 0 := fun x hx => by
    rw [hφ.eq_zero_of_notMem hx, mul_zero]
  have hs3 : ∀ x ∉ U, u x * φ x = 0 := fun x hx => by
    rw [hφ.eq_zero_of_notMem hx, mul_zero]
  have ext : ∀ f : Plane → ℝ, (∀ x ∉ U, f x = 0) → Integrable f (volume.restrict U) →
      Integrable f := fun f h0 hf =>
    (integrableOn_iff_integrable_of_support_subset fun x hx => by
      by_contra h
      exact hx (h0 x h)).1 hf
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hs2]
  have i1 := ext _ hs1 (h2.integrable_mul (hφ.memLp_fderiv_apply _ 2 _))
  have i2 := ext _ hs2 ((memLp_apply h2' i).integrable_mul (hφ.memLp 2 _))
  have i3 := ext _ hs3 (h2.integrable_mul (hφ.memLp 2 _))
  simp only [gradient_apply] at i2 ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i2 i1 i3
    (fun x hx => (hu.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hφ.support hx)))
    fun x _ => hφ.differentiable x

end PlanarDrift
