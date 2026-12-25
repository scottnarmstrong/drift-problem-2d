module

public import PlanarDrift.Statements.Bg.Spaces
public import PlanarDrift.Proofs.Bg.Spaces.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Target `Bg.H1Local`, node `b.h1` (used to glue functions in Proposition 8.13, §8.3): to be in
`H¹` is a local property. A partition of unity on the support of the test function. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace Manifold

namespace PlanarDrift

open Spaces

/-- A test function in the union of a family of open sets is a finite sum of test functions, each of
them in one member of the family. -/
theorem IsTest.exists_sum {ι : Type*} {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ)
    {V : ι → Set Plane} (hV : ∀ i, IsOpen (V i)) (hc : U ⊆ ⋃ i, V i) :
    ∃ (s : Finset ι) (ψ : ι → Plane → ℝ), (∀ i, IsTest (U ∩ V i) (ψ i)) ∧
      ∀ x, φ x = ∑ i ∈ s, ψ i x := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Plane)
    (isClosed_tsupport φ) V hV (hφ.support.trans hc)
  have hfin : {i | (Function.support (ρ i) ∩ tsupport φ).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hφ.compact
  refine ⟨hfin.toFinset, fun i x => ρ i x * φ x, fun i => ?_, fun x => ?_⟩
  · have h1 := hφ.smooth_mul (ρ i).contMDiff.contDiff
    exact ⟨h1.contDiff, h1.compact, subset_inter h1.support
      ((tsupport_mul_subset_left (f := ρ i) (g := φ)).trans (hρ i))⟩
  · by_cases hx : x ∈ tsupport φ
    · have h1 : ∑ i ∈ hfin.toFinset, ρ i x = 1 := by
        rw [← ρ.sum_eq_one hx]
        refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
        rw [Finite.coe_toFinset]
        exact ⟨x, hi, hx⟩
      rw [← Finset.sum_mul, h1, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]

theorem Bg.H1Local.proof : Bg.H1Local.Stmt := by
  intro U hU u p hu hp hloc
  refine ⟨hu, hp, fun φ hφ i => ?_⟩
  choose! V hVo hxV hV using hloc
  obtain ⟨s, ψ, hψ, hsum⟩ := hφ.exists_sum (V := fun x : U => V x) (fun x => hVo x x.2)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxV x hx⟩
  have hψU : ∀ j, IsTest U (ψ j) := fun j => (hψ j).mono inter_subset_left
  have hψV : ∀ j : U, IsTest (V j) (ψ j) := fun j => (hψ j).mono inter_subset_right
  have hd : ∀ x v, fderiv ℝ φ x v = ∑ j ∈ s, fderiv ℝ (ψ j) x v := fun x v => by
    rw [show φ = fun x => ∑ j ∈ s, ψ j x from funext hsum,
      fderiv_fun_sum fun j _ => (hψU j).differentiable x]
    simp
  have key : ∀ j : U, ∫ x in U, u x * fderiv ℝ (ψ j) x (EuclideanSpace.single i 1) =
      -∫ x in U, p x i * ψ j x := fun j => by
    have h := (hV j j.2).weakGrad _ (hψV j) i
    have h1 : ∀ W, IsTest W (ψ j) →
        ∫ x in W, u x * fderiv ℝ (ψ j) x (EuclideanSpace.single i 1) =
          ∫ x, u x * fderiv ℝ (ψ j) x (EuclideanSpace.single i 1) := fun W hW =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hW.fderiv_eq_zero_of_notMem hx]; simp
    have h2 : ∀ W, IsTest W (ψ j) → ∫ x in W, p x i * ψ j x = ∫ x, p x i * ψ j x :=
      fun W hW => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hW.eq_zero_of_notMem hx, mul_zero]
    rw [h1 _ (hψU j), h2 _ (hψU j), ← h1 _ (hψV j), ← h2 _ (hψV j), h]
  simp only [hd, hsum, Finset.mul_sum]
  have i1 : ∀ j ∈ s, Integrable
      (fun x => u x * fderiv ℝ (ψ j) x (EuclideanSpace.single i 1)) (volume.restrict U) :=
    fun j _ => hu.integrable_mul ((hψU j).memLp_fderiv_apply _ 2 _)
  have i2 : ∀ j ∈ s, Integrable (fun x => p x i * ψ j x) (volume.restrict U) :=
    fun j _ => (memLp_apply hp i).integrable_mul ((hψU j).memLp 2 _)
  rw [integral_finsetSum _ i1, integral_finsetSum _ i2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => key j

end PlanarDrift
