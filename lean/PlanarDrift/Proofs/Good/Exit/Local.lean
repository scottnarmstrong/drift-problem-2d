module

public import PlanarDrift.Defs.Gauged
public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
public import PlanarDrift.Proofs.Bg.SpacesNew.Local

/-! Section 8, tools for the gauge identities (`x.s8.unit`, §6.1): an equation in an open set
with locally integrable data is a local statement, that is, it holds in the open set if and only if
it holds in each square whose closure is contained in the open set. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodExit

open Spaces DirichletAux

/-- The pairing of an integrable field with a test function is integrable. -/
theorem integrable_test {μ : Measure Plane} {U : Set Plane}
    {A : Plane → Plane} {a φ : Plane → ℝ} (hA : Integrable A μ) (ha : Integrable a μ)
    (hφ : IsTest U φ) : Integrable (fun x => ⟪A x, ∇ φ x⟫ + a x * φ x) μ := by
  obtain ⟨C, hC⟩ := hφ.compact.exists_bound_of_continuous hφ.continuous
  obtain ⟨D, hD⟩ := hφ.hasCompactSupport_gradient.exists_bound_of_continuous hφ.continuous_gradient
  refine Integrable.add ?_ ?_
  · refine (hA.norm.mul_const D).mono'
      (hA.aestronglyMeasurable.inner hφ.continuous_gradient.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_left (hD x) (norm_nonneg _))
  · exact ha.mul_bdd hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hC)

/-- The integral of the pairing with a test function does not depend on the open set. -/
theorem setIntegral_test_eq {V W : Set Plane} {A : Plane → Plane} {a φ : Plane → ℝ}
    (hφ : IsTest V φ) (hVW : V ⊆ W) :
    ∫ x in W, (⟪A x, ∇ φ x⟫ + a x * φ x) = ∫ x in V, (⟪A x, ∇ φ x⟫ + a x * φ x) := by
  have h : ∀ W', V ⊆ W' → ∫ x in W', (⟪A x, ∇ φ x⟫ + a x * φ x) =
      ∫ x, (⟪A x, ∇ φ x⟫ + a x * φ x) := fun W' hW' =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hx' : x ∉ V := fun h => hx (hW' h)
      rw [hφ.gradient_eq_zero_of_notMem hx', hφ.eq_zero_of_notMem hx']
      simp
  rw [h W hVW, h V Subset.rfl]

theorem integrableOn_test_of_subset {V W : Set Plane} {A : Plane → Plane}
    {a φ : Plane → ℝ} (hφ : IsTest V φ)
    (hi : IntegrableOn (fun x => ⟪A x, ∇ φ x⟫ + a x * φ x) V) :
    IntegrableOn (fun x => ⟪A x, ∇ φ x⟫ + a x * φ x) W := by
  have h0 : ∀ x ∉ V, ⟪A x, ∇ φ x⟫ + a x * φ x = 0 := fun x hx => by
    rw [hφ.gradient_eq_zero_of_notMem hx, hφ.eq_zero_of_notMem hx]
    simp
  exact ((integrableOn_iff_integrable_of_support_subset fun x hx => by
    by_contra h
    exact hx (h0 x h)).1 hi).integrableOn

/-- A test function in `U` is a sum of test functions in squares whose closures lie in `U`. -/
theorem exists_sum_squares {U : Set Plane} (hU : IsOpen U) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∃ (s : Finset {q : Plane × ℝ // closure (openSquare q.1 q.2) ⊆ U})
      (ψ : {q : Plane × ℝ // closure (openSquare q.1 q.2) ⊆ U} → Plane → ℝ),
      (∀ i, IsTest (openSquare i.1.1 i.1.2) (ψ i)) ∧ (∀ x, φ x = ∑ i ∈ s, ψ i x) ∧
      ∀ x, ∇ φ x = ∑ i ∈ s, ∇ (ψ i) x := by
  have hc : U ⊆ ⋃ i : {q : Plane × ℝ // closure (openSquare q.1 q.2) ⊆ U},
      openSquare i.1.1 i.1.2 := by
    intro x hx
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU x hx
    have hsub : closure (openSquare x (ε / 2)) ⊆ U := by
      refine (closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall).trans
        ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hb)
      rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq,
        Real.dist_eq]
      have h0 := (hy 0).le
      have h1 := (hy 1).le
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [abs_nonneg (y 0 - x 0), abs_nonneg (y 1 - x 1)]
    refine mem_iUnion.2 ⟨⟨(x, ε / 2), hsub⟩, fun i => ?_⟩
    simp only [sub_self, abs_zero]
    positivity
  obtain ⟨s, ψ, hψ, hsum⟩ := hφ.exists_sum (fun i => isOpen_openSquare _ _) hc
  refine ⟨s, ψ, fun i => (hψ i).mono inter_subset_right, hsum, fun x => ?_⟩
  ext i
  have h : ∀ v, fderiv ℝ φ x v = ∑ j ∈ s, fderiv ℝ (ψ j) x v := fun v => by
    rw [show φ = fun x => ∑ j ∈ s, ψ j x from funext hsum,
      fderiv_fun_sum fun j _ => (hψ j).differentiable x]
    simp
  rw [gradient_apply, h, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [gradient_apply]

/-- With data which are integrable in the squares of `U`, the pairing with a test function in `U` is
integrable, and the integral vanishes for all test functions in `U` if and only if it does for those
in the squares. -/
theorem weak_local {U : Set Plane} (hU : IsOpen U) {A : Plane → Plane} {a : Plane → ℝ}
    (hA : ∀ z l, closure (openSquare z l) ⊆ U → IntegrableOn A (openSquare z l))
    (ha : ∀ z l, closure (openSquare z l) ⊆ U → IntegrableOn a (openSquare z l)) :
    (∀ φ, IsTest U φ → IntegrableOn (fun x => ⟪A x, ∇ φ x⟫ + a x * φ x) U) ∧
    ((∀ φ, IsTest U φ → ∫ x in U, (⟪A x, ∇ φ x⟫ + a x * φ x) = 0) ↔
      ∀ z l, closure (openSquare z l) ⊆ U → ∀ φ, IsTest (openSquare z l) φ →
        ∫ x in openSquare z l, (⟪A x, ∇ φ x⟫ + a x * φ x) = 0) := by
  have hs : ∀ z l, closure (openSquare z l) ⊆ U → openSquare z l ⊆ U := fun z l h =>
    subset_closure.trans h
  have hint : ∀ z l, closure (openSquare z l) ⊆ U → ∀ φ, IsTest (openSquare z l) φ →
      IntegrableOn (fun x => ⟪A x, ∇ φ x⟫ + a x * φ x) U := fun z l h φ hφ =>
    integrableOn_test_of_subset hφ
      (integrable_test (hA z l h) (ha z l h) hφ)
  have hdec : ∀ (s : Finset {q : Plane × ℝ // closure (openSquare q.1 q.2) ⊆ U})
      (ψ : {q : Plane × ℝ // closure (openSquare q.1 q.2) ⊆ U} → Plane → ℝ) (φ : Plane → ℝ),
      (∀ x, φ x = ∑ i ∈ s, ψ i x) → (∀ x, ∇ φ x = ∑ i ∈ s, ∇ (ψ i) x) →
      (fun x => ⟪A x, ∇ φ x⟫ + a x * φ x) =
        fun x => ∑ i ∈ s, (⟪A x, ∇ (ψ i) x⟫ + a x * ψ i x) := by
    intro s ψ φ h1 h2
    funext x
    rw [h1, h2, inner_sum, Finset.mul_sum, Finset.sum_add_distrib]
  refine ⟨fun φ hφ => ?_, fun h z l hz φ hφ => ?_, fun h φ hφ => ?_⟩
  · obtain ⟨s, ψ, hψ, h1, h2⟩ := exists_sum_squares hU hφ
    rw [hdec s ψ φ h1 h2]
    exact integrable_finsetSum _ fun i _ => hint _ _ i.2 _ (hψ i)
  · rw [← setIntegral_test_eq hφ (hs z l hz)]
    exact h φ (hφ.mono (hs z l hz))
  · obtain ⟨s, ψ, hψ, h1, h2⟩ := exists_sum_squares hU hφ
    rw [hdec s ψ φ h1 h2, integral_finsetSum _ fun i _ => hint _ _ i.2 _ (hψ i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [setIntegral_test_eq (hψ i) (hs _ _ i.2)]
    exact h _ _ i.2 _ (hψ i)

end GoodExit

end PlanarDrift
