module

public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Proofs.Bg.Spaces.Test
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The functions `ψ_s = ringDensity s` and `ringPotential s` in the form in which the proofs of
Subsection 9.1 use them (§9.1): test functions with bounds of the gradient, of its
increments and of its second differences. Everything follows from `Density.Ring.Stmt`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensOctave

section calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First order Taylor bound for a function whose derivative is Lipschitz continuous. -/
lemma norm_taylor_le {f : Plane → F} {M : ℝ} (hf : Differentiable ℝ f)
    (hM : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ M * ‖x - y‖) (x z : Plane) :
    ‖f (x + z) - f x - fderiv ℝ f x z‖ ≤ M * ‖z‖ ^ 2 := by
  have hM0 : 0 ≤ M * ‖z‖ := by
    have := (norm_nonneg _).trans (hM (x + z) x)
    rwa [add_sub_cancel_left] at this
  have h := (convex_closedBall (0 : Plane) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w => f (x + w) - fderiv ℝ f x w)
    (f' := fun w => fderiv ℝ f (x + w) - fderiv ℝ f x) (C := M * ‖z‖) (x := 0) (y := z)
    (fun w _ => (((hasFDerivAt_comp_add_left x).2 (hf (x + w)).hasFDerivAt).sub
      (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt) (fun w hw => ?_)
    (mem_closedBall_self (norm_nonneg _)) (by simp)
  · simp only [add_zero, map_zero, sub_zero] at h
    calc _ = ‖f (x + z) - fderiv ℝ f x z - f x‖ := by congr 1; abel
      _ ≤ _ := h
      _ = _ := by ring
  · rw [mem_closedBall_zero_iff] at hw
    have h1 := hM (x + w) x
    rw [add_sub_cancel_left] at h1
    refine h1.trans ?_
    rcases (norm_nonneg z).eq_or_lt with h0 | h0
    · rw [← h0] at hw ⊢
      rw [le_antisymm hw (norm_nonneg _)]
    · have : 0 ≤ M := nonneg_of_mul_nonneg_left hM0 h0
      gcongr

/-- Second differences of a function whose derivative is Lipschitz continuous. -/
lemma norm_second_difference_le {f : Plane → F} {M : ℝ} (hf : Differentiable ℝ f)
    (hM : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ M * ‖x - y‖) (x z : Plane) :
    ‖f (x + z) + f (x - z) - (2 : ℝ) • f x‖ ≤ 2 * M * ‖z‖ ^ 2 := by
  have h1 := norm_taylor_le hf hM x z
  have h2 := norm_taylor_le hf hM x (-z)
  rw [norm_neg, ← sub_eq_add_neg, map_neg] at h2
  calc _ = ‖(f (x + z) - f x - fderiv ℝ f x z) + (f (x - z) - f x - -fderiv ℝ f x z)‖ := by
        congr 1; rw [two_smul]; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

lemma norm_sub_le_of_fderiv {f : Plane → F} {M : ℝ} (hf : Differentiable ℝ f)
    (hM : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (x y : Plane) : ‖f x - f y‖ ≤ M * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z) (fun z _ => hM z)
    (mem_univ y) (mem_univ x)

lemma lipschitz_fderiv {f : Plane → F} {M : ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) (x y : Plane) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ M * ‖x - y‖ := by
  refine norm_sub_le_of_fderiv ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
    (by norm_num)) (fun z => ?_) x y
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact hM z

lemma gradient_eq_toDual (f : Plane → ℝ) (x : Plane) :
    ∇ f x = (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x) := rfl

end calculus

/-! ### Bounds of derivatives up to the third order -/

/-- A smooth function `f` with compact support in the closed disk of radius `R`, with the bounds
`A 0, …, A 3` for the derivatives of order up to three, in the form which is used below. -/
structure Bump (f : Plane → ℝ) (R : ℝ) (A : ℕ → ℝ) : Prop where
  test : IsTest univ f
  zero_of : ∀ y, R < ‖y‖ → f y = 0
  grad_zero_of : ∀ y, R < ‖y‖ → ∇ f y = 0
  abs_le : ∀ y, |f y| ≤ A 0
  grad_le : ∀ y, ‖∇ f y‖ ≤ A 1
  grad_sub_le : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ A 2 * ‖x - y‖
  taylor : ∀ x z, |f (x + z) - f x - ⟪∇ f x, z⟫| ≤ A 2 * ‖z‖ ^ 2
  second : ∀ x z, ‖∇ f (x + z) + ∇ f (x - z) - (2 : ℝ) • ∇ f x‖ ≤ 2 * A 3 * ‖z‖ ^ 2

lemma bump_of {f : Plane → ℝ} {R : ℝ} {A : ℕ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h0 : ∀ y, R ≤ ‖y‖ → f y = 0) (hA : ∀ i y, ‖iteratedFDeriv ℝ i f y‖ ≤ A i) : Bump f R A := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd' : Differentiable ℝ (fderiv ℝ f) := hf'.differentiable (by norm_num)
  have b1 (y : Plane) : ‖fderiv ℝ f y‖ ≤ A 1 := by
    rw [← norm_iteratedFDeriv_one]; exact hA 1 y
  have l2 := lipschitz_fderiv hf (hA 2)
  have l3 := lipschitz_fderiv (M := A 3) hf' fun y => by
    rw [norm_iteratedFDeriv_fderiv]; exact hA 3 y
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) R)
      fun y hy => by
        rw [mem_closedBall_zero_iff]
        by_contra h
        exact hy (h0 y (not_le.1 h).le)
  refine ⟨⟨hf, hc, subset_univ _⟩, fun y hy => h0 y hy.le, fun y hy => ?_, fun y => ?_, fun y => ?_,
    fun x y => ?_, fun x z => ?_, fun x z => ?_⟩
  · have h1 : f =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact h0 z (le_of_lt hz)
    rw [h1.gradient_eq, gradient_fun_const]
  · have := hA 0 y
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  · rw [Basic.norm_gradient_eq]; exact b1 y
  · rw [gradient_eq_toDual, gradient_eq_toDual, ← map_sub, LinearIsometryEquiv.norm_map]
    exact l2 x y
  · rw [inner_gradient_left, ← Real.norm_eq_abs]
    exact norm_taylor_le hd l2 x z
  · have h := norm_second_difference_le hd' l3 x z
    rw [← (InnerProductSpace.toDual ℝ Plane).symm.norm_map, map_sub, map_add,
      two_smul, map_add] at h
    rw [two_smul]
    exact h

lemma Bump.continuous_grad {f : Plane → ℝ} {R : ℝ} {A : ℕ → ℝ} (h : Bump f R A) :
    Continuous (∇ f) := by
  have h1 : Continuous (fderiv ℝ f) := h.test.contDiff.continuous_fderiv (by simp)
  exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp h1

/-- The two functions of §9.1 and §9.1. The constant is universal. -/
lemma exists_bumps (hR : Density.Ring.Stmt) : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, 0 < s →
    Bump (ringPotential s) (2 * s) (fun i => C / s ^ i) ∧
    Bump (ringDensity s) s (fun i => C / s ^ (2 + i)) := by
  obtain ⟨h1, h2⟩ := hR
  choose D hD using h2
  -- only orders up to three matter; larger orders have a trivial bound
  obtain ⟨h1', h2'⟩ : (∀ i, ∀ s : ℝ, 0 < s → ∀ y, ‖iteratedFDeriv ℝ i (ringDensity s) y‖ ≤
      |D i| * (s ^ (2 + i))⁻¹) ∧ ∀ i, ∀ s : ℝ, 0 < s → ∀ y,
        ‖iteratedFDeriv ℝ i (ringPotential s) y‖ ≤ |D i| * (s ^ i)⁻¹ :=
    ⟨fun i s hs y => (hD i s hs y).1.trans (by gcongr; exact le_abs_self _),
      fun i s hs y => (hD i s hs y).2.trans (by gcongr; exact le_abs_self _)⟩
  set C := 1 + |D 0| + |D 1| + |D 2| + |D 3| with hC
  have key {f : Plane → ℝ} {R : ℝ} {B : ℕ → ℝ} (h : Bump f R B) {A : ℕ → ℝ}
      (hAB : ∀ i ≤ 3, B i ≤ A i) : Bump f R A := {
    test := h.test,
    zero_of := h.zero_of,
    grad_zero_of := h.grad_zero_of,
    abs_le := fun y => (h.abs_le y).trans (hAB 0 (by norm_num)),
    grad_le := fun y => (h.grad_le y).trans (hAB 1 (by norm_num)),
    grad_sub_le := fun x y => (h.grad_sub_le x y).trans (by gcongr; exact hAB 2 (by norm_num)),
    taylor := fun x y => (h.taylor x y).trans (by gcongr; exact hAB 2 (by norm_num)),
    second := fun x y => (h.second x y).trans (by gcongr; exact hAB 3 (by norm_num)) }
  have hDC : ∀ i ≤ 3, |D i| ≤ C := by
    have := abs_nonneg (D 0); have := abs_nonneg (D 1)
    have := abs_nonneg (D 2); have := abs_nonneg (D 3)
    intro i hi
    interval_cases i <;> rw [hC] <;> linarith
  refine ⟨C, ?_, fun s hs => ⟨?_, ?_⟩⟩
  · have := abs_nonneg (D 0); have := abs_nonneg (D 1)
    have := abs_nonneg (D 2); have := abs_nonneg (D 3)
    linarith
  · obtain ⟨-, -, -, -, -, -, a, b, -⟩ := h1 s hs
    refine key (bump_of a b fun i y => h2' i s hs y) fun i hi => ?_
    rw [div_eq_mul_inv]
    gcongr
    exact hDC i hi
  · obtain ⟨a, -, b, -⟩ := h1 s hs
    refine key (bump_of a (fun y hy => ?_) fun i y => h1' i s hs y) fun i hi => ?_
    · by_contra h
      exact absurd (b y h).2 (not_lt.2 hy)
    · rw [div_eq_mul_inv]
      gcongr
      exact hDC i hi

/-- The gradient of the potential vanishes near the centre. -/
lemma gradient_ringPotential_eq_zero (hR : Density.Ring.Stmt) {s : ℝ} (hs : 0 < s) {y : Plane}
    (hy : ‖y‖ < s / 2) : ∇ (ringPotential s) y = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hR.1 s hs
  have h1 : ringPotential s =ᶠ[nhds y] fun _ => ringPotential s 0 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact h z (le_of_lt hz)
  rw [h1.gradient_eq, gradient_fun_const]

/-! ### Translations and reflections -/

lemma gradient_comp_sub (f : Plane → ℝ) (a x : Plane) : ∇ (fun y => f (y - a)) x = ∇ f (x - a) := by
  rw [gradient_eq_toDual, gradient_eq_toDual, fderiv_comp_sub]

lemma gradient_comp_const_sub {f : Plane → ℝ} (hf : Differentiable ℝ f) (a x : Plane) :
    ∇ (fun y => f (a - y)) x = -∇ f (a - x) := by
  rw [gradient_eq_toDual, gradient_eq_toDual, ← map_neg]
  congr 1
  have h := (hf (a - x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_sub a)
  refine h.fderiv.trans ?_
  ext v
  simp

/-- A bump function around the point `a`. -/
lemma Bump.isTest_comp_sub {f : Plane → ℝ} {R : ℝ} {A : ℕ → ℝ} (h : Bump f R A) (a : Plane) :
    IsTest univ fun y => f (y - a) :=
  ⟨h.test.contDiff.comp (contDiff_id.sub contDiff_const),
    h.test.compact.comp_homeomorph (Homeomorph.subRight a), subset_univ _⟩

lemma Bump.isTest_comp_const_sub {f : Plane → ℝ} {R : ℝ} {A : ℕ → ℝ} (h : Bump f R A) (a : Plane) :
    IsTest univ fun y => f (a - y) :=
  ⟨h.test.contDiff.comp (contDiff_const.sub contDiff_id),
    h.test.compact.comp_homeomorph (Homeomorph.subLeft a), subset_univ _⟩

end PlanarDrift.DensOctave
