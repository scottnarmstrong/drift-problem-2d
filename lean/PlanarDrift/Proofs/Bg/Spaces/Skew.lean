-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Proofs.Bg.Spaces.Rot
public import PlanarDrift.Proofs.Bg.Spaces.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Node `b.h1`: the gradient of an `H¹₀` function has mean zero, and the field `J∇u` has no
divergence, tested in `H¹₀`. For the targets `Bg.H10MeanGrad` and `Bg.ConstantSkew` (§3.1,
§12.3). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift

open Spaces

/-- The mean of the gradient of an `H¹₀` function on a bounded open set is zero. -/
theorem IsH10.integral_grad {U : Set Plane} (hb : Bornology.IsBounded U) {w : Plane → ℝ}
    {r : Plane → Plane} (h : IsH10 U w r) : ∫ x in U, r x = 0 := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  obtain ⟨φ, hφ, -, h2⟩ := h.approx
  have key : ∀ i : Fin 2, ∫ x in U, r x i = 0 := by
    intro i
    have hn : ∀ n, MemLp (fun x => ∇ (φ n) x i) 2 (volume.restrict U) := fun n =>
      memLp_apply ((hφ n).memLp_gradient 2 _) i
    have h3 : Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x i - r x i) 2 (volume.restrict U))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
        fun n => eLpNorm_apply_le
          (((hφ n).memLp_gradient 2 _).sub h.gradMemLp).aestronglyMeasurable i
    have a := tendsto_integral_mul (g := fun _ => (1 : ℝ)) hn (memLp_apply h.gradMemLp i)
      (memLp_const 1) h3
    simp only [mul_one] at a
    refine tendsto_nhds_unique a (tendsto_const_nhds.congr fun n => ?_)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [(hφ n).gradient_eq_zero_of_notMem hx]; rfl]
    simp only [gradient_apply]
    exact ((hφ n).integral_fderiv_apply _).symm
  have hi : Integrable r (volume.restrict U) := h.gradMemLp.integrable one_le_two
  ext i
  have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi
  simp only [PiLp.proj_apply] at this
  rw [← this, key i]
  rfl

/-- A partial derivative of a test function is a test function. -/
theorem IsTest.fderiv_apply {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ) (v : Plane) :
    IsTest U fun x => fderiv ℝ φ x v :=
  ⟨(hφ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const,
    hφ.hasCompactSupport_fderiv_apply v, (tsupport_fderiv_apply_subset ℝ v).trans hφ.support⟩

/-- The mixed derivatives of a test function agree. -/
theorem IsTest.fderiv_fderiv_comm {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ)
    (x v w : Plane) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fun y => fderiv ℝ φ y w) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).differentiable (by simp) x
  have hs : IsSymmSndFDerivAt ℝ φ x :=
    hφ.contDiff.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  have e : ∀ a b : Plane,
      fderiv ℝ (fun y => fderiv ℝ φ y a) x b = fderiv ℝ (fderiv ℝ φ) x b a := fun a b => by
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  rw [e, e]
  exact hs.eq w v

/-- The gradient of an `H¹` function is rotation free against test functions, hence orthogonal to
the rotated gradients. -/
theorem IsH10.integral_inner_rot {U : Set Plane} {u w : Plane → ℝ} {p r : Plane → Plane}
    (hu : IsH1 U u p) (hw : IsH10 U w r) : ∫ x in U, ⟪rot (p x), r x⟫ = 0 := by
  obtain ⟨φ, hφ, -, h2⟩ := hw.approx
  have hr : ∀ i : Fin 2, ∀ n, MemLp (fun x => ∇ (φ n) x i) 2 (volume.restrict U) := fun i n =>
    memLp_apply ((hφ n).memLp_gradient 2 _) i
  have hlim : ∀ i : Fin 2,
      Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x i - r x i) 2 (volume.restrict U))
        atTop (𝓝 0) := fun i =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => eLpNorm_apply_le
        (((hφ n).memLp_gradient 2 _).sub hw.gradMemLp).aestronglyMeasurable i
  have t : ∀ i j : Fin 2, Tendsto (fun n => ∫ x in U, ∇ (φ n) x j * p x i) atTop
      (𝓝 (∫ x in U, r x j * p x i)) := fun i j =>
    tendsto_integral_mul (hr j) (memLp_apply hw.gradMemLp j) (memLp_apply hu.gradMemLp i) (hlim j)
  have swap : ∀ n, ∫ x in U, ∇ (φ n) x 1 * p x 0 = ∫ x in U, ∇ (φ n) x 0 * p x 1 := by
    intro n
    have a := hu.weakGrad _ ((hφ n).fderiv_apply (EuclideanSpace.single 1 1)) 0
    have b := hu.weakGrad _ ((hφ n).fderiv_apply (EuclideanSpace.single 0 1)) 1
    have c : ∫ x in U, u x * fderiv ℝ (fun y => fderiv ℝ (φ n) y (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 0 1) =
        ∫ x in U, u x * fderiv ℝ (fun y => fderiv ℝ (φ n) y (EuclideanSpace.single 0 1)) x
          (EuclideanSpace.single 1 1) := by
      simp only [(hφ n).fderiv_fderiv_comm _ (EuclideanSpace.single 1 1)]
    rw [a, b, neg_inj] at c
    simp only [gradient_apply, mul_comm (fderiv ℝ (φ n) _ _)]
    exact c
  have e : ∫ x in U, r x 1 * p x 0 = ∫ x in U, r x 0 * p x 1 :=
    tendsto_nhds_unique (t 0 1) ((t 1 0).congr fun n => (swap n).symm)
  have i1 : Integrable (fun x => r x 1 * p x 0) (volume.restrict U) :=
    (memLp_apply hw.gradMemLp 1).integrable_mul (memLp_apply hu.gradMemLp 0)
  have i2 : Integrable (fun x => r x 0 * p x 1) (volume.restrict U) :=
    (memLp_apply hw.gradMemLp 0).integrable_mul (memLp_apply hu.gradMemLp 1)
  have : ∫ x in U, ⟪rot (p x), r x⟫ = ∫ x in U, (r x 1 * p x 0 - r x 0 * p x 1) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_rot]
    ring
  rw [this, integral_sub i1 i2, e, sub_self]

end PlanarDrift
