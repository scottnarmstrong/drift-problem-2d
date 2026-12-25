module

public import PlanarDrift.Statements.Bg.Products
public import PlanarDrift.Statements.Bg.Spaces
public import PlanarDrift.Proofs.Bg.Spaces.Basic

/-! Node `b.h1.products`, targets `Bg.H1Parts` and `Bg.H1Mul` (§6.1, §11.3, §12.3):
integration by parts against `H¹₀(U)`, by density, and the product rule in `H¹(U)`. For a test
function `φ` the product `φ u` is in `H¹₀(U)`; integration by parts of `v` against it is the
product rule for `u v`, tested with `φ`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient ENNReal

namespace PlanarDrift

open Spaces

/-- Integration by parts for `u ∈ H¹(U)` and `w ∈ H¹₀(U)`. -/
theorem Bg.H1Parts.proof : Bg.H1Parts.Stmt := by
  intro U _ u w p r hu hw i
  obtain ⟨φ, hφ, h1, h2⟩ := hw.approx
  have h3 : Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x i - r x i) 2 (volume.restrict U))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => eLpNorm_apply_le
        (((hφ n).memLp_gradient 2 _).sub hw.gradMemLp).aestronglyMeasurable i
  have a := tendsto_integral_mul (fun n => memLp_apply ((hφ n).memLp_gradient 2 _) i)
    (memLp_apply hw.gradMemLp i) hu.memLp h3
  have b := tendsto_integral_mul (fun n => (hφ n).memLp 2 _) hw.memLp
    (memLp_apply hu.gradMemLp i) h1
  simp only [mul_comm (u _), mul_comm (p _ i)]
  refine tendsto_nhds_unique a (b.neg.congr fun n => ?_)
  have := hu.weakGrad _ (hφ n) i
  simp only [gradient_apply, mul_comm _ (u _), mul_comm _ (p _ i)]
  exact this.symm

/-- The product rule in `H¹(U)`, from the multiplication by test functions. -/
theorem Bg.H1Mul.proof_of (hC : Bg.H1Cutoff.Stmt) : Bg.H1Mul.Stmt := by
  intro U hU u v p q hu hv
  have key : ∀ φ, IsTest U φ → ∀ i : Fin 2,
      ∫ x in U, u x * v x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        -∫ x in U, (u x * q x i + v x * p x i) * φ x := by
    intro φ hφ i
    have hφu := hC U hU u p φ hu hφ
    have e := Bg.H1Parts.proof U hU v _ q _ hv hφu i
    have m1 : MemLp (fun x => φ x * p x i) 2 (volume.restrict U) :=
      (hφ.memLp ∞ _).fun_mul (r := 2) (memLp_apply hu.gradMemLp i)
    have m2 : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) * u x) 2
        (volume.restrict U) :=
      (hφ.memLp_fderiv_apply _ ∞ _).fun_mul (r := 2) hu.memLp
    have i1 : Integrable (fun x => v x * (φ x * p x i)) (volume.restrict U) :=
      hv.memLp.integrable_mul m1
    have i2 : Integrable (fun x => v x * (fderiv ℝ φ x (EuclideanSpace.single i 1) * u x))
        (volume.restrict U) := hv.memLp.integrable_mul m2
    have i3 : Integrable (fun x => q x i * (φ x * u x)) (volume.restrict U) :=
      (memLp_apply hv.gradMemLp i).integrable_mul hφu.memLp
    have e1 : ∫ x in U, v x * (φ x • p x + u x • ∇ φ x) i =
        (∫ x in U, v x * (φ x * p x i)) +
          ∫ x in U, v x * (fderiv ℝ φ x (EuclideanSpace.single i 1) * u x) := by
      rw [← integral_add i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_apply]
      ring
    have e2 : ∫ x in U, (u x * q x i + v x * p x i) * φ x =
        (∫ x in U, q x i * (φ x * u x)) + ∫ x in U, v x * (φ x * p x i) := by
      rw [← integral_add i3 i1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    have e3 : ∫ x in U, u x * v x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        ∫ x in U, v x * (fderiv ℝ φ x (EuclideanSpace.single i 1) * u x) :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e1] at e
    rw [e2, e3]
    linarith
  exact ⟨key, fun h1 h2 => ⟨h1, h2, key⟩⟩

end PlanarDrift
