-- Port: EllipticRegularityLean, PDEFoundation/{Ambient/Basic, Geometry/AxisBox,
-- Measure/AxisBoxVolume}.lean (the declarations used by the Whitney selection), Apache-2.0.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Axis cubes in the native vector space

Support for the port of the Whitney selection, towards `Bg.Whitney.Stmt` (§8.2).
-/

@[expose] public section

namespace PlanarDrift.Whitney

open MeasureTheory

/-- The native `d`-dimensional real vector space, with the supremum norm. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- The open axis box `∏ i, (a i, b i)`. -/
def axisBox {d : ℕ} (a b : Vec d) : Set (Vec d) :=
  Set.pi Set.univ fun i => Set.Ioo (a i) (b i)

/-- The open axis cube with coordinate center `x₀` and half-side `R`. -/
def centeredAxisCube {d : ℕ}
    (x₀ : Vec d) (R : ℝ) : Set (Vec d) :=
  axisBox (fun i => x₀ i - R) (fun i => x₀ i + R)

/-- The closed axis cube with coordinate center `x₀` and half-side `R`. -/
def closedCenteredAxisCube {d : ℕ}
    (x₀ : Vec d) (R : ℝ) : Set (Vec d) :=
  Set.pi Set.univ fun i => Set.Icc (x₀ i - R) (x₀ i + R)

theorem isOpen_axisBox {d : ℕ} (a b : Vec d) :
    IsOpen (axisBox a b) := by
  dsimp [axisBox]
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

theorem isOpen_centeredAxisCube {d : ℕ}
    (x₀ : Vec d) (R : ℝ) :
    IsOpen (centeredAxisCube x₀ R) :=
  isOpen_axisBox _ _

/-- Open and closed centered axis cubes agree up to a volume-null boundary. -/
theorem centeredAxisCube_ae_eq_closedCenteredAxisCube {d : ℕ}
    (x₀ : Vec d) (R : ℝ) :
    centeredAxisCube x₀ R =ᵐ[volume]
      closedCenteredAxisCube x₀ R := by
  exact Measure.pi_Ioo_ae_eq_pi_Icc

end PlanarDrift.Whitney
