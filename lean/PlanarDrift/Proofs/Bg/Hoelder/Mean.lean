module

public import PlanarDrift.Defs.Sobolev
public import Mathlib.MeasureTheory.Integral.Average
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Spaces.Facts

/-! The averages of a function of `H¹` over two squares, one in the other, by Poincaré's inequality.
Tool for `Bg.H1Lp` and `Bg.InteriorHolder` (§10.1, §6.4). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.Hoelder

/-- The averages over a square and over a smaller one. -/
theorem exists_mean_bound : ∃ C : ℝ, 0 < C ∧ ∀ (z w : Plane) (l s : ℝ) (u : Plane → ℝ)
    (p : Plane → Plane), 0 < s → 0 < l → openSquare w s ⊆ openSquare z l →
    IsH1 (openSquare z l) u p →
    |(⨍ y in openSquare w s, u y) - ⨍ y in openSquare z l, u y| ≤
      C * (l / s) * √(∫ x in openSquare z l, ‖p x‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := Bg.Poincare.proof
  refine ⟨√C, by positivity, fun z w l s u p hs hl hsub hu => ?_⟩
  have h1 := (h z l hl u p).2 hu
  have h2 := sq_setAverage_sub_le (c := ⨍ y in openSquare z l, u y) hsub
    (Spaces.volume_openSquare_ne_top z l)
    (by rw [volume_real_openSquare w hs.le]; positivity) hu.memLp
  rw [volume_real_openSquare w hs.le] at h2
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have hI : 0 ≤ ∫ x in openSquare z l, ‖p x‖ ^ 2 := integral_nonneg fun x => by positivity
  rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hI]
  calc _ ≤ _ := h2
    _ ≤ (s ^ 2)⁻¹ * (C * l ^ 2 * ∫ x in openSquare z l, ‖p x‖ ^ 2) := by gcongr
    _ = _ := by field_simp

end PlanarDrift.Hoelder
