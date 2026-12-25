-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Proofs.Bg.Spaces.Basic

/-! Dominated convergence in `L²`, for the chain rule and the positive part in `H¹` (node `b.h1`,
§8.3). -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PlanarDrift.Spaces

/-- Dominated convergence to zero in `L²`. -/
theorem tendsto_eLpNorm_of_ae_tendsto_of_norm_le {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure α} {b : ℕ → α → E} {p : α → F}
    (hb : ∀ n, AEStronglyMeasurable (b n) μ) (hp : MemLp p 2 μ) (hle : ∀ n x, ‖b n x‖ ≤ ‖p x‖)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => b n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (b n) 2 μ) atTop (𝓝 0) := by
  have t : Tendsto (fun n => ∫⁻ x, ‖b n x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖p x‖ₑ ^ (2 : ℝ))
      (fun n => (hb n).enorm.pow_const _) (fun n => Eventually.of_forall fun x => ?_) ?_ ?_
    · exact ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.2 (hle n x)) (by norm_num)
    · have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero
        ENNReal.ofNat_ne_top hp.eLpNorm_lt_top
      simpa using this.ne
    · filter_upwards [hae] with x hx
      have := (ENNReal.continuous_rpow_const (y := 2)).tendsto _ |>.comp hx.enorm
      simpa [Function.comp_def] using this
  rw [lintegral_zero] at t
  have t' := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _ |>.comp t
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at t'
  refine t'.congr fun n => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hb n)]
  simp

end PlanarDrift.Spaces
