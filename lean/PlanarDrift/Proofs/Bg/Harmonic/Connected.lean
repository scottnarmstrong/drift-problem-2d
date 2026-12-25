module

public import PlanarDrift.Defs.Positive
public import PlanarDrift.Proofs.Bg.Harmonic.Polar

/-! An annulus around the origin is connected. Used for Harnack's inequality in rings (Section 8). -/

public section

open MeasureTheory Set Metric

namespace PlanarDrift

/-- An annulus around the origin is connected: the image of a rectangle under polar coordinates. -/
theorem isPreconnected_annulus {c d : ℝ} (hc : 0 ≤ c) :
    IsPreconnected (annulus (0 : Plane) c d) := by
  have e : annulus (0 : Plane) c d =
      (fun p : ℝ × ℝ => p.1 • Harmonic.ang p.2) '' (Ioo c d ×ˢ univ) := by
    ext y
    constructor
    · intro hy
      obtain ⟨θ, -, h⟩ := Harmonic.exists_angle y
      rw [annulus, mem_ofPred_eq, dist_zero_right] at hy
      exact ⟨(‖y‖, θ), ⟨hy, mem_univ _⟩, h.symm⟩
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      rw [annulus, mem_ofPred_eq, dist_zero_right, norm_smul, Harmonic.norm_ang, mul_one,
        Real.norm_of_nonneg (hc.trans ht.1.le)]
      exact ht
  rw [e]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  exact continuous_fst.smul (Harmonic.continuous_ang.comp continuous_snd)

end PlanarDrift
