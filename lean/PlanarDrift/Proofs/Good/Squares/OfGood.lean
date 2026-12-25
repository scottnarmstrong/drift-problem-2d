module

public import PlanarDrift.Proofs.Good.Squares.Grid
public import PlanarDrift.Proofs.Elliptic.Coarse.Cover
public import PlanarDrift.Proofs.Model.SetupSpace
public import PlanarDrift.Statements.Excess.Transfer
public import PlanarDrift.Statements.Good.Squares

/-! Target `Good.OfGood`, (8.1), (8.2), §8.1: a good square is a gauged
square. The squares of Definition 3.5 cover it, and `TK.SquaresCover` gives the excess of the
subsquares. The identities of the gauge are `Excess.LocalGauge`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

open GoodSquares

/-- (8.1), (8.2), §8.1. -/
theorem Good.OfGood.proof_of (hL : Excess.LocalGauge.Stmt) : Good.OfGood.Stmt := by
  obtain ⟨C, hC, hcov⟩ := TK.SquaresCover.proof
  refine ⟨2 + C, by linarith, fun η σ r δ b x S h => ?_⟩
  have hr := h.length_pos
  have hS : 0 < S := hr.trans_le h.length_le
  have hδ := h.delta_mem.1
  have hg := hL η r b h.eta_pos hr x S hS
  refine ⟨h.eta_pos, Drift.measurable_coe b, Drift.norm_value_le b, hr, hS, h.sigma_mem,
    by positivity, hg, ?_, fun y t ht hsub => ?_⟩
  · have h1 : (r / S) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hS).2 h.length_le)
    calc _ ≤ ENNReal.ofReal (2 * S) * holderNorm (1 / 8) x S (residual η b r) := by
          gcongr
          linarith
      _ = ENNReal.ofReal 2 * (ENNReal.ofReal S * holderNorm (1 / 8) x S (residual η b r)) := by
          rw [ENNReal.ofReal_mul zero_le_two, mul_assoc]
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal δ := by gcongr; exact h.good.residual
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul zero_le_two]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · have htS := side_le_of_subset ht hS hsub
    have h1 := hcov y t r σ δ (density η b r) (stream η b r) (goodCentres x S r) ht hr
      (by linarith [h.sigma_mem.1]) (hg.isCoeff.mono hsub)
      (fun a ha a' ha' hne => by
        obtain ⟨z, rfl, -⟩ := mem_goodCentres ha
        obtain ⟨z', rfl, -⟩ := mem_goodCentres ha'
        exact gridSquare_disjoint hr fun hz => hne (by rw [hz]))
      (measure_mono_null (sdiff_subset_sdiff_left hsub) (volume_diff_goodCentres hr))
      (fun a ha => by
        obtain ⟨z, rfl, hz⟩ := mem_goodCentres ha
        exact h.good.excess z hz)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : max 1 (r / t) ≤ S / t :=
      max_le ((one_le_div ht).2 htS) (by gcongr; exact h.length_le)
    have h3 : max 1 (r / t) ^ (1 / 96 : ℝ) ≤ (S / t) ^ (1 / 96 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    rw [mul_assoc, mul_assoc]
    gcongr
    linarith

end PlanarDrift
