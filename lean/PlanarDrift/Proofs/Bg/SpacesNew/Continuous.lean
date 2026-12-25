module

public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Bg.SpacesNew.PosPartLimit

/-! Target `Bg.H10OfContinuous`, node `b.h1` (§8.3): a function in `H¹(U)` which is continuous
on the closure of a bounded open set and vanishes on the boundary is in `H¹₀(U)`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

open Spaces

/-- The positive part of a function in `H¹(U)` that vanishes at the boundary is in `H¹₀(U)`. -/
theorem IsH1.isH10_posPart_of_continuousOn {U : Set Plane} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {u : Plane → ℝ} {p : Plane → Plane} (h : IsH1 U u p)
    (hc : ContinuousOn u (closure U)) (h0 : ∀ x ∈ frontier U, u x = 0) :
    IsH10 U (fun x => max (U.indicator u x) 0) ({x | 0 < U.indicator u x}.indicator p) := by
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  have h' : IsH1 U (U.indicator u) p :=
    h.congr_ae (indicator_ae_eq_restrict hU.measurableSet).symm (EventuallyEq.refl _ _)
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hw : ∀ n : ℕ, IsH1 U (fun x => U.indicator u x - 1 / ((n : ℝ) + 1)) p := fun n => by
    have h1 := h'.sub (IsH1.const (1 / ((n : ℝ) + 1)))
    rw [sub_zero] at h1
    exact h1
  have hw0 : ∀ n : ℕ, IsH10 U (fun x => max (U.indicator u x - 1 / ((n : ℝ) + 1)) 0)
      ({x | 0 < U.indicator u x - 1 / ((n : ℝ) + 1)}.indicator p) := fun n => by
    have hK : IsCompact (closure U ∩ u ⁻¹' Ici (1 / ((n : ℝ) + 1))) :=
      hb.isCompact_closure.of_isClosed_subset
        (hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) inter_subset_left
    refine ((hw n).posPart hU).isH10_of_compact_support hU hK (fun x hx => ?_) fun x hx => ?_
    · by_contra hxU
      have h1 : u x = 0 := h0 x (by rw [hU.frontier_eq]; exact ⟨hx.1, hxU⟩)
      have h2 : 1 / ((n : ℝ) + 1) ≤ u x := hx.2
      linarith [hpos n]
    · refine max_eq_right ?_
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU]
        have h1 : ¬ 1 / ((n : ℝ) + 1) ≤ u x := fun h2 => hx ⟨subset_closure hxU, h2⟩
        linarith
      · rw [indicator_of_notMem hxU]
        linarith [hpos n]
  have c1 : Tendsto (fun n : ℕ => eLpNorm (fun x => (U.indicator u x - 1 / ((n : ℝ) + 1)) -
      U.indicator u x) 2 (volume.restrict U)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_ae_tendsto_of_norm_le (p := fun _ => (1 : ℝ))
      (fun n => ((hw n).memLp.sub h'.memLp).aestronglyMeasurable) (memLp_const 1) (fun n x => ?_)
      (Eventually.of_forall fun x => ?_)
    · have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [n.cast_nonneg (α := ℝ)]
      rw [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg (hpos n).le, norm_one]
      exact h1
    · simp only [sub_sub_cancel_left]
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  obtain ⟨ns, -, k1, k2⟩ := h'.exists_tendsto_posPart hU hw c1 (by simp)
  exact IsH10.of_tendsto (fun n => hw0 (ns n)) (h'.posPart hU).memLp (h'.posPart hU).gradMemLp k1 k2

theorem Bg.H10OfContinuous.proof : Bg.H10OfContinuous.Stmt := by
  intro U hU hb u p h hc h0
  have h1 := h.isH10_posPart_of_continuousOn hU hb hc h0
  have h2 := h.neg.isH10_posPart_of_continuousOn hU hb hc.neg fun x hx => by
    rw [Pi.neg_apply, h0 x hx, neg_zero]
  have h3 := h1.sub h2
  have e : ((fun x => max (U.indicator u x) 0) - fun x => max (U.indicator (-u) x) 0)
      =ᵐ[volume.restrict U] u := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    simp only [Pi.sub_apply, indicator_of_mem hx, Pi.neg_apply]
    rcases le_total (u x) 0 with h | h <;> simp [h]
  have h4 := h3.congr_ae e (EventuallyEq.refl _ _)
  exact h4.congr_ae (EventuallyEq.refl _ _) (h4.toIsH1.grad_unique hU h)

end PlanarDrift
