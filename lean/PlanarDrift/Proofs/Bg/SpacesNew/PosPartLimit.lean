-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Proofs.Bg.Spaces.PositivePart
public import PlanarDrift.Proofs.Bg.SpacesNew.Dominated

/-! For the targets `Bg.H10OfContinuous` and `Bg.H10Sandwich`, node `b.h1` (§8.3, §8.4): the
positive part is continuous in `H¹(U)`, along a subsequence. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

open Spaces

/-- If `w n → u` in `H¹(U)`, then the positive parts converge in `H¹(U)` along a subsequence. -/
theorem IsH1.exists_tendsto_posPart {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    {p : Plane → Plane} (h : IsH1 U u p) {w : ℕ → Plane → ℝ} {q : ℕ → Plane → Plane}
    (hw : ∀ n, IsH1 U (w n) (q n))
    (h1 : Tendsto (fun n => eLpNorm (fun x => w n x - u x) 2 (volume.restrict U)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => q n x - p x) 2 (volume.restrict U)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun n => eLpNorm (fun x => max (w (ns n) x) 0 - max (u x) 0) 2
        (volume.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => {x | 0 < w (ns n) x}.indicator (q (ns n)) x -
        {x | 0 < u x}.indicator p x) 2 (volume.restrict U)) atTop (𝓝 0) := by
  have hlim := h.posPart hU
  have hz := h.grad_eq_zero_of_eq_zero hU
  have hmeas : TendstoInMeasure (volume.restrict U) w atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h1
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h1.comp hns.tendsto_atTop) (fun _ => zero_le) fun n => ?_
    refine eLpNorm_mono (((hw (ns n)).posPart hU).memLp.sub hlim.memLp).aestronglyMeasurable
      fun x => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_max_sub_max_le_abs _ _ _
  · set a : ℕ → Plane → Plane := fun n =>
      {x | 0 < w (ns n) x}.indicator fun x => q (ns n) x - p x with ha
    set b : ℕ → Plane → Plane := fun n x =>
      {x | 0 < w (ns n) x}.indicator p x - {x | 0 < u x}.indicator p x with hb
    have hmw : ∀ n, NullMeasurableSet {x | 0 < w (ns n) x} (volume.restrict U) := fun n =>
      nullMeasurableSet_lt aemeasurable_const (hw (ns n)).memLp.aemeasurable
    have ham : ∀ n, AEStronglyMeasurable (a n) (volume.restrict U) := fun n =>
      ((hw (ns n)).gradMemLp.aestronglyMeasurable.sub
        h.gradMemLp.aestronglyMeasurable).indicator₀ (hmw n)
    have hbm : ∀ n, AEStronglyMeasurable (b n) (volume.restrict U) := fun n =>
      (h.gradMemLp.aestronglyMeasurable.indicator₀ (hmw n)).sub hlim.gradMemLp.aestronglyMeasurable
    have ta : Tendsto (fun n => eLpNorm (a n) 2 (volume.restrict U)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2.comp hns.tendsto_atTop)
        (fun _ => zero_le) fun n => eLpNorm_mono (ham n) fun x =>
          norm_indicator_le_norm_self (fun x => q (ns n) x - p x) x
    have tb : Tendsto (fun n => eLpNorm (b n) 2 (volume.restrict U)) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_ae_tendsto_of_norm_le hbm h.gradMemLp (fun n x => ?_) ?_
      · simp only [hb, indicator_apply]
        split_ifs <;> simp
      · filter_upwards [hae, hz] with x hx hx0
        rcases lt_trichotomy (u x) 0 with hu | hu | hu
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hx.eventually_lt_const hu] with n hn
          simp [hb, not_lt.2 hn.le, not_lt.2 hu.le]
        · refine tendsto_const_nhds.congr fun n => ?_
          simp [hb, indicator_apply, hx0 hu]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hx.eventually_const_lt hu] with n hn
          simp [hb, hn, hu]
    refine (tendsto_eLpNorm_add one_le_two ta tb).congr fun n => ?_
    congr 1
    funext x
    simp only [ha, hb, Pi.add_apply, indicator_apply]
    split_ifs <;> abel

end PlanarDrift
