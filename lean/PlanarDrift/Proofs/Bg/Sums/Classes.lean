-- Port of drift-lean, IsotropicDrift/Proofs/UpdateConcentration/ColoredHoeffding.lean, Apache 2.0.
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Measure.Real

/-! The steps shared by `Bg.ColoredHoeffding.Stmt` (§5.1, §12.6) and `Bg.ColoredBernstein.Stmt`
(§11.4): the split of a finite sum into its classes, as in `finite_color_hoeffding` of the ported
file, and Fatou's lemma for the events, which gives the infinite sum. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PlanarDrift.BgSums

variable {Ω ι κ : Type*}

/-- A finite sum is the sum over the classes of the sums over the members of each class. -/
theorem sum_eq_sum_classes [Fintype κ] (color : ι → κ) [∀ c, DecidablePred fun i => color i = c]
    (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, f i = ∑ c, ∑ i ∈ s.subtype (fun i => color i = c), f i := by
  classical
  rw [← Finset.sum_fiberwise s color f]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_subtype_eq_sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- A tail bound for every class at the level `u / card κ` gives a tail bound for the whole finite
sum at the level `u`. -/
theorem measure_abs_sum_le_of_classes [Fintype κ] [Nonempty κ] (color : ι → κ)
    [∀ c, DecidablePred fun i => color i = c] (s : Finset ι) (Y : ι → Ω → ℝ) {u R : ℝ}
    (h : ∀ c, P {ω | u / Fintype.card κ < |∑ i ∈ s.subtype (fun i => color i = c), Y i ω|} ≤
      ENNReal.ofReal R) :
    P {ω | u < |∑ i ∈ s, Y i ω|} ≤ ENNReal.ofReal (Fintype.card κ * R) := by
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : {ω | u < |∑ i ∈ s, Y i ω|} ⊆
      ⋃ c, {ω | u / Fintype.card κ < |∑ i ∈ s.subtype (fun i => color i = c), Y i ω|} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hc
    refine not_lt_of_ge ?_ (show u < |∑ i ∈ s, Y i ω| from hω)
    rw [sum_eq_sum_classes color s fun i => Y i ω]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun c _ => hc c).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le P _).trans ?_)
  refine (Finset.sum_le_sum fun c _ => h c).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- The two one-sided tail bounds give the bound of the absolute value. -/
theorem measure_abs_gt_le_two [IsFiniteMeasure P] (Z : Ω → ℝ) {t b : ℝ}
    (h₁ : P.real {ω | t ≤ Z ω} ≤ b) (h₂ : P.real {ω | t ≤ -Z ω} ≤ b) :
    P {ω | t < |Z ω|} ≤ ENNReal.ofReal (2 * b) := by
  have hsub : {ω | t < |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ -Z ω} := by
    intro ω hω
    rcases lt_abs.1 (show t < |Z ω| from hω) with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have hb : 0 ≤ b := measureReal_nonneg.trans h₁
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add hb hb]
  refine add_le_add ?_ ?_
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h₁
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h₂

/-- Fatou's lemma for the events: a tail bound for all finite partial sums holds for the sum. -/
theorem measure_abs_gt_le_of_hasSum [Countable ι] {Y : ι → Ω → ℝ} {S : Ω → ℝ}
    (hS : ∀ᵐ ω ∂P, HasSum (fun i => Y i ω) (S ω)) {u : ℝ} {R : ℝ≥0∞}
    (h : ∀ s : Finset ι, P {ω | u < |∑ i ∈ s, Y i ω|} ≤ R) : P {ω | u < |S ω|} ≤ R := by
  classical
  obtain ⟨v, hv⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  set A : ℕ → Set Ω := fun N => ⋂ n, ⋂ (_ : N ≤ n), {ω | u < |∑ i ∈ v n, Y i ω|} with hA
  have hmono : Monotone A := by
    intro N M hNM ω hω
    simp only [hA, Set.mem_iInter] at hω ⊢
    exact fun n hn => hω n (hNM.trans hn)
  have hsub : {ω | u < |S ω|} ≤ᵐ[P] ⋃ N, A N := by
    filter_upwards [hS] with ω hω hu
    have ht : Tendsto (fun n => |∑ i ∈ v n, Y i ω|) atTop (𝓝 |S ω|) :=
      (Filter.Tendsto.comp hω hv).abs
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_nhds hu))
    change ω ∈ ⋃ N, A N
    exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun n hn => hN n hn⟩
  refine (measure_mono_ae hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun N => le_trans (measure_mono ?_) (h (v N))
  intro ω hω
  exact Set.mem_iInter₂.1 hω N le_rfl

end PlanarDrift.BgSums

end
