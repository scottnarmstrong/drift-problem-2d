module

public import PlanarDrift.Proofs.Bg.LogMgf.LogMgf
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Proof of `Bg.TiltedTails`, §13.2, from `Bg.LogMgf`. The upper bound is Markov's inequality.
For the lower bound the change of measure is written as one pointwise inequality for `e^{lY}`, so no
tilted law occurs. -/

public section

open MeasureTheory ProbabilityTheory

namespace PlanarDrift

namespace TiltedTails

/-- Markov's inequality for `e^{lY}` and `e^{-lY}`. -/
private theorem upper {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hE : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * Y ω)) P) {l : ℝ} (hl : 0 ≤ l)
    (h1 : ∫ ω, Real.exp (l * Y ω) ∂P ≤ 3 * Real.exp (l ^ 2 / 2))
    (h2 : ∫ ω, Real.exp (-l * Y ω) ∂P ≤ 3 * Real.exp (l ^ 2 / 2)) :
    P.real {ω | l ≤ |Y ω|} ≤ 6 * Real.exp (-(l ^ 2 / 2)) := by
  have ha : P.real {ω | l ≤ Y ω} ≤ Real.exp (-l * l) * mgf Y P l :=
    measure_ge_le_exp_mul_mgf l hl (hE l)
  have hb : P.real {ω | Y ω ≤ -l} ≤ Real.exp (- -l * -l) * mgf Y P (-l) :=
    measure_le_le_exp_mul_mgf (-l) (by linarith) (hE (-l))
  have hsub : {ω | l ≤ |Y ω|} ⊆ {ω | l ≤ Y ω} ∪ {ω | Y ω ≤ -l} := by
    intro ω h
    rcases le_abs.1 (show l ≤ |Y ω| from h) with h | h
    · exact Or.inl h
    · exact Or.inr (show Y ω ≤ -l by linarith)
  have hc := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  have he : Real.exp (-(l ^ 2 / 2)) = Real.exp (-l * l) * Real.exp (l ^ 2 / 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [show - -l * -l = -l * l by ring] at hb
  have h3 : Real.exp (-l * l) * mgf Y P l ≤ Real.exp (-l * l) * (3 * Real.exp (l ^ 2 / 2)) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have h4 : Real.exp (-l * l) * mgf Y P (-l) ≤ Real.exp (-l * l) * (3 * Real.exp (l ^ 2 / 2)) :=
    mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  rw [he]
  linarith

private theorem pointwise (l y : ℝ) (hl : 0 ≤ l) :
    Real.exp (l * y) ≤ Real.exp (-2 * (l + 2)) * Real.exp ((l + 2) * y) +
      Real.exp (2 * (l - 2)) * Real.exp ((l - 2) * y) +
      Set.indicator {z : ℝ | l - 2 ≤ z} (fun _ => Real.exp (l * (l + 2))) y := by
  rw [← Real.exp_add, ← Real.exp_add]
  have p1 := Real.exp_pos (-2 * (l + 2) + (l + 2) * y)
  have p2 := Real.exp_pos (2 * (l - 2) + (l - 2) * y)
  have p3 : 0 ≤ Set.indicator {z : ℝ | l - 2 ≤ z} (fun _ => Real.exp (l * (l + 2))) y :=
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) y
  rcases le_total (l + 2) y with h | h
  · have := Real.exp_le_exp.2 (show l * y ≤ -2 * (l + 2) + (l + 2) * y by linarith)
    linarith
  rcases lt_or_ge y (l - 2) with h' | h'
  · have := Real.exp_le_exp.2 (show l * y ≤ 2 * (l - 2) + (l - 2) * y by linarith)
    linarith
  · rw [Set.indicator_of_mem (show y ∈ {z : ℝ | l - 2 ≤ z} from h')]
    have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hl)
    linarith

private theorem numbers : 1 / 6 ≤ Real.exp (-(1 / 10)) - 2 * Real.exp (-(19 / 10)) := by
  have h1 := Real.add_one_le_exp (-(1 / 10) : ℝ)
  have h2 : Real.exp (-(19 / 10)) ≤ 10 / 29 := by
    rw [Real.exp_neg, inv_eq_one_div, show (10 / 29 : ℝ) = 1 / (29 / 10) by norm_num]
    have := Real.add_one_le_exp (19 / 10 : ℝ)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- The lower bound by the change of measure with the density `e^{lY}`. -/
private theorem lower {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (hE : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * Y ω)) P)
    {l : ℝ} (hl : 0 ≤ l)
    (h0 : Real.exp (l ^ 2 / 2 - 1 / 10) ≤ ∫ ω, Real.exp (l * Y ω) ∂P)
    (h1 : ∫ ω, Real.exp ((l + 2) * Y ω) ∂P ≤ Real.exp ((l + 2) ^ 2 / 2 + 1 / 10))
    (h2 : ∫ ω, Real.exp ((l - 2) * Y ω) ∂P ≤ Real.exp ((l - 2) ^ 2 / 2 + 1 / 10)) :
    Real.exp (-(l ^ 2 / 2 + 2 * l)) / 6 ≤ P.real {ω | l - 2 ≤ Y ω} := by
  have hS : MeasurableSet {ω | l - 2 ≤ Y ω} := measurableSet_le measurable_const hY
  have hi : Integrable ({ω | l - 2 ≤ Y ω}.indicator fun _ => Real.exp (l * (l + 2))) P :=
    (integrable_const _).indicator hS
  have hA := (hE (l + 2)).const_mul (Real.exp (-2 * (l + 2)))
  have hB := (hE (l - 2)).const_mul (Real.exp (2 * (l - 2)))
  have hAB : Integrable (fun ω => Real.exp (-2 * (l + 2)) * Real.exp ((l + 2) * Y ω) +
      Real.exp (2 * (l - 2)) * Real.exp ((l - 2) * Y ω)) P := hA.add hB
  have hint : ∫ ω, Real.exp (l * Y ω) ∂P ≤
      ∫ ω, (Real.exp (-2 * (l + 2)) * Real.exp ((l + 2) * Y ω) +
        Real.exp (2 * (l - 2)) * Real.exp ((l - 2) * Y ω) +
        {ω | l - 2 ≤ Y ω}.indicator (fun _ => Real.exp (l * (l + 2))) ω) ∂P :=
    integral_mono (hE l) (hAB.add hi) fun ω => pointwise l (Y ω) hl
  rw [integral_add hAB hi, integral_add hA hB, integral_const_mul, integral_const_mul,
    integral_indicator_const _ hS, smul_eq_mul] at hint
  have e1 : Real.exp (-2 * (l + 2)) * Real.exp ((l + 2) ^ 2 / 2 + 1 / 10) =
      Real.exp (l ^ 2 / 2) * Real.exp (-(19 / 10)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have e2 : Real.exp (2 * (l - 2)) * Real.exp ((l - 2) ^ 2 / 2 + 1 / 10) =
      Real.exp (l ^ 2 / 2) * Real.exp (-(19 / 10)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have e0 : Real.exp (l ^ 2 / 2 - 1 / 10) = Real.exp (l ^ 2 / 2) * Real.exp (-(1 / 10)) := by
    rw [← Real.exp_add]
    ring_nf
  have h1' := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-2 * (l + 2))).le
  have h2' := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (2 * (l - 2))).le
  rw [e1] at h1'
  rw [e2] at h2'
  rw [e0] at h0
  have hn := mul_le_mul_of_nonneg_left numbers (Real.exp_pos (l ^ 2 / 2)).le
  have hmain : Real.exp (l ^ 2 / 2) / 6 ≤
      P.real {ω | l - 2 ≤ Y ω} * Real.exp (l * (l + 2)) := by linarith
  have e3 : Real.exp (-(l ^ 2 / 2 + 2 * l)) * Real.exp (l * (l + 2)) = Real.exp (l ^ 2 / 2) := by
    rw [← Real.exp_add]
    ring_nf
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (l * (l + 2)))
  linarith

end TiltedTails

/-- The bounds (13.6) and (13.7), §13.2. -/
theorem Bg.TiltedTails.proof : Bg.TiltedTails.Stmt := by
  obtain ⟨C, hC, H⟩ := Bg.LogMgf.proof
  refine ⟨80 * C, by linarith, ?_⟩
  intro Ω ι _ P _ s Z β hm hind hb h0 hvar l hl hsmall
  have hβ : 0 ≤ β := by
    have hs : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hvar
    obtain ⟨i, hi⟩ := hs
    obtain ⟨ω, h⟩ := (hb i hi).exists
    exact (abs_nonneg _).trans h
  have hE : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * ∑ i ∈ s, Z i ω)) P := by
    intro t
    have := hind.integrable_exp_mul_sum hm (s := s) (t := t)
      fun i hi => LogMgf.integrable_exp (hm i) (hb i hi) t
    simpa using this
  have key : ∀ t : ℝ, |t| ≤ l + 2 →
      Real.exp (t ^ 2 / 2 - 1 / 10) ≤ ∫ ω, Real.exp (t * ∑ i ∈ s, Z i ω) ∂P ∧
      ∫ ω, Real.exp (t * ∑ i ∈ s, Z i ω) ∂P ≤ Real.exp (t ^ 2 / 2 + 1 / 10) := by
    intro t ht
    have ht' : |t| ≤ 2 * (1 + l) := by linarith
    have hCβ : β ≤ C * β := le_mul_of_one_le_left hβ hC
    have hcube : (1 + l) ≤ (1 + l) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h1 : |t| * β ≤ 1 := by
      calc |t| * β ≤ 2 * (1 + l) ^ 3 * (C * β) := by gcongr; linarith
        _ ≤ 80 * C * β * (1 + l) ^ 3 := by
          have : 0 ≤ C * β * (1 + l) ^ 3 := by positivity
          linarith
        _ ≤ 1 := hsmall
    have h2 : C * β * |t| ^ 3 ≤ 1 / 10 := by
      calc C * β * |t| ^ 3 ≤ C * β * (2 * (1 + l)) ^ 3 := by gcongr
        _ = 80 * C * β * (1 + l) ^ 3 / 10 := by ring
        _ ≤ 1 / 10 := by linarith
    have h3 := abs_le.1 ((H Ω ι P s Z β hm hind hb h0 hvar t h1).trans h2)
    have hpos : 0 < ∫ ω, Real.exp (t * ∑ i ∈ s, Z i ω) ∂P := integral_exp_pos (hE t)
    exact ⟨(Real.le_log_iff_exp_le hpos).1 (by linarith [h3.1]),
      (Real.log_le_iff_le_exp hpos).1 (by linarith [h3.2])⟩
  have hthree : ∀ t : ℝ, t ^ 2 = l ^ 2 → |t| ≤ l + 2 →
      ∫ ω, Real.exp (t * ∑ i ∈ s, Z i ω) ∂P ≤ 3 * Real.exp (l ^ 2 / 2) := by
    intro t h1 h2
    refine (key t h2).2.trans ?_
    rw [h1, Real.exp_add, mul_comm]
    gcongr
    exact (Real.exp_le_exp.2 (by norm_num)).trans Real.exp_one_lt_three.le
  have hY : Measurable fun ω => ∑ i ∈ s, Z i ω := Finset.measurable_sum s fun i _ => hm i
  constructor
  · rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (TiltedTails.upper hE hl (hthree l rfl ?_)
      (hthree (-l) (by ring) ?_))
    · rw [abs_of_nonneg hl]; linarith
    · rw [abs_neg, abs_of_nonneg hl]; linarith
  · rw [← ofReal_measureReal (s := {ω | l - 2 ≤ ∑ i ∈ s, Z i ω})]
    refine ENNReal.ofReal_le_ofReal (TiltedTails.lower hY hE hl (key l ?_).1 (key (l + 2) ?_).2
      (key (l - 2) ?_).2)
    · rw [abs_of_nonneg hl]; linarith
    · rw [abs_of_nonneg (by linarith)]
    · rw [abs_le]; constructor <;> linarith

end PlanarDrift
