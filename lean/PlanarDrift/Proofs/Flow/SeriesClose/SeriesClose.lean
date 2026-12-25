module

public import PlanarDrift.Proofs.Flow.ComparisonB.SeriesClose
public import PlanarDrift.Proofs.Flow.Series.Fields

/-! Proof of `FlowClose.SeriesClose`, the summation in the proof of `Flow.Close.Stmt`, §7.7:
the difference of the solution and the series is the series with the sources `f z`, by uniqueness,
and the weighted sum of `‖f z‖` is split at the distance `r`. -/

public section

namespace PlanarDrift.FlowClose

open FlowSeries

/-- The weight times a source which is small up to the distance `r` and grows linearly. -/
private theorem weight_mul_le {M P e r a : ℝ} (hM : 1 ≤ M) (hP : 0 ≤ P) (he : 0 ≤ e)
    (z : Fin 2 → ℤ) (h1 : a ≤ P * (1 + ‖latticePoint z‖)) (h2 : ‖latticePoint z‖ ≤ r → a ≤ e) :
    Bg.weight 0 (1 / 20) M z * a ≤ Bg.weight 0 (1 / 20) M z * e +
      40 * M * P * Real.exp (-(r / (80 * M))) * Bg.weight 0 (1 / 40) (2 * M) z := by
  have hM0 : 0 < M := by linarith
  have w1 := weight_nonneg 0 (1 / 20) M z
  have w2 := weight_nonneg 0 (1 / 40) (2 * M) z
  rcases le_or_gt ‖latticePoint z‖ r with h | h
  · exact (mul_le_mul_of_nonneg_left (h2 h) w1).trans (le_add_of_nonneg_right (by positivity))
  · have h3 : Bg.weight 0 (1 / 40) M z ≤
        Real.exp (-(r / (80 * M))) * Bg.weight 0 (1 / 40) (2 * M) z := by
      simp only [Bg.weight, pow_zero, div_one]
      rw [← Real.exp_add, Real.exp_le_exp]
      have h4 : r / (80 * M) ≤ ‖latticePoint z‖ / (80 * M) := by gcongr
      have h5 : 1 / 40 * ‖latticePoint z‖ / M = 2 * (‖latticePoint z‖ / (80 * M)) := by
        field_simp; ring
      have h6 : 1 / 40 * ‖latticePoint z‖ / (2 * M) = ‖latticePoint z‖ / (80 * M) := by
        field_simp; ring
      rw [h5, h6]
      linarith
    calc _ ≤ Bg.weight 0 (1 / 20) M z * (P * (1 + ‖latticePoint z‖)) := by gcongr
      _ = P * ((1 + ‖latticePoint z‖) * Bg.weight 0 (1 / 20) M z) := by ring
      _ ≤ P * (40 * M * (Real.exp (-(r / (80 * M))) * Bg.weight 0 (1 / 40) (2 * M) z)) :=
          mul_le_mul_of_nonneg_left ((moment_weight_le hM z).trans (by gcongr)) hP
      _ = 40 * M * P * Real.exp (-(r / (80 * M))) * Bg.weight 0 (1 / 40) (2 * M) z := by ring
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg w1 he)

theorem seriesClose : SeriesClose := by
  intro ℓ γ B A M C₀ c c' P e r R D q f w h hc hc' hP he hq hw hf hfr hE
  have hM := h.one_le
  have hB := h.B_nonneg
  have hC0 := h.conv.one_le
  have aq : Admissible M fun z => ‖q z‖ :=
    (admissible_growth h.conv hM hc).of_le (fun _ => norm_nonneg _) (c := 1) fun z => by
      rw [one_mul]; exact hq z
  have af : Admissible M fun z => ‖f z‖ :=
    (admissible_growth h.conv hM hP).of_le (fun _ => norm_nonneg _) (c := 1) fun z => by
      rw [one_mul]; exact hf z
  have aS : Admissible M fun z => ‖seriesSum γ R D q z‖ := by
    refine (admissible_growth h.conv hM zero_le_one).of_le (fun _ => norm_nonneg _)
      (c := 2 * B * (c * (C₀ * M ^ 2 * (40 * M)))) fun z => ?_
    have h1 := wsum_mono aq (admissible_growth h.conv hM hc) h.M_pos hq 0 z
    have h2 := h1.trans (wsum_growth_le h.conv hM hc z)
    have h3 : 40 * M + ‖latticePoint z‖ ≤ 40 * M * (1 * (1 + ‖latticePoint z‖)) := by
      nlinarith [norm_nonneg (latticePoint z)]
    calc _ ≤ 2 * B * wsum 0 M (fun z => ‖q z‖) z := (h.sum_bounds aq z).1
      _ ≤ 2 * B * (c * (C₀ * M ^ 2 * (40 * M * (1 * (1 + ‖latticePoint z‖))))) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          gcongr
      _ = _ := by ring
  have av : Admissible M fun z => ‖w z - seriesSum γ R D q z‖ :=
    ((admissible_const h.conv hM hc').add aS).of_le (fun _ => norm_nonneg _) (c := 1) fun z => by
      rw [one_mul]; exact (norm_sub_le _ _).trans (add_le_add (hw z) le_rfl)
  have hv := h.unique' af av (fun z => ((hE z).sub (h.equation aq z)).congr_fun fun z' => by
    simp only [map_add, map_smul, map_sub, smul_sub]
    abel) 0
  rw [hv]
  refine (h.sum_bounds af 0).1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  obtain ⟨s1, b1⟩ := h.conv.sum_zero M hM
  obtain ⟨s2, b2⟩ := h.conv.sum_slow (2 * M) (by linarith)
  have hs := (s1.hasSum.mul_right e).add
    (s2.hasSum.mul_left (40 * M * P * Real.exp (-(r / (80 * M)))))
  rw [wsum_def]
  simp only [weight_sub_comm 0 (1 / 20) M 0, sub_zero]
  refine (af.summable.tsum_le_tsum (fun z => weight_mul_le hM hP he z (hf z) (hfr z))
    hs.summable).trans (hs.tsum_eq.trans_le ?_)
  calc _ ≤ C₀ * M ^ 2 * e +
        40 * M * P * Real.exp (-(r / (80 * M))) * (C₀ * (2 * M) ^ 2) := by gcongr
    _ = _ := by ring

end PlanarDrift.FlowClose
