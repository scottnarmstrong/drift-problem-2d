module

public import PlanarDrift.Statements.Flow.Series
public import PlanarDrift.Proofs.Flow.Series.Range

/-! `Flow.Series.Stmt` (Lemma 7.7, §7.4). -/

public section

namespace PlanarDrift

open FlowSeries in
theorem Flow.Series.proof : Flow.Series.Stmt := by
  intro L
  obtain ⟨C₀, hC₀⟩ := exists_convConst
  obtain ⟨g₀, hg₀, h⟩ := exists_small L L hC₀
  refine ⟨L + L, g₀, hg₀, fun g σ K A ℓ R D q hg hr hR hD hq => ?_⟩
  obtain ⟨hS, hs⟩ := h g σ K A ℓ R D hg hr hR hD
  have hq' : Admissible (K + ℓ) fun z => ‖q z‖ := ⟨fun z => norm_nonneg _, hq⟩
  have hB := hS.B_nonneg
  have h2 : 2 * logs L g ≤ logs (L + L) g := by
    rw [two_mul]; exact logs_add_le hr.g_mem L L
  have h1 : logs L g ≤ logs (L + L) g := by linarith
  refine ⟨fun z => ⟨(hS.source hq' (fun z => le_rfl) z).1, fun m => hS.summable_inner hq' m z,
    hS.summable_term hq' z, hS.equation hq' z, hq'.summable_sub hS.M_pos 0 z, fun m => ?_,
    ?_, ?_⟩, fun w hw he z => hS.unique' hq' ⟨fun z => norm_nonneg _, hw⟩ he z⟩
  · rw [← wsum_def]
    refine (hS.term_bounds hq' m z).1.trans ?_
    have h3 : (logs L g * A * (C₀ * (K + ℓ))) ^ m ≤ g ^ ((m : ℝ) / 8) := by
      refine (pow_le_pow_left₀ hS.q_nonneg hs m).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.g_mem.1.le]
      congr 1; ring
    have h4 := hq'.wsum_nonneg 0 z
    have h5 := pow_nonneg hS.q_nonneg m
    have h6 := hB.trans h1
    gcongr
  · rw [← wsum_def]
    exact (hS.sum_bounds hq' z).1.trans
      (mul_le_mul_of_nonneg_right h2 (hq'.wsum_nonneg 0 z))
  · rw [← wsum_def]
    exact (hS.sum_bounds hq' z).2.trans
      (mul_le_mul_of_nonneg_right h2 (hq'.wsum_nonneg 1 z))

end PlanarDrift
