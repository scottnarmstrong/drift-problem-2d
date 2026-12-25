module

public import PlanarDrift.Proofs.Density.Neighbors.Averages
public import PlanarDrift.Proofs.Density.Neighbors.Chains

/-! Target `Density.RingShift.Stmt`, the addition to Lemma 9.4 for two centres (§9.2,
§9.3): one chain with 128 steps of length at most `s/16`, averaged with the weight `ψ`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift

namespace NeighborChain

/-- The disks of the chains lie in a convex set with the disks around both centres. -/
lemma ball_chain_subset {s : ℝ} (hs : 0 < s) {y y' x u : Plane} (hx : ‖x‖ < 1)
    (hu : (128 * (s / 16)) • u = y' - y) {V : Set Plane} (hV : Convex ℝ V)
    (h : ball y (2 * s) ⊆ V) (h' : ball y' (2 * s) ⊆ V) {i : ℕ} (hi : i < 128) :
    ball (y + s • x + ((i : ℝ) * (s / 16)) • u) (5 * (s / 16)) ⊆ V := by
  intro z hz
  have hi' : (i : ℝ) ≤ 128 := by exact_mod_cast hi.le
  obtain ⟨e, he⟩ : ∃ e, e = z - (y + ((i : ℝ) * (s / 16)) • u) := ⟨_, rfl⟩
  have hn : ‖e‖ < 2 * s := by
    have h1 : e = (z - (y + s • x + ((i : ℝ) * (s / 16)) • u)) + s • x := by rw [he]; abel
    rw [mem_ball, dist_eq_norm] at hz
    rw [h1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    nlinarith
  have a := h (show y + e ∈ ball y (2 * s) by simpa [dist_eq_norm] using hn)
  have a' := h' (show y' + e ∈ ball y' (2 * s) by simpa [dist_eq_norm] using hn)
  have hc := hV a a' (a := 1 - (i : ℝ) / 128) (b := (i : ℝ) / 128)
    (by linarith) (by positivity) (by ring)
  have e2 : ((i : ℝ) * (s / 16)) • u = ((i : ℝ) / 128) • (y' - y) := by
    rw [← hu, smul_smul]; congr 1; ring
  convert hc using 1
  rw [he, e2]
  module

end NeighborChain

open NeighborChain

/-- Lemma 9.4, addition: two centres, §9.2, §9.3. -/
theorem Density.RingShift.proof_of (hG : Density.Ring.Stmt) (hS : Density.NeighborSup.Stmt)
    (hR : Density.SolutionRules.Stmt) : Density.RingShift.Stmt := by
  intro C₀
  refine ⟨C₀ * 128, 1 / 128, by norm_num, ?_⟩
  intro μ _ η α s hη hα hs hN y y' hy
  have := isProbabilityMeasure_ring hG
  obtain ⟨u, hu⟩ : ∃ u : Plane, u = (8 * s)⁻¹ • (y' - y) := ⟨_, rfl⟩
  have hu1 : ∀ i, |u i| ≤ 1 := fun i => by
    have h1 : |(y' - y) i| ≤ 8 * s := by
      refine (PiLp.norm_apply_le (y' - y) i).trans ?_
      rwa [← dist_eq_norm, dist_comm]
    rw [hu, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos (by linarith : 0 < 8 * s),
      inv_mul_le_iff₀ (by linarith)]
    linarith
  have hu2 : (128 * (s / 16)) • u = y' - y := by
    rw [hu, smul_smul, show 128 * (s / 16) * (8 * s)⁻¹ = 1 by field_simp; norm_num, one_smul]
  have hr : 0 < s / 16 := by linarith
  have hP : ∀ c : Plane, Measurable fun x : Plane => c + s • x := fun c =>
    (measurable_const_smul s).const_add c
  refine ⟨fun b => chainAvg η b (s / 16) 128 ringMeasure (fun x => y + s • x) fun _ => u,
    measurable_chainAvg hS hη hr (hP y) measurable_const fun _ => hu1, ?_, ?_⟩
  · intro b V hV hVc h h' w hw
    obtain ⟨p, hp⟩ := hw.1
    have hsub : ∀ c, ball c (2 * s) ⊆ V → closedBall c (17 / 16 * s) ⊆ V := fun c hc =>
      (closedBall_subset_ball (by linarith)).trans hc
    obtain ⟨f, B, hf, hB, hfw⟩ := exists_log hp.continuousOn hw.2
      ((isCompact_closedBall y (17 / 16 * s)).union (isCompact_closedBall y' (17 / 16 * s)))
      (union_subset (hsub y h) (hsub y' h'))
    rw [ringLogMean_eq hG hs y hfw fun z _ hz => Or.inl hz,
      ringLogMean_eq hG hs y' hfw fun z _ hz => Or.inr hz]
    refine abs_integral_sub_le hS hR hη hr (hP y) measurable_const (fun _ => hu1) b hV hw ?_
      (integrable_average _ hf hB hr (hP y)) (integrable_average _ hf hB hr (hP y')) ?_ ?_
    · filter_upwards [ae_ringMeasure hG] with x hx i hi
      exact ball_chain_subset hs hx.2 hu2 hVc h h' hi
    · filter_upwards [ae_ringMeasure hG] with x hx
      exact (hfw _ _ fun z hz => Or.inl (dist_mem_of_square hs hx hz).2).symm
    · filter_upwards [ae_ringMeasure hG] with x hx
      have e : y + s • x + (((128 : ℕ) : ℝ) * (s / 16)) • u = y' + s • x := by
        rw [Nat.cast_ofNat, hu2]; abel
      rw [e]
      exact (hfw _ _ fun z hz => Or.inr (dist_mem_of_square hs hx hz).2).symm
  · intro β hβ hβα
    refine (lintegral_exp_chainAvg_le hS hη hr (by linarith) (hP y) measurable_const
      (fun _ => hu1) (by norm_num) (by linarith) ?_ hN).trans (le_of_eq ?_)
    · push_cast; linarith
    · push_cast; congr 2; ring

end PlanarDrift
