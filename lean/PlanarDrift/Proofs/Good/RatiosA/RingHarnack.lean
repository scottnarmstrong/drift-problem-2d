module

public import PlanarDrift.Proofs.Bg.Harmonic.Connected
public import PlanarDrift.Proofs.Good.RatiosA.FluxH1

/-! For the target `Good.AveragesGauged`, §8.5: Harnack's inequality for the quotient `w/ρ` in
the ring `{s/4 ≤ |y-a| ≤ 4s}`, from `Good.HarnackGauged` in the concentric square of side `2Ns`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.RatiosA

theorem annulus_subset_square (a : Plane) (c : ℝ) {d l : ℝ} (h : 2 * d ≤ l) :
    annulus a c d ⊆ openSquare a l := fun x hx i => by
  have h1 : |x i - a i| ≤ ‖x - a‖ := by simpa using PiLp.norm_apply_le (x - a) i
  have h2 := hx.2
  rw [dist_eq_norm] at h2
  linarith

theorem ring_harnack (hH : Good.HarnackGauged.Stmt) {N : ℝ} (hN : 8 ≤ N) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ)
      (e : Plane → Plane) (σ r δ : ℝ) (a : Plane) (l s : ℝ), IsGaugedSquare η b ρ k e σ r δ a l →
      δ ≤ δ₀ → 0 < s → l ∈ Icc (2 * N * s) (4 * N * s) →
      ∀ w ∈ posSols η b (annulus a (s / N) (N * s)), ∀ x y, s / 4 ≤ dist x a → dist x a ≤ 4 * s →
        s / 4 ≤ dist y a → dist y a ≤ 4 * s → w x / ρ x ≤ C * (w y / ρ y) := by
  have hN0 : 0 < N := by linarith
  obtain ⟨δ₁, C, hδ₁, hC, h⟩ := hH (annulus 0 (1 / (2 * N ^ 2)) (1 / 2))
    {y | 1 / (8 * N) ≤ dist y 0 ∧ dist y 0 ≤ 2 / N} (isOpen_annulus _ _ _)
    (isPreconnected_annulus (by positivity)) (annulus_subset_square 0 _ (by norm_num))
    (isCompact_closedAnnulus 0 _ _) fun y hy => ⟨lt_of_lt_of_le (by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith) hy.1,
      hy.2.trans_lt (by rw [div_lt_div_iff₀ hN0 (by norm_num)]; linarith)⟩
  refine ⟨δ₁ / 2, C, by positivity, hC, fun η b ρ k e σ r δ a l s hg hδ hs hl w hw x y
    hx1 hx2 hy1 hy2 => ?_⟩
  have hl0 := hg.side_pos
  have hδ0 := hg.delta_pos
  set S := 2 * N * s with hS
  have hS0 : 0 < S := by positivity
  have ht : S / l ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hl0).2 hl.1⟩
  have htl : S / l * l = S := div_mul_cancel₀ _ hl0.ne'
  have ht2 : 1 / 2 ≤ S / l := by
    rw [div_le_div_iff₀ (by norm_num) hl0]; linarith [hl.2]
  have hg' := Good.Smaller.proof η b ρ k e σ r δ a a l (S / l) hg ht
    (by rw [htl]; exact openSquare_mono a hl.1)
  rw [htl] at hg'
  have hδ' : δ / (S / l) ≤ δ₁ := by
    rw [div_le_iff₀ ht.1]; nlinarith
  have hd : ∀ u : Plane, dist (S⁻¹ • (u - a)) 0 = dist u a / S := fun u => by
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hS0.le, dist_eq_norm,
      inv_mul_eq_div]
  have hu : ∀ u : Plane, a + S • (S⁻¹ • (u - a)) = u := fun u => by
    rw [smul_inv_smul₀ hS0.ne', add_sub_cancel]
  have himg : (fun y => a + S • y) '' annulus 0 (1 / (2 * N ^ 2)) (1 / 2) ⊆
      annulus a (s / N) (N * s) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [annulus, mem_ofPred_eq, dist_zero_right] at hu
    simp only [annulus, mem_ofPred_eq, dist_self_add_left, norm_smul, Real.norm_of_nonneg hS0.le]
    constructor
    · calc s / N = S * (1 / (2 * N ^ 2)) := by rw [hS]; field_simp
        _ < _ := by gcongr; exact hu.1
    · calc S * ‖u‖ < S * (1 / 2) := by gcongr; exact hu.2
        _ = _ := by rw [hS]; ring
  have hK : ∀ u : Plane, s / 4 ≤ dist u a → dist u a ≤ 4 * s →
      S⁻¹ • (u - a) ∈ {y : Plane | 1 / (8 * N) ≤ dist y 0 ∧ dist y 0 ≤ 2 / N} := by
    intro u h1 h2
    rw [mem_ofPred_eq, hd, div_le_div_iff₀ (by positivity) hS0, div_le_div_iff₀ hS0 hN0]
    constructor
    · rw [hS]; nlinarith
    · rw [hS]; nlinarith
  have := h η b ρ k e σ r _ a S hg' hδ' w (posSols.mono (isOpen_annulus _ _ _) himg hw) _
    (hK x hx1 hx2) _ (hK y hy1 hy2)
  rwa [hu, hu] at this

end PlanarDrift.RatiosA
