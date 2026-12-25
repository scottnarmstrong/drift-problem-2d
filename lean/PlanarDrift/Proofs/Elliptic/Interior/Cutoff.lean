module

public import PlanarDrift.Proofs.Bg.Elementary.Cutoff
public import PlanarDrift.Proofs.Bg.Spaces.Cutoff
public import PlanarDrift.Proofs.Elliptic.Dual.Tools
public import PlanarDrift.Proofs.Elliptic.Interior.Tools
public import PlanarDrift.Proofs.Elliptic.Restrict

/-! The localized energy identity in Step 2 of Proposition 6.7, §6.4: the energy in a square is
bounded by the products of the norms of the solution and of the right side in a larger one. The test
function is `ζ f`; the square of `ζ` in the paper is not needed. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.InteriorAux

open Norms

variable {z : Plane} {l : ℝ} {ρ k : Plane → ℝ}

/-- The Hölder norm of a bounded Lipschitz function. -/
theorem holderNorm_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] (hl : 0 < l) {F : Plane → E}
    {M Λ : ℝ} (hΛ : 0 ≤ Λ) (h0 : ∀ x, ‖F x‖ ≤ M) (h1 : ∀ x y, ‖F x - F y‖ ≤ Λ * ‖x - y‖) :
    holderNorm (1 / 8) z l F ≤ ENNReal.ofReal (M + 2 * Λ * l) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h0 0)
  rw [ENNReal.ofReal_add hM (by positivity)]
  refine add_le_add (iSup₂_le fun x _ => ?_) ?_
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h0 x)
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hn : 0 < ‖x - y‖ := by simpa [sub_eq_zero] using hxy
  have hd := NormsGrid.norm_sub_le_of_mem_openSquare hx hy
  rw [← ofReal_norm, ← ofReal_norm (x - y), ENNReal.ofReal_rpow_of_pos hn,
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ‖x - y‖ = ‖x - y‖ ^ (7 / 8 : ℝ) * ‖x - y‖ ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hn]; norm_num
  have e2 : (2 * l) = (2 * l) ^ (7 / 8 : ℝ) * (2 * l) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have e3 : ‖F x - F y‖ / ‖x - y‖ ^ (1 / 8 : ℝ) ≤ Λ * (2 * l) ^ (7 / 8 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    refine (h1 x y).trans ?_
    calc Λ * ‖x - y‖ = Λ * ‖x - y‖ ^ (7 / 8 : ℝ) * ‖x - y‖ ^ (1 / 8 : ℝ) := by
          rw [mul_assoc, ← e1]
      _ ≤ _ := by gcongr
  calc l ^ (1 / 8 : ℝ) * (‖F x - F y‖ / ‖x - y‖ ^ (1 / 8 : ℝ))
      ≤ (2 * l) ^ (1 / 8 : ℝ) * (Λ * (2 * l) ^ (7 / 8 : ℝ)) := by gcongr; linarith
    _ = Λ * ((2 * l) ^ (7 / 8 : ℝ) * (2 * l) ^ (1 / 8 : ℝ)) := by ring
    _ = 2 * Λ * l := by rw [← e2]; ring

/-- The cutoff function of Step 2, §6.4, with its bounds in Hölder norms. -/
theorem exists_cutoff : ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Plane) (L s t : ℝ), 0 < L → 2 ≤ s → s < t → t < 3 →
    ∃ ζ : Plane → ℝ, IsTest (openSquare z (t * L)) ζ ∧ (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x ∈ openSquare z (s * L), ζ x = 1) ∧
      (∀ x, ‖∇ ζ x‖ ≤ C / ((t - s) * (t * L))) ∧
      holderNorm (1 / 8) z (t * L) ζ ≤ ENNReal.ofReal (C / (t - s)) ∧
      holderNorm (1 / 8) z (t * L) (∇ ζ) ≤ ENNReal.ofReal (C / ((t - s) ^ 2 * (t * L))) := by
  obtain ⟨C, hC⟩ := Bg.Cutoff.proof
  set a := |C 1| with ha
  set b := |C 2| with hb
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  refine ⟨1 + 6 * a + 18 * b, by linarith, fun z L s t hL hs hst ht => ?_⟩
  obtain ⟨ζ, h1, h2, h3, h4⟩ := hC z (s * L) (t * L) (by positivity) (by gcongr)
  have hτ : 0 < t - s := by linarith
  have hτ1 : t - s ≤ 1 := by linarith
  have ht0 : 0 < t := by linarith
  have e0 : t * L - s * L = (t - s) * L := by ring
  have hd : 0 < (t - s) * L := by positivity
  rw [e0] at h4
  have hdiff := h1.contDiff
  have g1 : ∀ x, ‖fderiv ℝ ζ x‖ ≤ a / ((t - s) * L) := fun x => by
    have := h4 1 x
    rw [norm_iteratedFDeriv_one, pow_one] at this
    exact this.trans (by gcongr; exact le_abs_self _)
  have g2 : ∀ x, ‖fderiv ℝ (fderiv ℝ ζ) x‖ ≤ b / ((t - s) * L) ^ 2 := fun x => by
    have := h4 2 x
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
    exact this.trans (by gcongr; exact le_abs_self _)
  have hn : ∀ x, ‖∇ ζ x‖ = ‖fderiv ℝ ζ x‖ := fun x => by simp [gradient]
  have l1 : ∀ x y, ‖ζ x - ζ y‖ ≤ a / ((t - s) * L) * ‖x - y‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => h1.differentiable x) (fun x _ => g1 x) (mem_univ y) (mem_univ x)
  have hdd : Differentiable ℝ (fderiv ℝ ζ) :=
    (hdiff.fderiv_right (m := 1) (by norm_cast)).differentiable (by norm_num)
  have l2 : ∀ x y, ‖∇ ζ x - ∇ ζ y‖ ≤ b / ((t - s) * L) ^ 2 * ‖x - y‖ := fun x y => by
    have : ‖∇ ζ x - ∇ ζ y‖ = ‖fderiv ℝ ζ x - fderiv ℝ ζ y‖ := by
      rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [this]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hdd x) (fun x _ => g2 x) (mem_univ y) (mem_univ x)
  have hl : 0 < t * L := by positivity
  have k1 : a / ((t - s) * L) ≤ 3 * a / ((t - s) * (t * L)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ a * ((t - s) * L) := by positivity
    nlinarith
  refine ⟨ζ, h1, h2, fun x hx => h3 x fun i => (hx i).le, fun x => ?_, ?_, ?_⟩
  · rw [hn]
    refine ((g1 x).trans k1).trans ?_
    gcongr
    linarith
  · refine (holderNorm_le_of_lipschitz hl (M := 1) (by positivity) (fun x => ?_) l1).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (h2 x).1]; exact (h2 x).2
    · have : 1 + 2 * (a / ((t - s) * L)) * (t * L) = 1 + 2 * a * t / (t - s) := by
        field_simp
      rw [this, le_div_iff₀ hτ, add_mul, div_mul_cancel₀ _ hτ.ne']
      nlinarith
  · refine (holderNorm_le_of_lipschitz hl (M := a / ((t - s) * L)) (by positivity)
      (fun x => (hn x).trans_le (g1 x)) l2).trans (ENNReal.ofReal_le_ofReal ?_)
    have : a / ((t - s) * L) + 2 * (b / ((t - s) * L) ^ 2) * (t * L) =
        (a * t * (t - s) + 2 * b * t ^ 2) / ((t - s) ^ 2 * (t * L)) := by
      field_simp
    rw [this]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have e1 : a * t * (t - s) ≤ 3 * a := by
      have : t * (t - s) ≤ 3 := by nlinarith
      nlinarith
    have e2 : 2 * b * t ^ 2 ≤ 18 * b := by
      have : t ^ 2 ≤ 9 := by nlinarith
      nlinarith
    linarith

end PlanarDrift.InteriorAux
