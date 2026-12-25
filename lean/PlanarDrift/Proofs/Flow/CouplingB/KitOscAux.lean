module

public import PlanarDrift.Proofs.Flow.CouplingB.KitBond

/-! The arithmetic of Step 4 of Proposition 7.10, §7.6, for one bond: `Q` bounds all constants
of the class `Λ`, `w` is the weight `(1+|s|)⁻¹ e^{-κ|s|/(K'+ℓ)}`, `n = 1 + |s|`, `E = εK` and
`θ = K⁻²`. -/

public section

open MeasureTheory Set
open PlanarDrift.FlowBonds (osc_add_le osc_le_norm osc_nonneg)

namespace PlanarDrift.CouplingB

theorem pow_term_le {Q a : ℝ} (hQ : 1 ≤ Q) {m : ℕ} (hm : m ≤ 5) (ha : a ≤ 104) :
    a * Q ^ m ≤ 104 * Q ^ 5 :=
  mul_le_mul ha (pow_le_pow_right₀ hQ hm) (by positivity) (by norm_num)

theorem OscApprox.mono {ℓ : ℕ} {S S₁ δ δ₁ ρ : ℝ} {X X' Y Y' : SourceSpace →L[ℝ] LocalSpace ℓ}
    (h : OscApprox S δ ρ X X' Y Y') (hS : 0 ≤ S) (hSS : S ≤ S₁) (hδ : 0 ≤ δ) (hδδ : δ ≤ δ₁)
    (hρ : 0 ≤ ρ) : OscApprox S₁ δ₁ ρ X X' Y Y' := by
  have key : ∀ {a t t' : ℝ} (u : SourceSpace), a ≤ t * ‖u‖ → t ≤ t' → a ≤ t' * ‖u‖ :=
    fun u h1 h2 => h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))
  have hS1 := hS.trans hSS
  exact ⟨fun u => key u (h.val u) hSS, fun u => key u (h.val' u) hSS,
    fun u => key u (h.main u) hSS, fun u => key u (h.main' u) hSS,
    fun u => key u (h.err u) (by gcongr), fun u => key u (h.err' u) (by gcongr),
    fun u => key u (h.dval u) (by gcongr), fun u => key u (h.dmain u) (by gcongr),
    fun u => key u (h.derr u) (by gcongr)⟩

/-- The points with `|s| ≤ 10ℓ`: there is no leading part. -/
theorem OscApprox.of_zero {ℓ : ℕ} {S δ ρ : ℝ} {X X' : SourceSpace →L[ℝ] LocalSpace ℓ}
    (hS : 0 ≤ S) (hδ : 1 ≤ δ) (hρ : 0 ≤ ρ) (h : ∀ u, (X u).osc ≤ S * ‖u‖)
    (h' : ∀ u, (X' u).osc ≤ S * ‖u‖) (hd : ∀ u, (X' u - X u).osc ≤ S * ρ * ‖u‖) :
    OscApprox S δ ρ X X' 0 0 := by
  have h0 : (0 : LocalSpace ℓ).osc = 0 :=
    le_antisymm ((osc_le_norm _).trans_eq norm_zero) (osc_nonneg _)
  have up : ∀ {t : ℝ} (u : SourceSpace), 0 ≤ t → t * ‖u‖ ≤ t * δ * ‖u‖ := fun u ht =>
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht hδ) (norm_nonneg u)
  refine ⟨h, h', fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, hd, fun u => ?_,
    fun u => ?_⟩ <;> simp only [_root_.zero_apply, sub_zero, h0]
  · positivity
  · positivity
  · exact (h u).trans (up u hS)
  · exact (h' u).trans (up u hS)
  · positivity
  · refine (hd u).trans ((up u (by positivity)).trans_eq ?_)
    ring

/-- The points with `|s| > 10ℓ`. The slopes at the point `x` are `t`, `t'`, those at `± s` are `r`,
`r'`. -/
theorem OscApprox.of_slopes {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {I : SourceSpace →L[ℝ] ℝ}
    {X X' : SourceSpace →L[ℝ] LocalSpace ℓ} {Q w n E θ : ℝ} (hQ : 1 ≤ Q) (hw : 0 ≤ w) (hn : 1 ≤ n)
    (hE : 0 ≤ E) (hθ : 0 ≤ θ) (hIQ : ‖I‖ ≤ Q) (hℓQ : (ℓ : ℝ) ≤ Q) {t t' r r' : Fin 2 → ℝ}
    (hv : ∀ u, (X u).osc ≤ 12 * Q ^ 2 * w * ‖u‖) (hv' : ∀ u, (X' u).osc ≤ 12 * Q ^ 2 * w * ‖u‖)
    (hd : ∀ u, (X' u - X u).osc ≤ 12 * Q ^ 2 * w * (θ * n ^ 2) * ‖u‖)
    (he : ∀ u, (X u - slopeBond ℓ I t u).osc ≤ 48 * Q ^ 3 * w * (E + n⁻¹) * ‖u‖)
    (he' : ∀ u, (X' u - slopeBond ℓ I t' u).osc ≤ 48 * Q ^ 3 * w * (E + n⁻¹) * ‖u‖)
    (hde : ∀ u, (X' u - X u - slopeBond ℓ I (fun j => t' j - t j) u).osc ≤
      12 * Q ^ 2 * w * (E + n⁻¹) * (θ * n ^ 2) * ‖u‖)
    (t1 : ∀ j, |r j| ≤ Q * w) (t2 : ∀ j, |r' j| ≤ Q * w)
    (t3 : ∀ j, |t j - r j| ≤ Q ^ 2 * w * n⁻¹) (t4 : ∀ j, |t' j - r' j| ≤ Q ^ 2 * w * n⁻¹)
    (t5 : ∀ j, |r' j - r j| ≤ 2 * Q ^ 2 * w * (θ * n ^ 2))
    (t6 : ∀ j, |(t' j - t j) - (r' j - r j)| ≤ 2 * Q ^ 3 * w * (θ * n ^ 2) * n⁻¹) :
    OscApprox (104 * Q ^ 5 * w) (E + n⁻¹) (θ * n ^ 2) X X' (slopeBond ℓ I r)
      (slopeBond ℓ I r') := by
  have hQ0 : 0 < Q := by linarith
  have hn0 : 0 < n := by linarith
  set ρ := θ * n ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set δ := E + n⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hnδ : n⁻¹ ≤ δ := le_add_of_nonneg_left hE
  have p2 : 12 * Q ^ 2 ≤ 104 * Q ^ 5 := pow_term_le hQ (by norm_num) (by norm_num)
  have p3 : 4 * Q ^ 3 ≤ 104 * Q ^ 5 := pow_term_le hQ (by norm_num) (by norm_num)
  have p4 : 8 * Q ^ 4 ≤ 104 * Q ^ 5 := pow_term_le hQ (by norm_num) (by norm_num)
  have p5 : 48 * Q ^ 3 + 4 * Q ^ 4 ≤ 104 * Q ^ 5 := by
    have h1 : Q ^ 3 ≤ Q ^ 5 := pow_le_pow_right₀ hQ (by norm_num)
    have h2 : Q ^ 4 ≤ Q ^ 5 := pow_le_pow_right₀ hQ (by norm_num)
    have h3 : 0 ≤ Q ^ 5 := by positivity
    linarith
  have p6 : 12 * Q ^ 2 + 8 * Q ^ 5 ≤ 104 * Q ^ 5 := by
    have h1 : Q ^ 2 ≤ Q ^ 5 := pow_le_pow_right₀ hQ (by norm_num)
    have h3 : 0 ≤ Q ^ 5 := by positivity
    linarith
  have up : ∀ {a b c : ℝ} (u : SourceSpace), a ≤ b * ‖u‖ → b ≤ c → a ≤ c * ‖u‖ :=
    fun u h1 h2 => h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))
  have sb : ∀ {f : Fin 2 → ℝ} {B : ℝ} (u : SourceSpace), (∀ j, |f j| ≤ B) → 0 ≤ B →
      (slopeBond ℓ I f u).osc ≤ 4 * (Q * Q * B) * ‖u‖ := fun u h hB =>
    up u (osc_slopeBond_le hℓ I h u) (by gcongr)
  have main : ∀ {f : Fin 2 → ℝ} (u : SourceSpace), (∀ j, |f j| ≤ Q * w) →
      (slopeBond ℓ I f u).osc ≤ 104 * Q ^ 5 * w * ‖u‖ := fun u h =>
    up u (sb u h (by positivity)) (by
      calc 4 * (Q * Q * (Q * w)) = 4 * Q ^ 3 * w := by ring
        _ ≤ _ := by gcongr)
  have err : ∀ {f k : Fin 2 → ℝ} {Z : SourceSpace →L[ℝ] LocalSpace ℓ} (u : SourceSpace),
      (Z u - slopeBond ℓ I f u).osc ≤ 48 * Q ^ 3 * w * δ * ‖u‖ →
      (∀ j, |f j - k j| ≤ Q ^ 2 * w * n⁻¹) →
      (Z u - slopeBond ℓ I k u).osc ≤ 104 * Q ^ 5 * w * δ * ‖u‖ := fun {f k Z} u h1 h2 => by
    rw [← sub_add_sub_cancel _ (slopeBond ℓ I f u), slopeBond_sub]
    refine (osc_add_le _ _).trans ((add_le_add h1 (sb u h2 (by positivity))).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
    calc _ ≤ 48 * Q ^ 3 * w * δ + 4 * (Q * Q * (Q ^ 2 * w * δ)) := by gcongr
      _ = (48 * Q ^ 3 + 4 * Q ^ 4) * w * δ := by ring
      _ ≤ _ := by gcongr
  refine ⟨fun u => up u (hv u) (by gcongr), fun u => up u (hv' u) (by gcongr),
    fun u => main u t1, fun u => main u t2, fun u => err u (he u) t3, fun u => err u (he' u) t4,
    fun u => up u (hd u) (by gcongr), fun u => ?_, fun u => ?_⟩
  · rw [slopeBond_sub]
    refine up u (sb u t5 (by positivity)) ?_
    calc _ = 8 * Q ^ 4 * w * ρ := by ring
      _ ≤ _ := by gcongr
  · rw [sub_sub_sub_comm, slopeBond_sub, ← sub_add_sub_cancel _
      (slopeBond ℓ I (fun j => t' j - t j) u), slopeBond_sub]
    refine (osc_add_le _ _).trans ((add_le_add (hde u) (sb u t6 (by positivity))).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
    calc _ ≤ 12 * Q ^ 2 * w * δ * ρ + 4 * (Q * Q * (2 * Q ^ 3 * w * ρ * δ)) := by gcongr
      _ = (12 * Q ^ 2 + 8 * Q ^ 5) * w * δ * ρ := by ring
      _ ≤ _ := by gcongr

/-- The slopes with the factor `γ = 1-θ`. `G`, `G'` are the slopes at `x`, and `F`, `F'` those at
`± s`. -/
theorem slope_bounds {Q w n θ θ' G G' F F' : ℝ} (hQ : 1 ≤ Q) (hw : 0 ≤ w) (hn : 1 ≤ n)
    (hθ0 : 0 ≤ θ') (hθ' : θ' ≤ θ) (hθ1 : θ ≤ 1) (h1 : |F| ≤ Q * w) (h2 : |F'| ≤ Q * w)
    (h3 : |G - F| ≤ Q ^ 2 * (w * n⁻¹)) (h4 : |G' - F'| ≤ Q ^ 2 * (w * n⁻¹))
    (h5 : |F' - F| ≤ Q ^ 2 * θ * (n * (w * n)))
    (h6 : |(G' - G) - (F' - F)| ≤ Q ^ 3 * θ * (w * n)) :
    |(1 - θ) * F| ≤ Q * w ∧ |(1 - θ') * F'| ≤ Q * w ∧
    |(1 - θ) * G - (1 - θ) * F| ≤ Q ^ 2 * w * n⁻¹ ∧
    |(1 - θ') * G' - (1 - θ') * F'| ≤ Q ^ 2 * w * n⁻¹ ∧
    |(1 - θ') * F' - (1 - θ) * F| ≤ 2 * Q ^ 2 * w * (θ * n ^ 2) ∧
    |((1 - θ') * G' - (1 - θ) * G) - ((1 - θ') * F' - (1 - θ) * F)| ≤
      2 * Q ^ 3 * w * (θ * n ^ 2) * n⁻¹ := by
  have hθ : 0 ≤ θ := hθ0.trans hθ'
  have hn0 : 0 < n := by linarith
  have hQ0 : 0 < Q := by linarith
  have g : |1 - θ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have g' : |1 - θ'| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have gg : |(1 - θ') - (1 - θ)| ≤ θ := abs_le.2 ⟨by linarith, by linarith⟩
  have one : ∀ {a b c : ℝ}, |a| ≤ 1 → |b| ≤ c → |a * b| ≤ c := fun ha hb => by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨one g h1, one g' h2, ?_, ?_, ?_, ?_⟩
  · rw [← mul_sub]; exact (one g h3).trans_eq (by ring)
  · rw [← mul_sub]; exact (one g' h4).trans_eq (by ring)
  · have e : (1 - θ') * F' - (1 - θ) * F = (1 - θ') * (F' - F) + ((1 - θ') - (1 - θ)) * F := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (one g' h5)
      (show _ ≤ θ * (Q * w) from ?_)).trans ?_)
    · rw [abs_mul]; exact mul_le_mul gg h1 (abs_nonneg _) hθ
    · have : θ * (Q * w) ≤ θ * (Q * w) * (Q * n ^ 2) :=
        le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le hQ (one_le_pow₀ hn))
      calc _ ≤ Q ^ 2 * θ * (n * (w * n)) + θ * (Q * w) * (Q * n ^ 2) := by gcongr
        _ = _ := by ring
  · have e : ((1 - θ') * G' - (1 - θ) * G) - ((1 - θ') * F' - (1 - θ) * F) =
        (1 - θ') * ((G' - G) - (F' - F)) + ((1 - θ') - (1 - θ)) * (G - F) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (one g' h6)
      (show _ ≤ θ * (Q ^ 2 * (w * n⁻¹)) from ?_)).trans ?_)
    · rw [abs_mul]; exact mul_le_mul gg h3 (abs_nonneg _) hθ
    · have h7 : n⁻¹ ≤ n := (inv_le_one_of_one_le₀ hn).trans hn
      have h8 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQ (by norm_num)
      calc _ ≤ Q ^ 3 * θ * (w * n) + θ * (Q ^ 3 * (w * n)) := by gcongr
        _ = _ := by field_simp; ring

end PlanarDrift.CouplingB
