module

public import PlanarDrift.Proofs.Elliptic.Harmonic.WeakCore
public import PlanarDrift.Statements.Elliptic.Harmonic
public import PlanarDrift.Statements.Elliptic.Interior
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `TK.HarmonicWeak`, Step 1 of Proposition 6.9, (6.26), §6.5, from (6.25),
`TK.InteriorEnergy`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

open Norms HarmonicSq

/-- Step 1 of Proposition 6.9, §6.5. -/
theorem TK.HarmonicWeak.proof_of (hI : TK.InteriorEnergy.Stmt) : TK.HarmonicWeak.Stmt := by
  obtain ⟨C₁, hC₁, hI⟩ := hI 1
  obtain ⟨Cr, hCr, hR⟩ := restrict_norms TK.GridChange.proof (s := 1 / 10) (m := 2) (by norm_num)
    (by norm_num) one_le_two
  obtain ⟨C₂, hC₂, hW⟩ := exists_weak_core
  have hCr0 : 0 < Cr := by linarith
  set K := 7 / 3 * (C₁ + Cr) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨C₂ * K, by positivity, ?_⟩
  intro z L σ δ ρ k e hL hδ hδ1 hc hσ hex he c₁ c₂ c₃ h1 h2 h30 h3 g f p A B hA hB hf hsol hfA hgB
  have hl : 0 < 7 / 3 * L := by positivity
  have hsub : openSquare z (7 / 3 * L) ⊆ openSquare z (3 * L) :=
      Hoelder.openSquare_mono z (by linarith)
  have hfW : IsH1 (openSquare z (7 / 3 * L)) f p :=
    hf z _ (closure_square_subset z (by linarith))
  set ν := δ * A + B with hν
  have hν0 : 0 ≤ ν := by positivity
  have hνM : δ * (A + B) ≤ ν := by nlinarith
  obtain ⟨b1, b2⟩ := hI z L σ δ ρ k e hL hc hσ hδ hδ1 hex
    (he.trans (ENNReal.ofReal_le_ofReal hδ1)) c₁ c₂ c₃ h1 h2 h3 g f p (A + B) (by positivity) hf
    hsol (by rw [ENNReal.ofReal_add hA hB]; exact add_le_add hfA hgB)
  have e1 : ENNReal.ofReal (7 / 3 * L) = ENNReal.ofReal (7 / 3) * ENNReal.ofReal L :=
    ENNReal.ofReal_mul (by norm_num)
  have scale : ∀ (N : ℝ≥0∞) (b : ℝ), 0 ≤ b → ENNReal.ofReal L * N ≤ ENNReal.ofReal b →
      ENNReal.ofReal (7 / 3 * L) * N ≤ ENNReal.ofReal (7 / 3 * b) := fun N b _ h => by
    rw [e1, mul_assoc, ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right h _
  have c1 : ENNReal.ofReal (7 / 3 * L) * holderNorm (1 / 8) z (7 / 3 * L) e ≤
      ENNReal.ofReal (7 / 3 * δ) :=
    scale _ _ hδ (le_trans (mul_le_mul_right
      (holderNorm_restrict (by norm_num) hl.le (by linarith) hsub e) _) he)
  have c2 : ENNReal.ofReal (7 / 3 * L) * negNorm (1 / 10) z (7 / 3 * L)
      (fun x => flux ρ k p x - σ • p x) ≤ ENNReal.ofReal (K * ν) := by
    refine (scale _ _ (by positivity) b2).trans (ENNReal.ofReal_le_ofReal ?_)
    calc 7 / 3 * (C₁ * δ * (A + B)) = 7 / 3 * C₁ * (δ * (A + B)) := by ring
      _ ≤ 7 / 3 * C₁ * ν := by gcongr
      _ ≤ K * ν := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hν0
  have c3 : ENNReal.ofReal (7 / 3 * L) * posNorm (1 / 10) z (7 / 3 * L) g ≤
      ENNReal.ofReal (K * ν) := by
    refine (scale _ (Cr * B) (by positivity) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · refine (mul_le_mul_right (hR Plane z z (3 * L) (7 / 3 * L) hl (by linarith) (by linarith)
        hsub g).1 _).trans ?_
      rw [mul_left_comm, ENNReal.ofReal_mul hCr0.le]
      exact mul_le_mul_right hgB _
    · have hBν : B ≤ ν := by rw [hν]; nlinarith
      calc 7 / 3 * (Cr * B) = 7 / 3 * Cr * B := by ring
        _ ≤ 7 / 3 * Cr * ν := by gcongr
        _ ≤ K * ν := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hν0
  obtain ⟨h, d1, d2, d3, d4, d5, d6⟩ := hW z (7 / 3 * L) σ (7 / 3 * δ) (C₁ * (A + B)) (K * ν) ρ k e
    c₁ c₂ c₃ g f p hl (hc.mono hsub) hσ (by positivity) (by positivity) (by positivity) (by
      calc 7 / 3 * δ * (C₁ * (A + B)) = 7 / 3 * C₁ * (δ * (A + B)) := by ring
        _ ≤ 7 / 3 * C₁ * ν := by gcongr
        _ ≤ K * ν := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hν0)
    c1 h1 h2 h30 (by nlinarith) hfW (weakSol_restrict (by linarith) hsol)
    ((le_self_add.trans le_self_add).trans b1) c2 c3
  refine ⟨h, d1, d2, d3, d4, ?_, ?_⟩
  · refine (add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)).trans
      (d5.trans (ENNReal.ofReal_le_ofReal (mul_assoc C₂ K ν).ge))
  · exact d6.trans (ENNReal.ofReal_le_ofReal (mul_assoc C₂ K ν).ge)

end PlanarDrift
