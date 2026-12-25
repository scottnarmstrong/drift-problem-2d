module

public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Statements.Elliptic.Harmonic
public import PlanarDrift.Statements.Elliptic.Interior
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Proposition 6.9 from its two steps, §6.5: the numbers `M` and `ν` of §6.5, and
the restriction from `(7/3)□` to `2□`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

open Norms

/-- Proposition 6.9 from `TK.HarmonicWeak`, `TK.HarmonicSup` and `TK.ContinuousVersion`. -/
theorem TK.Harmonic.proof_of (hG : TK.GridChange.Stmt) (hS : TK.SquaresCover.Stmt)
    (hW : TK.HarmonicWeak.Stmt) (hB : TK.HarmonicSup.Stmt) (hV : TK.ContinuousVersion.Stmt) :
    TK.Harmonic.Stmt := by
  obtain ⟨Cs, hCs, hS⟩ := restrict_excess hS
  obtain ⟨Cr, hCr, hR⟩ := restrict_norms hG (s := 1 / 10) (m := 2) (by norm_num) (by norm_num)
    one_le_two
  obtain ⟨Cf, hCf, hF⟩ := restrict_funNorm hG (s := 1 / 10) (m := 2) (by norm_num) (by norm_num)
    one_le_two
  obtain ⟨C₁, hC₁, hW⟩ := hW
  obtain ⟨C₂, hC₂, hB⟩ := hB Cs (1 / 14) (by norm_num)
  have hCr0 : 0 ≤ Cr := by linarith
  have hCf0 : 0 ≤ Cf := by linarith
  refine ⟨C₂ * (C₁ + 2) + Cf * C₁ + Cr * C₁, by positivity, ?_⟩
  intro z L σ δ ρ k e hL hδ hδ1 hc hσ hex he c₁ c₂ c₃ h1 h2 h30 h3 g f p A B hA hB0 hf hsol hfA hgB
  have hl : 0 < 7 / 3 * L := by positivity
  have hsub : openSquare z (7 / 3 * L) ⊆ openSquare z (3 * L) :=
      Hoelder.openSquare_mono z (by linarith)
  have hsub2 : openSquare z (2 * L) ⊆ openSquare z (7 / 3 * L) :=
      Hoelder.openSquare_mono z (by linarith)
  have hfW : IsH1 (openSquare z (7 / 3 * L)) f p :=
    hf z _ (closure_square_subset z (by linarith))
  obtain ⟨h, hhC, hheq, hhH, -, b1, b2⟩ := hW z L σ δ ρ k e hL hδ hδ1 hc hσ hex he c₁ c₂ c₃ h1 h2
    h30 h3 g f p A B hA hB0 hf hsol hfA hgB
  obtain ⟨f', hf'c, hf'⟩ := hV z (3 * L) ρ k e c₁ c₂ c₃ g f p (by positivity) hc
    (ne_top_of_mul_le hL he) (ne_top_of_mul_le hL hgB) hf hsol
  have hf'W : f' =ᵐ[volume.restrict (openSquare z (7 / 3 * L))] f :=
    ae_restrict_of_ae_restrict_of_subset hsub hf'
  set ν := δ * A + B with hν
  have hν0 : 0 ≤ ν := by positivity
  have hνA : ν ≤ A + B := by nlinarith
  have b3 : funNorm (1 / 10) z (7 / 3 * L) (fun x => f x - h x) (fun x => p x - ∇ h x) ≤
      ENNReal.ofReal (C₁ * ν) := (le_add_right le_rfl).trans b1
  -- the bound of `h` in `L²`
  have hhM : avgNorm 2 z (7 / 3 * L) h ≤ ENNReal.ofReal ((C₁ + 2) * (A + B)) := by
    have e1 : avgNorm 2 z (7 / 3 * L) f ≤ ENNReal.ofReal (2 * A) := by
      refine (avgNorm_restrict (by positivity) hl hsub f).trans ?_
      rw [ENNReal.ofReal_mul zero_le_two]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hfA
      rw [mul_div_mul_right _ _ hL.ne']; norm_num
    have e2 : avgNorm 2 z (7 / 3 * L) (fun x => f x - h x) ≤ ENNReal.ofReal (C₁ * ν) :=
      (le_add_right le_rfl).trans b3
    have e3 : h = f - fun x => f x - h x := by funext x; simp
    have e4 : avgNorm 2 z (7 / 3 * L) h ≤
        avgNorm 2 z (7 / 3 * L) f + avgNorm 2 z (7 / 3 * L) (fun x => f x - h x) := by
      conv_lhs => rw [avgNorm, e3]
      exact eLpNorm_sub_le one_le_two
    refine (e4.trans (add_le_add e1 e2)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_left hνA hC₁.le]
  -- the bound at the points of `2□`
  have hsup : ∀ x ∈ openSquare z (2 * L), ‖f' x - h x‖ ≤ C₂ * ((C₁ + 2) * ν) := fun x hx => by
    refine hB z (7 / 3 * L) σ δ c₃ ((C₁ + 2) * (A + B)) ((C₁ + 2) * ν) ρ k hl hδ hδ1 (hc.mono hsub)
      hσ (hS z z (3 * L) (7 / 3 * L) σ δ ρ k hl (by linarith) (by linarith [hσ.1]) hδ hsub
        (by positivity) hc hex) (by nlinarith) (by positivity) ?_ (by gcongr) f' h p
      (hfW.congr_ae hf'W.symm EventuallyEq.rfl) (hf'c.mono hsub) hhC hheq hhH hhM ?_ ?_ x
      (square_subset_of_mem hx (by linarith))
    · have : δ * (A + B) ≤ ν := by nlinarith
      nlinarith
    · refine ((funNorm_congr _ (hf'W.sub EventuallyEq.rfl) EventuallyEq.rfl).trans_le b3).trans
        (ENNReal.ofReal_le_ofReal (by nlinarith))
    · exact b2.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  refine ⟨h, hhC.mono hsub2, fun x hx => hheq x (hsub2 hx),
    IsH1.mono (isOpen_openSquare _ _) hsub2 hhH, ?_⟩
  have c1 : avgNorm ∞ z (2 * L) (fun x => f x - h x) ≤ ENNReal.ofReal (C₂ * ((C₁ + 2) * ν)) := by
    have : (fun x => f x - h x) =ᵐ[volume.restrict (openSquare z (2 * L))] fun x => f' x - h x :=
      ae_restrict_of_ae_restrict_of_subset hsub2 (hf'W.symm.sub EventuallyEq.rfl)
    rw [avgNorm_congr this]
    exact avgNorm_top_le (((hf'c.mono (hsub2.trans hsub)).sub
      (hhC.continuousOn.mono hsub2)).aestronglyMeasurable (isOpen_openSquare _ _).measurableSet)
      hsup
  have c2 : funNorm (1 / 10) z (2 * L) (fun x => f x - h x) (fun x => p x - ∇ h x) ≤
      ENNReal.ofReal (Cf * (C₁ * ν)) := by
    refine (hF z z (7 / 3 * L) (2 * L) (by positivity) (by linarith) (by linarith) hsub2 _
      _).trans ?_
    rw [ENNReal.ofReal_mul hCf0]
    exact mul_le_mul_right b3 _
  have c3 : ENNReal.ofReal L * negNorm (1 / 10) z (2 * L) (fun x => flux ρ k p x - σ • ∇ h x) ≤
      ENNReal.ofReal (Cr * (C₁ * ν)) := by
    refine (mul_le_mul_right (hR Plane z z (7 / 3 * L) (2 * L) (by positivity) (by linarith)
      (by linarith) hsub2 _).2 _).trans ?_
    rw [mul_left_comm, ENNReal.ofReal_mul hCr0]
    exact mul_le_mul_right ((le_add_left le_rfl).trans b1) _
  refine (add_le_add (add_le_add c1 c2) c3).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end PlanarDrift
