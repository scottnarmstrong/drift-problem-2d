module

public import PlanarDrift.Proofs.Good.Exit.GaugeProduct
public import PlanarDrift.Statements.Elliptic.Equations

/-! Target `Good.WeightedDrift` (Corollary 6.8, §6.4): the quotient of a function in `H¹(U)` and
the density is in `H¹_loc(U)`, by a cutoff; then `TK.WeightedDrift` applies. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodExit

open Spaces

/-- The quotient of a function in `H¹` and the density, with one gradient in the whole square. -/
theorem isH1Loc_div_density {z : Plane} {l r : ℝ} {β e : Plane → Plane}
    {ρ k : Plane → ℝ} (h : IsLocalGauge (openSquare z l) r β ρ k e) (hr : 0 < r)
    {B : ℝ} (hβ : AEStronglyMeasurable β (volume.restrict (openSquare z l)))
    (hB : ∀ x, ‖β x‖ ≤ B) {w : Plane → ℝ} {pw : Plane → Plane}
    (hw : IsH1 (openSquare z l) w pw) :
    ∃ q, IsH1Loc (openSquare z l) (fun x => w x / ρ x) q := by
  obtain ⟨p, q, hp, hq, hc⟩ := h.current
  refine ⟨fun x => (ρ x)⁻¹ • pw x - (w x / ρ x ^ 2) • p x, fun z' l' hV => ?_⟩
  have hVo := isOpen_openSquare z' l'
  obtain ⟨χ, hχ, h1⟩ := exists_isTest_one_nhds (isBounded_openSquare z' l').isCompact_closure
    (isOpen_openSquare z l) hV
  have h2 := (isH10_div_density (isOpen_openSquare z l) h hr hβ hB hp hq hc
    (Bg.H1Cutoff.proof _ (isOpen_openSquare z l) w pw χ hw hχ)).toIsH1.mono hVo
      (subset_closure.trans hV)
  have h3 : ∀ x ∈ openSquare z' l', χ x = 1 ∧ ∇ χ x = 0 := fun x hx => by
    have e := h1 x (subset_closure hx)
    refine ⟨e.eq_of_nhds, ?_⟩
    rw [e.gradient_eq]
    exact gradient_const _ _
  refine h2.congr_ae ?_ ?_ <;>
    filter_upwards [ae_restrict_mem hVo.measurableSet] with x hx
  · rw [(h3 x hx).1, one_mul]
  · rw [(h3 x hx).1, (h3 x hx).2, one_mul, one_smul, smul_zero, add_zero]

end GoodExit

open GoodExit Spaces in
/-- **Corollary 6.8**, §6.4, from the estimate for a quotient in `H¹_loc`. -/
theorem Good.WeightedDrift.proof_of (hT : TK.WeightedDrift.Stmt) : Good.WeightedDrift.Stmt := by
  obtain ⟨C, hC0, hT⟩ := hT
  refine ⟨C, hC0, ?_⟩
  intro z η r σ θ lam b e ρ k hr hb hb1 hσ hθ hg hex he w pw hw heq ψ hψ hψc hψs hψb
  have hU := isOpen_openSquare z (3 * r)
  obtain ⟨q, hq⟩ := isH1Loc_div_density hg hr
    (hb.const_smul η).aestronglyMeasurable (B := |η|) (fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg η) (hb1 x)) hw
  refine hT z η r σ θ lam b e ρ k hr hb hb1 hσ hθ hg hex he w (fun x => w x / ρ x) pw q
    (fun z' l' h => hw.mono (isOpen_openSquare _ _) (subset_closure.trans h)) hq ?_ heq ψ hψ hψc
    hψs hψb
  obtain ⟨M, hM, hbd⟩ := hg.isCoeff.bounds
  filter_upwards [hbd] with x hx
  rw [mul_div_cancel₀ _ ((inv_pos.2 hM).trans_le hx.1).ne']

end PlanarDrift
