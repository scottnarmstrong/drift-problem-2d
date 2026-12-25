module

public import PlanarDrift.Proofs.Elliptic.NormsGrid.Frac
public import PlanarDrift.Proofs.Elliptic.SourceApi
public import PlanarDrift.Statements.Elliptic.Norms

/-! Tools for the steps of Proposition 6.7 (§6.4): the products of (6.12) with a
Hölder continuous field or function, the pairing with `sourceNorm` with absolute values, and the
regularity of a field with a finite Hölder norm. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.InteriorAux

open Norms

variable {z : Plane} {l : ℝ}

section Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E]
  [NormedSpace ℝ F]

/-- A linear map of norm at most one does not increase the Hölder norm. -/
lemma holderNorm_comp_le (T : E →L[ℝ] F) (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (α : ℝ) (e : Plane → E) :
    holderNorm α z l (fun x => T (e x)) ≤ holderNorm α z l e := by
  have h : ∀ v, ‖T v‖ₑ ≤ ‖v‖ₑ := fun v => enorm_le_iff_norm_le.2 (hT v)
  refine add_le_add (iSup₂_mono fun x _ => h _) (mul_le_mul_right
    (iSup₂_mono fun x _ => iSup₂_mono fun y _ => ?_) _)
  rw [← map_sub]
  exact ENNReal.div_le_div_right (h _) _

omit [NormedSpace ℝ E] in
/-- A field with a finite Hölder norm is bounded and continuous. -/
lemma holderNorm_regular (hl : 0 < l) {α : ℝ} (hα : 0 < α) {e : Plane → E}
    (h : holderNorm α z l e ≠ ∞) :
    ContinuousOn e (openSquare z l) ∧ ∃ M : ℝ, ∀ x ∈ openSquare z l, ‖e x‖ ≤ M := by
  obtain ⟨h1, h2⟩ := holderNorm_bounds hl ENNReal.toReal_nonneg (ENNReal.ofReal_toReal h).ge
  refine ⟨fun x hx => ?_, _, h1⟩
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun y hy => h2 y hy x hx) ?_
  have hc : Continuous fun y : Plane => (holderNorm α z l e).toReal * (‖y - x‖ / l) ^ α := by
    refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ => Or.inr hα.le)
  have := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := openSquare z l))
  simpa [hα.ne'] using this

end Holder

/-- The product of a function and a field. -/
@[expose] noncomputable def smulField : Plane →L[ℝ] ℝ →L[ℝ] Plane :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip

lemma smulField_apply (v : Plane) (t : ℝ) : smulField v t = t • v := rfl

lemma norm_smulField_le (v : Plane) : ‖smulField v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t => by
    rw [smulField_apply, norm_smul, mul_comm]

/-- The product of a function and a field, as a map of the function. -/
@[expose] noncomputable def smulFun : ℝ →L[ℝ] Plane →L[ℝ] Plane := ContinuousLinearMap.lsmul ℝ ℝ

lemma smulFun_apply (t : ℝ) (v : Plane) : smulFun t v = t • v := rfl

lemma norm_smulFun_le (t : ℝ) : ‖smulFun t‖ ≤ ‖t‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
    rw [smulFun_apply, norm_smul]

/-- (6.12) for the products of this section, with `α = 1/8`. -/
theorem exists_products (h : TK.Product.Stmt) {s : ℝ} (hs : 0 < s) (hs' : s < 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l K : ℝ), 0 < l →
      (∀ (e : Plane → Plane) (f : Plane → ℝ), holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K →
        posNorm s z l (fun x => f x • e x) ≤ ENNReal.ofReal (C * K) * posNorm s z l f) ∧
      (∀ e p : Plane → Plane, holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K →
        negNorm s z l (fun x => ⟪e x, p x⟫) ≤ ENNReal.ofReal (C * K) * negNorm s z l p) ∧
      ∀ (ζ : Plane → ℝ) (p : Plane → Plane), holderNorm (1 / 8) z l ζ ≤ ENNReal.ofReal K →
        negNorm s z l (fun x => ζ x • p x) ≤ ENNReal.ofReal (C * K) * negNorm s z l p := by
  obtain ⟨C, hC, h⟩ := h s (1 / 8) hs (by linarith) hs' (by norm_num)
  refine ⟨C, hC, fun z l K hl => ⟨fun e f he => ?_, fun e p he => ?_, fun ζ p hζ => ?_⟩⟩
  · exact (h ℝ Plane z l K hl (fun x => smulField (e x))
      ((holderNorm_comp_le smulField norm_smulField_le _ e).trans he) f).1
  · exact (h Plane ℝ z l K hl (fun x => innerSL ℝ (e x))
      ((holderNorm_comp_le (innerSL ℝ) (fun v => (innerSL_apply_norm ℝ v).le) _ e).trans he) p).2
  · exact (h Plane Plane z l K hl (fun x => smulFun (ζ x))
      ((holderNorm_comp_le smulFun norm_smulFun_le _ ζ).trans hζ) p).2

/-- The definition of `sourceNorm` with absolute values. -/
lemma abs_le_sourceNorm (hl : 0 < l) {s : ℝ} {L : (Plane → ℝ) → (Plane → Plane) → ℝ}
    (hL : ∀ φ r, L (-φ) (-r) = -L φ r) {φ : Plane → ℝ} {r : Plane → Plane}
    (hφ : IsH10 (openSquare z l) φ r) (h1 : funNorm s z l φ r ≤ 1) :
    ENNReal.ofReal |L φ r| ≤ sourceNorm s z l L := by
  rcases abs_choice (L φ r) with h | h
  · rw [h]
    exact le_iSup_of_le φ (le_iSup_of_le r (le_iSup_of_le hφ (le_iSup_of_le h1 le_rfl)))
  · rw [h, ← hL]
    refine le_iSup_of_le (-φ) (le_iSup_of_le (-r) (le_iSup_of_le hφ.neg (le_iSup_of_le ?_ le_rfl)))
    have := funNorm_const_mul_le (z := z) hl s (-1) φ r
    simp only [neg_mul, one_mul, neg_smul, one_smul, enorm_neg, enorm_one] at this
    exact this.trans h1

lemma abs_le_divNorm (hl : 0 < l) {s : ℝ} {F : Plane → Plane} {φ : Plane → ℝ} {r : Plane → Plane}
    (hφ : IsH10 (openSquare z l) φ r) (h1 : funNorm s z l φ r ≤ 1) :
    ENNReal.ofReal |∫ x in openSquare z l, ⟪F x, r x⟫| ≤ divNorm s z l F :=
  abs_le_sourceNorm hl (L := fun _ r => ∫ x in openSquare z l, ⟪F x, r x⟫)
    (fun φ r => by simp [integral_neg]) hφ h1

/-- Negative powers are monotone in the exponent, for a base at most one. -/
lemma rpow_neg_mono {ε a b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hab : a ≤ b) :
    ε ^ (-a) ≤ ε ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)

lemma one_le_rpow_neg {ε b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b) : 1 ≤ ε ^ (-b) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by linarith)

end PlanarDrift.InteriorAux
