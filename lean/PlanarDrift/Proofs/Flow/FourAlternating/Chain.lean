module

public import PlanarDrift.Proofs.Flow.CouplingB.KitFour
public import PlanarDrift.Proofs.Flow.FourAlternating.Quad

/-! For `Flow.FourAlternating.Stmt` (§7.6): the chain `ABAB` with a functional and a datum,
for the positions `0`, `s`, `r`, `s+w`, and its leading part for a datum which is known up to
constants. -/

public section

open MeasureTheory Set

namespace PlanarDrift.FourAlt

open CouplingB

variable {ℓ : ℕ}

/-- A functional of the chain `ABAB`, applied to a datum which depends on the points `s`, `w`. -/
@[expose] def altTerm (β : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (ψ : SourceSpace →L[ℝ] ℝ)
    (h : (Fin 2 → ℤ) → (Fin 2 → ℤ) → LocalSpace ℓ) : TermFun ℓ := fun s r w A A' B B' =>
  ψ (A (β (0 - s) (B (β (s - r) (A' (β (r - (s + w)) (B' (h s w))))))))

theorem isTerm_alt (a : ℝ) (β : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (ψ : SourceSpace →L[ℝ] ℝ) (h : (Fin 2 → ℤ) → (Fin 2 → ℤ) → LocalSpace ℓ) :
    IsTerm a (altTerm β ψ h) where
  cont s r w := by unfold altTerm; fun_prop
  linA s r w A B B' := ⟨ψ.comp (A.comp ((β (0 - s)).comp (B.comp (β (s - r))))),
    β (r - (s + w)) (B' (h s w)), fun _ => rfl⟩
  linB s r w A A' B := ⟨ψ.comp (A.comp ((β (0 - s)).comp (B.comp ((β (s - r)).comp
    (A'.comp (β (r - (s + w)))))))), h s w, fun _ => rfl⟩
  bdd s r w := ⟨_, fun _ _ _ _ h1 h2 h3 h4 =>
    abs_apply_le h1 (norm_step_le h3 (norm_step_le h2 (norm_step_le h4 le_rfl)))⟩

/-- Data at the lengths `K` and `K'` with their leading parts, up to constants. -/
structure OscVec (S δ ρ : ℝ) (h h' m m' : LocalSpace ℓ) : Prop where
  val : h.osc ≤ S
  val' : h'.osc ≤ S
  main : m.osc ≤ S
  main' : m'.osc ≤ S
  err : (h - m).osc ≤ S * δ
  err' : (h' - m').osc ≤ S * δ
  dval : (h' - h).osc ≤ S * ρ
  dmain : (m' - m).osc ≤ S * ρ
  derr : (h' - m' - (h - m)).osc ≤ S * δ * ρ

theorem OscVec.apply {S δ ρ a : ℝ} {h h' m m' : LocalSpace ℓ} (H : OscVec S δ ρ h h' m m')
    {B : Op ℓ} (hB : ‖B‖ ≤ a) (h1 : B (LocalSpace.one ℓ) = 0) :
    Approx (a * S) δ ρ (B h) (B h') (B m) (B m') := by
  have ha := (norm_nonneg B).trans hB
  have key : ∀ {v : LocalSpace ℓ} {t : ℝ}, v.osc ≤ t → ‖B v‖ ≤ a * t := fun hv =>
    (norm_le_osc h1 hB _).trans (mul_le_mul_of_nonneg_left hv ha)
  refine ⟨key H.val, key H.val', key H.main, key H.main', ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_sub, mul_assoc]; exact key H.err
  · rw [← map_sub, mul_assoc]; exact key H.err'
  · rw [← map_sub, mul_assoc]; exact key H.dval
  · rw [← map_sub, mul_assoc]; exact key H.dmain
  · rw [← map_sub, ← map_sub, ← map_sub, mul_assoc, mul_assoc, ← mul_assoc S]; exact key H.derr

/-- The coefficients of the leading part, for the slopes `t` and the position `s`. -/
@[expose] noncomputable def altCoeff (t : Fin 2 → ℝ) (s : Fin 2 → ℤ) (q : Idx) : ℝ :=
  2 * (s q.2.2.2 : ℝ) * (t q.1 * t q.2.1 * t q.2.2.1)

theorem quadForm_altCoeff (Z : ℝ) (t : Fin 2 → ℝ) (s : Fin 2 → ℤ) :
    quadForm Z (altCoeff t s) = 2 * Z ^ 2 * ((∑ j, t j ^ 2) * ∑ j, (s j : ℝ) * t j) := by
  simp only [quadForm, altCoeff, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num
  ring

/-- The leading part of the datum. -/
@[expose] noncomputable def altDatum (ℓ : ℕ) (s : Fin 2 → ℤ) : LocalSpace ℓ :=
  ∑ i, (2 * (s i : ℝ)) • LocalSpace.coord ℓ i

theorem lead_alt (I : SourceSpace →L[ℝ] ℝ) (A A' B B' : Op ℓ) (t : Fin 2 → ℝ) (s : Fin 2 → ℤ) :
    I (A (slopeBond ℓ I (fun j => -1 * t j) (B (slopeBond ℓ I (fun j => 1 * t j)
      (A' (slopeBond ℓ I (fun j => -1 * t j) (B' (altDatum ℓ s)))))))) =
      quadLead I (altCoeff t s) A A' B B' := by
  have e : I (B' (altDatum ℓ s)) = ∑ i, 2 * (s i : ℝ) * I (B' (LocalSpace.coord ℓ i)) := by
    simp only [altDatum, map_sum, map_smul, smul_eq_mul]
  rw [lead_step, lead_step, lead_step, e]
  simp only [quadLead, quad, altCoeff, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

variable {a p w δ ρ S₁ S₂ : ℝ} {ψ ψ' J I : SourceSpace →L[ℝ] ℝ}
  {h h' : (Fin 2 → ℤ) → (Fin 2 → ℤ) → LocalSpace ℓ}

/-- The chain and its leading part, with the bonds close to `± s`. -/
theorem approx_alt {β β' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hψ : Approx S₁ δ ρ ψ ψ' J J)
    {s : Fin 2 → ℤ} {t t' : Fin 2 → ℝ}
    (hβ : ∀ (x : Fin 2 → ℤ) (c : ℝ), (c = 1 ∧ ‖x - s‖ ≤ 2 * ℓ ∨ c = -1 ∧ ‖x + s‖ ≤ 2 * ℓ) →
      OscApprox (p * w) δ ρ (β x) (β' x) (slopeBond ℓ I fun j => c * t j)
        (slopeBond ℓ I fun j => c * t' j)) {r v : Fin 2 → ℤ} (hr : ‖r‖ ≤ ℓ) (hv : ‖v‖ ≤ ℓ)
    {m : LocalSpace ℓ} (hh : OscVec S₂ δ ρ (h s v) (h' s v) m m)
    {A A' B B' : Op ℓ} (n1 : ‖A‖ ≤ a) (n2 : ‖A'‖ ≤ a) (n3 : ‖B‖ ≤ a) (n4 : ‖B'‖ ≤ a)
    (o1 : A (LocalSpace.one ℓ) = 0) (o2 : A' (LocalSpace.one ℓ) = 0)
    (o3 : B (LocalSpace.one ℓ) = 0) (o4 : B' (LocalSpace.one ℓ) = 0) :
    Approx (256 * (a ^ 4 * p ^ 3 * (w ^ 3 * (S₁ * S₂)))) δ ρ (altTerm β ψ h s r v A A' B B')
      (altTerm β' ψ' h' s r v A A' B B')
      (J (A (slopeBond ℓ I (fun j => -1 * t j) (B (slopeBond ℓ I (fun j => 1 * t j)
        (A' (slopeBond ℓ I (fun j => -1 * t j) (B' m))))))))
      (J (A (slopeBond ℓ I (fun j => -1 * t' j) (B (slopeBond ℓ I (fun j => 1 * t' j)
        (A' (slopeBond ℓ I (fun j => -1 * t' j) (B' m)))))))) := by
  have b1 := hβ (0 - s) (-1) (.inr ⟨rfl, by simp⟩)
  have b2 := hβ (r - (s + v)) (-1) (.inr ⟨rfl, by
    rw [show r - (s + v) + s = r - v by abel]
    linarith [norm_sub_le r v]⟩)
  have b4 := hβ (s - r) 1 (.inl ⟨rfl, by
    rw [show s - r - s = -r by abel, norm_neg]
    linarith [norm_nonneg r]⟩)
  have k := hψ.apply (approx_step hp hw hδ hρ b1 n1 o1 (approx_step hp hw hδ hρ b4 n3 o3
    (approx_step hp hw hδ hρ b2 n2 o2 (hh.apply n4 o4)))) hδ hρ
  convert k using 1
  all_goals first | rfl | ring1

end PlanarDrift.FourAlt
