module

public import PlanarDrift.Statements.Elliptic.Small

/-! Proposition 4.2, §4.1, from the two clauses of the induction statement in the range
`1 ≤ r ≤ η^{-2/5}`, §§5.1–5.2. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- Proposition 4.2 from `BC.ResidualTail` and `BC.ExcessTail`. The bounds are weaker for a larger
`C_*`.
-/
theorem BC.Small.proof_of (hR : BC.ResidualTail.Stmt) (hE : BC.ExcessTail.Stmt) :
    BC.Small.Stmt := by
  intro μ _ Q hμ
  obtain ⟨C₁, η₁, hC₁, hη₁, hR⟩ := hR μ Q hμ
  obtain ⟨C₂, η₂, hC₂, hη₂, hE⟩ := hE μ Q hμ
  refine ⟨max C₁ C₂, min η₁ η₂, le_max_of_le_left hC₁, lt_min hη₁ hη₂, ?_⟩
  intro η P Cst hη hη0 hP hCst r hr
  have h1 : C₁ ≤ Cst := (le_max_left _ _).trans hCst
  have h2 : C₂ ≤ Cst := (le_max_right _ _).trans hCst
  have hR := hR η r hη (hη0.trans (min_le_left _ _)) hr.1 hr.2
  have hE := hE η r P hη (hη0.trans (min_le_right _ _)) hr.1 hr.2 hP
  have hle : ∀ {C x : ℝ}, C ≤ Cst → 0 ≤ C → ENNReal.ofReal (C * x) ≤ ENNReal.ofReal (Cst * x) :=
    fun {C x} hC hC0 => by
      rcases le_total 0 x with hx | hx
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC hx)
      · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hC0 hx)]
        exact zero_le
  refine ⟨fun x q hq _ => ?_, fun x => ?_, fun x => ?_⟩
  · refine (measure_mono fun b hb => ?_).trans ((hR x).1 q hq)
    exact (hle h1 (by linarith)).trans_lt hb
  · exact (hR x).2.trans (hle h1 (by linarith))
  · refine (measure_mono fun b hb => ?_).trans (hE x)
    simp only [mem_ofPred_eq, mul_assoc] at hb ⊢
    exact (hle h2 (by linarith)).trans_lt hb

end PlanarDrift
