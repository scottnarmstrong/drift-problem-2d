module

public import PlanarDrift.Proofs.Sharp.Basic
public import PlanarDrift.Statements.Sharp.Main

/-! The setting `AtAllLengths` of Section 13, §13: conjunctions, consequences, and the passage
from the setting `Standing` of Section 11, for one length, to all large powers of two. -/

public section

open MeasureTheory Filter Set

namespace PlanarDrift.SharpFrame

variable {μ : Measure Drift} [hμ : IsProbabilityMeasure μ] {Q A : ℝ}

lemma atAll_and {B B' : (ℝ → Scales) → Prop} (h : AtAllLengths μ Q A B)
    (h' : AtAllLengths μ Q A B') : AtAllLengths μ Q A fun S => B S ∧ B' S := by
  obtain ⟨P1, h⟩ := h
  obtain ⟨P2, h'⟩ := h'
  refine ⟨max P1 P2, fun Cst P hCst hP => ?_⟩
  obtain ⟨e1, he1, h⟩ := h Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨e2, he2, h'⟩ := h' Cst P hCst ((le_max_right _ _).trans hP)
  exact ⟨min e1 e2, lt_min he1 he2, fun η hη hI =>
    ⟨h η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ hI, h' η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ hI⟩⟩

lemma atAll_mono {B B' : (ℝ → Scales) → Prop} (h : AtAllLengths μ Q A B)
    (hB : ∀ Cst P η : ℝ, 1 ≤ Cst → 0 < η → (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) →
      B (fun r => ⟨μ, hμ, Q, η, A, Cst, P, r⟩) → B' fun r => ⟨μ, hμ, Q, η, A, Cst, P, r⟩) :
    AtAllLengths μ Q A B' := by
  obtain ⟨P1, h⟩ := h
  refine ⟨P1, fun Cst P hCst hP => ?_⟩
  obtain ⟨e1, he1, h⟩ := h Cst P hCst hP
  exact ⟨e1, he1, fun η hη hI => hB Cst P η hCst hη.1 hI (h η hη hI)⟩

/-- What holds in the setting of Section 11 holds for all large powers of two. -/
lemma atAll_of_standing {B : Scales → Prop} (h : Standing μ Q A fun S _ => B S) :
    AtAllLengths μ Q A fun S => ∀ᶠ n : ℕ in atTop, B (S (2 ^ n)) := by
  obtain ⟨P1, h⟩ := h
  refine ⟨P1, fun Cst P hCst hP => ?_⟩
  obtain ⟨L, e1, -, he1, h⟩ := h Cst P hCst hP
  refine ⟨e1, he1, fun η hη hI => ?_⟩
  filter_upwards [SharpBasic.tendsto_two_pow.eventually_ge_atTop (η ^ (-(2 / 5) : ℝ))] with n hn
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  exact h η hη _ hn (hI _ h1) _ ⟨le_rfl, by linarith⟩

end PlanarDrift.SharpFrame
