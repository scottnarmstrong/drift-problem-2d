module

public import PlanarDrift.Statements.Good.Exit

/-! Target `Good.Locality` (Remark 8.14, §8.5): the weak equations in an open set see the
class of the drift in this set only. -/

public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift

theorem IsAdjointSol.congr_drift {η : ℝ} {V : Set Plane} {b b' : Plane → Plane}
    (h : b =ᵐ[volume.restrict V] b') {w : Plane → ℝ} {p : Plane → Plane}
    (hw : IsAdjointSol η b V w p) : IsAdjointSol η b' V w p :=
  ⟨hw.1, hw.2, fun φ hφ => by
    rw [← hw.3 φ hφ]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx])⟩

/-- Remark 8.14, §8.5. -/
theorem Good.Locality.proof : Good.Locality.Stmt := by
  intro η V b b' _ h
  have key : ∀ {b b' : Plane → Plane}, b =ᵐ[volume.restrict V] b' →
      posSols η b V ⊆ posSols η b' V ∧ fluxSols η b V ⊆ fluxSols η b' V := by
    intro b b' h
    refine ⟨fun w hw => ⟨hw.1.imp fun p hp => hp.congr_drift h, hw.2⟩, fun w hw => ⟨?_, hw.2⟩⟩
    obtain ⟨p, hp, hf⟩ := hw.1
    refine ⟨p, hp.congr_drift h, fun φ hφ => ?_⟩
    rw [← hf φ hφ]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx])
  refine ⟨(key h).1.antisymm (key h.symm).1, (key h).2.antisymm (key h.symm).2, fun θ f u p => ?_⟩
  refine forall₂_congr fun φ _ => Eq.congr_left ?_
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

end PlanarDrift
