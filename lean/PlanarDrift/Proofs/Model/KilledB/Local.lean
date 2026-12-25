module

public import PlanarDrift.Statements.Model.Killed
import PlanarDrift.Proofs.Model.KilledB.Basic

/-! Target `Killed.Local` (`u.model.killed.local`, first part, §5.2, §7.1): the
resolvents in `U` depend on the drift in `U` only. By uniqueness and continuity. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace KilledB

variable {U : Set Plane} {η θ : ℝ} {b b' : Plane → Plane}

private theorem killedSol_congr_drift (hS : Killed.Solves.Stmt) (hU : IsOpen U)
    (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hb' : Measurable b') (hb1' : ∀ x, ‖b' x‖ ≤ 1)
    (h : ∀ᵐ x ∂volume.restrict U, b x = b' x) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) : killedSol U η b θ f = killedSol U η b' θ f := by
  obtain ⟨-, h0, hc, p, hp, he, -⟩ := hS U η θ b hU hθ hb hb1 f hf
  obtain ⟨-, h0', hc', p', -, -, hu⟩ := hS U η θ b' hU hθ hb' hb1' f hf
  have h1 := hu _ p hp fun φ hφ => by
    rw [← he φ hφ]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx])
  funext x
  by_cases hx : x ∈ U
  · exact Measure.eqOn_open_of_ae_eq h1 hU hc hc' hx
  · rw [h0 x hx, h0' x hx]

private theorem killedAdjoint_congr_drift (hS : Killed.Adjoint.Stmt) (hU : IsOpen U)
    (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hb' : Measurable b') (hb1' : ∀ x, ‖b' x‖ ≤ 1)
    (h : ∀ᵐ x ∂volume.restrict U, b x = b' x) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    killedAdjoint U η b θ f = killedAdjoint U η b' θ f := by
  obtain ⟨-, h0, hc, p, hp, he, -⟩ := hS U η θ b hU hθ hb hb1 f hf
  obtain ⟨-, h0', hc', p', -, -, hu⟩ := hS U η θ b' hU hθ hb' hb1' f hf
  have h1 := hu _ p hp fun φ hφ => by
    rw [← he φ hφ]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx])
  funext x
  by_cases hx : x ∈ U
  · exact Measure.eqOn_open_of_ae_eq h1 hU hc hc' hx
  · rw [h0 x hx, h0' x hx]

end KilledB

open KilledB

theorem Killed.Local.proof_of (hS : Killed.Solves.Stmt) (hA : Killed.Adjoint.Stmt) :
    Killed.Local.Stmt := by
  intro U η θ b b' hU hθ hb hb1 hb' hb1' h
  refine ⟨fun x => measure_ext_bounded fun s hs hsb => ?_, fun f hf =>
    killedAdjoint_congr_drift hA hU hθ hb hb1 hb' hb1' h hf⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (killedGreen_ne_top hS hU hθ hb hb1 hs hsb x)
    (killedGreen_ne_top hS hU hθ hb' hb1' hs hsb x)]
  have h1 := congrFun (killedSol_congr_drift (η := η) hS hU hθ hb hb1 hb' hb1' h
    (memLp_indicator_one hs hsb U)) x
  rwa [killedSol_indicator hs, killedSol_indicator hs] at h1

end PlanarDrift
