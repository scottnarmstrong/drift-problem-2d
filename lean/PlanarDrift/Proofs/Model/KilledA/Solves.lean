module

public import PlanarDrift.Proofs.Model.KilledA.Assemble

/-! Targets `Killed.Solves` and `Killed.Adjoint`: existence and uniqueness in `H¹₀(U)` for
`(θ+𝓛)u = f` and for `(θ+𝓛*)w = f` with the kernel `killedDensity` (§7.1, §8.3, §10.1). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

open KilledAux

theorem Killed.Solves.proof : Killed.Solves.Stmt := by
  intro U η θ b hUo hθ hb hb1 f hf
  obtain ⟨h1, h2⟩ := isKilled_real (η := η) hb hb1 hUo hθ
  have hs := fun x => integrable_killedGreen_iff h1.meas (h1.ae_ne_top x) f
  obtain ⟨i1, i2, i3, p, i4, i5⟩ := h1.solve h2 hf fun x => (hs x).2
  exact ⟨fun x => (hs x).1.2 (i1 x), i2, i3, p, i4, weakDriftSol_iff.2 i5, fun u' p' hu' he =>
    h2.unique hf hu' i4 (weakDriftSol_iff.1 he) i5⟩

theorem Killed.Adjoint.proof : Killed.Adjoint.Stmt := by
  intro U η θ b hUo hθ hb hb1 f hf
  obtain ⟨h1, h2⟩ := isKilled_real (η := η) hb hb1 hUo hθ
  obtain ⟨i1, i2, i3, p, i4, i5⟩ := h2.solve h1 hf
    (u := killedAdjoint U η b θ f) fun x => rfl
  exact ⟨i1, i2, i3, p, i4, weakAdjointSol_iff.2 i5, fun u' p' hu' he =>
    h1.unique hf hu' i4 (weakAdjointSol_iff.1 he) i5⟩

end PlanarDrift
