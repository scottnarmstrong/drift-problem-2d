module

public import PlanarDrift.Defs.FlowChain

/-! Subsection 7.2, the local corrections (`u.s7.local`, `u.s7.measurable`, Definition 7.4,
`u.s7.corrections`, `x.s7.meanop`; §7.2). Notation: `Defs/FlowChain.lean`. The later
statements of the section use the corrections only through `IsCorrection`, except for the
comparison, which also needs `Flow.Corrections.Stmt` (iii). -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- Definition 7.4, `u.s7.local`, `u.s7.measurable` and `u.s7.corrections`, §7.2. For
every strength `a ≥ 0`, `σ ∈ [1/2, 2]`, odd `ℓ ≥ 3` and every bound `A ≥ 0` there is a family of
corrections `D b` such that (i) all properties of `IsCorrection` hold; (ii) `D b` is either zero or
the operator `h ↦ ω(𝖯^U - 𝖧^U)(h - ⨍_U h)`, `U = U_0`; and (iii) it is the latter if all cells of
`U_0` are `δ`-good and `ℓ^C δ ≤ min 1 A`, by (7.7). The universal constant `C` is larger
than the exponent in l.FL.patch.

In the paper the alternative is whether (7.7) holds, that is, whether the norm of the
operator is at most `ℓ^C ε`; here the bound is `A`.

Proof. Let `E b` be the operator in (ii). It exists for every `b`, since `𝖯^U` maps `L²(U)` into
`H¹₀(U)` (`Killed.Kernel.Stmt`, `Killed.Solves.Stmt`), with `Flow.SpaceMaps.Stmt` for `ω`. The map
`E` is continuous in the operator norm: `Killed.Continuous.Stmt` for a fixed function,
`Flow.SpaceFinite.Stmt` and `Bg.OperatorContinuity.Stmt`. Then `D` is `E` times the indicator
function of `{‖E b‖ ≤ A}`, and `Bg.OperatorCut.Stmt` applies. Local: `Killed.Local.Stmt`.
Symmetries: `Killed.Affine.Stmt`, `Flow.SpaceMaps.Stmt` (iv) and `IsWindow.symm`; the norm of `E`
does not change, so the cut-off is invariant. (iii): `Flow.Patch.Stmt`, and the difference of `h`
and its mean is at most `C ℓ` times the distance of `h` from the constants. -/
def Flow.Corrections.Stmt : Prop :=
  ∃ C : ℕ, ∀ (ω : Plane → ℝ), IsWindow ω → ∃ B : ℝ, ∀ (a σ A : ℝ) (ℓ : ℕ), 0 ≤ a →
    σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ A → Odd ℓ → 3 ≤ ℓ →
    ∃ D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace, IsCorrection ℓ A D ∧
      (∀ b, D b = 0 ∨ ∀ h, (D b h).fn =ᵐ[volume] localDifference ω ℓ a σ b h.fn) ∧
      ∀ (b : Drift) (δ : ℝ), 0 ≤ δ → (ℓ : ℝ) ^ C * δ ≤ 1 → B * (ℓ : ℝ) ^ C * δ ≤ A →
        IsGoodCells a b σ δ 0 ℓ → ∀ h, (D b h).fn =ᵐ[volume] localDifference ω ℓ a σ b h.fn

/-- `x.s7.meanop`, `u.s7.corrections`, §7.2: the consequences for the law. (i) The mean `T =
𝔼[𝖣_0]` is a Bochner integral, and it has the properties of `IsMeanCorrection`. (ii) The
corrections `𝖣_z` and the centred ones `𝖣'_z` are strongly measurable, at most `A` and `2A`, and
vanish on constants; `𝔼[𝖣'_z] = 0`. (iii) They are stationary: the law of the family does not
change under a shift of `b`. (iv) For two sets of points at a distance larger than `ℓ` in the
maximum norm, `𝖣_z` depends on the drift in open sets which have distance at least one; so the
restrictions of the family are independent.

Proof: `Bg.OperatorCut.Stmt`, the invariance of `μ` under `Drift.shift` and `Drift.conj`, with
`IsCorrection.symm`, and (P2) with `IsCorrection.local_eq`. For (iv): the squares `U_z` and
`U_{z'}` are open of side `ℓ`, and `|z-z'|_∞ ≥ ℓ+1` for integers. -/
def Flow.MeanCorrection.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ (ℓ : ℕ) (A : ℝ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace), 1 ≤ ℓ → IsCorrection ℓ A D →
    (Integrable D μ ∧ IsMeanCorrection ℓ A (∫ b, D b ∂μ)) ∧
    (∀ z, StronglyMeasurable (fun b => correctionAt D b z) ∧
      Integrable (fun b => correctionAt D b z) μ ∧
      (∀ b, ‖correctionAt D b z‖ ≤ A ∧ ‖centredAt μ D b z‖ ≤ 2 * A ∧
        correctionAt D b z (LocalSpace.one ℓ) = 0 ∧ centredAt μ D b z (LocalSpace.one ℓ) = 0) ∧
      ∫ b, centredAt μ D b z ∂μ = 0) ∧
    (∀ x : Fin 2 → ℤ, μ.map (Drift.shift (latticePoint x)) = μ ∧
      ∀ᵐ b ∂μ, ∀ z, correctionAt D (Drift.shift (latticePoint x) b) z = correctionAt D b (z + x)) ∧
    ∀ I J : Set (Fin 2 → ℤ), (∀ x ∈ I, ∀ y ∈ J, (ℓ : ℝ) < ‖x - y‖) → ∃ U V : Set Plane,
      IsOpen U ∧ IsOpen V ∧ ProbabilityTheory.Indep (Drift.sigma U) (Drift.sigma V) μ ∧
      (∀ z ∈ I, ∀ b, correctionAt D (Drift.cut U b) z = correctionAt D b z) ∧
      ∀ z ∈ J, ∀ b, correctionAt D (Drift.cut V b) z = correctionAt D b z

end PlanarDrift
