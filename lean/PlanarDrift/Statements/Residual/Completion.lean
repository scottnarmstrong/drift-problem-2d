module

public import PlanarDrift.Defs.Completion
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Completions of a square and averages over them, §11.2 with §11.4, §11.5 and,
for Section 12, §12.5, §12.5. Nodes `u.CU.goodmeas`, `u.CU.completion`, `u.CU.average`, and the
facts about `Drift.localMean` in `x.CU.local`, `x.s12.localflux`, `u.s12.localmean`.

All four statements concern the one kernel `Drift.condLaw μ U` of a halo `U`. The input is
`Bg.CondLaw`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `u.CU.goodmeas`, §11.2 (the paper is silent, §1.8). The event `𝒢(□)` is a measurable set of
drifts, and the event that `□` is locally good is determined by the drift in the halo.

Proof. For a fixed length, `ρ_s(y)`, `k_s(y)` and `𝐞_s(y)` are continuous in the drift and in `y`,
with bounds that do not depend on the drift. The Hölder norm is a supremum over a countable dense
set, the norms of `L⁴` are integrals, and the form of the coarse-grained matrix is an infimum of
continuous functions of the drift, continuous in `(p, q)` (`u.GAUGE.measurable`). For the second
part, `b ↦ κ (cut U b) 𝒢` is a measurable function of `cut U b`. -/
def Residual.GoodMeasurable.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η P δ s : ℝ) (N : ℕ) (x : Plane),
    0 < η → 0 < s → MeasurableSet (goodHalo μ Q η P N δ s x) ∧
      MeasurableSet[Drift.sigma (halo N s x)] {b | IsLocallyGood μ Q η P N δ s x b}

/-- `u.CU.completion`, §11.2. (i) For almost every drift `b`, the
conditional law given the drift in `U` is carried by the drifts which are equal to `b` in `U`. (ii)
Hence, almost surely, a locally good square has a completion, since the conditional probability of
`𝒢(□)` is positive. For countably many squares there is one null set.

Proof. (i) is the first clause of `Bg.CondLaw` for `Y = cut U`; `cut U d = cut U b` means that `d =
b` almost everywhere in `U`. (ii) No measurability of `𝒢` is needed: a set which contains no drift
equal to `b` in `U` is a null set of the kernel. -/
def Residual.CompletionExists.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ],
    (∀ U : Set Plane, MeasurableSet U →
      ∀ᵐ b ∂μ, ∀ᵐ d ∂Drift.condLaw μ U (Drift.cut U b), Drift.AgreeOn U b d) ∧
    ∀ (Q η P δ s : ℝ) (N : ℕ) (x : Plane), coupling η Q s ^ 2 < 1 →
      ∀ᵐ b ∂μ, IsLocallyGood μ Q η P N δ s x b → ∃ d, IsCompletion μ Q η P N δ s x b d

/-- `u.CU.average`, §11.4, §11.5 and §12.5: a bound for every completion passes to the
conditional expectation. Let `κ_b` be the conditional law given the drift in `U`. If `Φ` is a
number, which may depend on the whole drift `b`, and `|Φ - F d| ≤ ε` for every `d ∈ 𝒢` with `d = b`
in `U`, then `|κ_b(𝒢) Φ - 𝔼[1_𝒢 F | 𝐛|_U]| ≤ ε κ_b(𝒢)`.

The null set does not depend on `𝒢`, `F`, `Φ`, `ε`. It is the one of `Residual.CompletionExists`, so
the proof works for each `b` for which `κ_b` is carried by the drifts equal to `b` in `U`. No
measurable choice of a completion is made. -/
def Residual.CompletionAverage.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (U : Set Plane) (b : Drift),
    (∀ᵐ d ∂Drift.condLaw μ U (Drift.cut U b), Drift.AgreeOn U b d) →
    ∀ (G : Set Drift) (F : Drift → ℝ) (Φ ε : ℝ), MeasurableSet G → Measurable F →
      (∀ d ∈ G, Drift.AgreeOn U b d → |Φ - F d| ≤ ε) →
      |(Drift.condLaw μ U (Drift.cut U b)).real G * Φ - Drift.localMean μ U G F b| ≤
        ε * (Drift.condLaw μ U (Drift.cut U b)).real G

/-- The local quantities `𝔼[1_𝒢 F | 𝐛|_U]` (`x.CU.local`, §11.4; `u.s12.localmean`, §12.6; §12.5).
(i) They are determined by the drift in `U`. (ii) They are measurable jointly in the drift and a
parameter, for example the point of the plane. (iii) Bounds of `F` on `𝒢` pass to them, for every
drift. (iv) They are the conditional expectations, and the mean of `𝔼[1_𝒢 F | 𝐛|_U]` is that of `1_𝒢
F`. (v) The same for the conditional probability. `E` is `ℝ`, the plane or a space of matrices.

Proof. (i), (ii): integrals of jointly measurable functions against a kernel (`measurable_local`).
(iv): `Bg.CondLaw`, for each coordinate, or `condExp_ae_eq_integral_condDistrib_id`. -/
def Residual.LocalMean.Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure Drift) [IsProbabilityMeasure μ] (U : Set Plane) (G : Set Drift),
    MeasurableSet U → MeasurableSet G →
    (∀ F : Drift → E, Measurable F → Measurable[Drift.sigma U] (Drift.localMean μ U G F)) ∧
    (∀ (Z : Type) [MeasurableSpace Z] (F : Drift → Z → E), Measurable (Function.uncurry F) →
      Measurable fun q : Drift × Z => Drift.localMean μ U G (fun d => F d q.2) q.1) ∧
    (∀ (F : Drift → E) (B : ℝ), 0 ≤ B → (∀ d ∈ G, ‖F d‖ ≤ B) →
      ∀ b, ‖Drift.localMean μ U G F b‖ ≤ B) ∧
    (∀ F : Drift → E, Measurable F → IntegrableOn F G μ →
      Integrable (Drift.localMean μ U G F) μ ∧
      Drift.localMean μ U G F =ᵐ[μ] μ[G.indicator F | Drift.sigma U] ∧
      ∫ b, Drift.localMean μ U G F b ∂μ = ∫ b in G, F b ∂μ) ∧
    ∫⁻ b, Drift.condLaw μ U (Drift.cut U b) G ∂μ = μ G

end PlanarDrift
