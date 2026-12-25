module

public import PlanarDrift.Statements.Model.Gauge
public import PlanarDrift.Defs.Space

/-! The fields as functions of the drift: continuity on the space of drifts, joint measurability,
and compactness of positive solutions (`u.model.cont`, `u.model.compact`, `u.model.sup`,
`u.model.opexp`). It settles the convention of §1.8, "random fields and suprema over solutions are
measurable".

**Continuity.** A sequence of drifts which converges in the space of drifts has a subsequence which
converges almost everywhere, and all fields are bounded by one; so by `Drift.continuous_of_ae` it is
enough to pass to the limit under the integrals of the two series. A function which is continuous in
`(b, x)` is measurable in `(b, x)`.

**Suprema** (`u.model.sup`) need no statement. A supremum of a family of continuous functions with
values in `[0,∞]` is lower semicontinuous, hence Borel (`lowerSemicontinuous_iSup`,
`LowerSemicontinuous.measurable` of Mathlib); this covers Hölder norms, dual norms and solutions
with free boundary data (`Killed.Data`). The coarse-grained form is an infimum of continuous
functions. Suprema over positive solutions are upper semicontinuous by `Model.PositiveCompact`; the
abstract step is proved in `Proofs/Model/SetupSuprema.lean`.

**Operators** (`u.model.opexp`): the strong continuity in `Killed.Continuous`, with the uniform
bound of `Killed.Kernel`, is the hypothesis of `Bg.OperatorContinuity`, and `Bg.OperatorCut` gives
the Bochner integrals. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

universe u

/-- `u.model.cont` in the plane: `ρ_r`, `𝐞_r`, `k_r`, `P_r b` and `P_r f` with its gradient are
continuous in the drift and the point together. In the last clause `f` may depend on the drift; it
is a bounded function, and `f(bₙ) → f(b)` almost everywhere if `bₙ → b` almost everywhere. The cases
are a fixed `f`, and `f = p·b`, which gives `ξ` and `∇ξ` of Section 12.

Proof: for a fixed point the terms of the two series are integrals of products of the values of `b`
against integrable kernels (`Resolvent.Born`), and the sums converge uniformly in `b`. Joint
continuity, since the bounds of `Resolvent.Solves` and the modulus of continuity of the convolutions
with `∇G` do not depend on `b` (`Bg.YukawaModulus`). -/
def Model.Continuous.Stmt : Prop :=
  ∀ η r : ℝ, 0 ≤ η → 0 < r →
    (Continuous fun q : Drift × Plane => density η q.1 r q.2) ∧
    (Continuous fun q : Drift × Plane => residual η q.1 r q.2) ∧
    (Continuous fun q : Drift × Plane => stream η q.1 r q.2) ∧
    (Continuous fun q : Drift × Plane => resolventMean η q.1 r q.1 q.2) ∧
    ∀ (f : Drift → Plane → ℝ) (B : ℝ),
      (∀ b, AEStronglyMeasurable (f b) volume ∧ ∀ᵐ x, |f b x| ≤ B) →
      (∀ (bs : ℕ → Drift) (b : Drift), (∀ᵐ x, Tendsto (fun n => bs n x) atTop (𝓝 (b x))) →
        ∀ᵐ x, Tendsto (fun n => f (bs n) x) atTop (𝓝 (f b x))) →
      (Continuous fun q : Drift × Plane => resolventMean η q.1 r (f q.1) q.2) ∧
      Continuous fun q : Drift × Plane => ∇ (resolventMean η q.1 r (f q.1)) q.2

/-- `u.model.cont` in open sets, for `𝓛` and `𝓛*`: for a fixed `f ∈ L²(U)` the solutions are
continuous in the drift and the point of `U` together, and they are continuous in the drift with
values in `H¹(U)`. Outside `U` they are zero. For boundary values and right sides `∇·g` see
`Killed.Data`. Proof: `Killed.Data` for the last clause; then `Bg.DriftHolder`, whose constants do
not depend on the drift, gives locally uniform convergence. For `U` not bounded, cut off at a large
radius (`Killed.Order`, `Killed.Decay`). -/
def Killed.Continuous.Stmt : Prop :=
  ∀ (U : Set Plane) (η θ : ℝ), IsOpen U → 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U) →
    ∀ f : Plane → ℝ, MemLp f 2 (volume.restrict U) →
    ∀ sol : (Plane → Plane) → Plane → ℝ,
      (sol = fun b => killedSol U η b θ f) ∨ (sol = fun b => killedAdjoint U η b θ f) →
      ContinuousOn (fun q : Drift × Plane => sol q.1 q.2) (univ ×ˢ U) ∧
      ∀ (bs : ℕ → Drift) (b : Drift), Tendsto bs atTop (𝓝 b) →
        ∀ (ps : ℕ → Plane → Plane) (p : Plane → Plane), (∀ n, IsH10 U (sol (bs n)) (ps n)) →
        IsH10 U (sol b) p →
        Tendsto (fun n => eLpNorm (fun x => sol (bs n) x - sol b x) 2 (volume.restrict U) +
          eLpNorm (fun x => ps n x - p x) 2 (volume.restrict U)) atTop (𝓝 0)

/-- `u.model.cont`, rule M, on every measurable space: the kernels of the resolvents are measurable
in the realization and the two points together, for a jointly measurable random field. For the space
of drifts take `Ω = Drift` and `Drift.measurable_value`. Measurability of the laws as functions of
`(ω, x)`, of integrals over the kernels and of the fields of the gauge follows by Tonelli's theorem;
`Process.ResolventLawMeasurable` is a case. Proof: the terms of the series are iterated integrals of
measurable functions; series, suprema and infima are countable. -/
def Model.Measurable.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (b : Ω → Plane → Plane) (η θ : ℝ),
    Measurable (Function.uncurry b) → (∀ ω x, ‖b ω x‖ ≤ 1) →
    (0 < θ → Measurable fun q : Ω × Plane × Plane => greenDensity η (b q.1) θ q.2.1 q.2.2) ∧
    ∀ U : Set Plane, IsOpen U → 0 < θ ∨ (θ = 0 ∧ Bornology.IsBounded U) →
      Measurable fun q : Ω × Plane × Plane => killedDensity U η (b q.1) θ q.2.1 q.2.2

/-- `u.model.compact`, §4.3, §4.4, §9.2, §9.3: positive solutions of
`𝓛* w = 0` in a connected open set `V`, normalized at one point, form a compact family, also if the
drifts vary. If `bₙ → b` almost everywhere in `V`, a subsequence of the solutions converges locally
uniformly in `V` to a positive solution for `b`, and zero flux passes to the limit. With the drifts
shifted, and with functionals which depend on a parameter, this gives `Density.SupMeasurable`.

Proof: `Density.SmallHarnack` (ii) bounds the solutions from above and below on compact sets,
`Bg.DriftHolder` gives a common modulus of continuity, and the inequality of Caccioppoli weak
convergence of the gradients in `L²_loc`; in the equation and in the flux condition the test
functions have gradients with compact support in `V`, and `wₙbₙ → wb` in `L²_loc`. -/
def Model.PositiveCompact.Stmt : Prop :=
  ∀ (η : ℝ) (V : Set Plane) (x₀ : Plane), 0 ≤ η → IsOpen V → IsPreconnected V → x₀ ∈ V →
    ∀ (bs : ℕ → Plane → Plane) (b : Plane → Plane), (∀ n, Measurable (bs n) ∧ ∀ x, ‖bs n x‖ ≤ 1) →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    (∀ᵐ x ∂volume.restrict V, Tendsto (fun n => bs n x) atTop (𝓝 (b x))) →
    ∀ sols : (Plane → Plane) → Set (Plane → ℝ),
      (sols = fun b => posSols η b V) ∨ (sols = fun b => fluxSols η b V) →
      ∀ w : ℕ → Plane → ℝ, (∀ n, w n ∈ sols (bs n) ∧ w n x₀ = 1) →
        ∃ w₀ ∈ sols b, w₀ x₀ = 1 ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
          TendstoLocallyUniformlyOn (fun n => w (k n)) w₀ atTop V

end PlanarDrift
