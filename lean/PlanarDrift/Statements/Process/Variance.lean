module

public import PlanarDrift.Statements.Flow.Variance
public import PlanarDrift.Statements.Process.Particle

/-! Proposition 7.14, §§7.9–7.10, for the particle and a random drift on any probability
space. The hypothesis "`𝒮(R)` holds for every `R ≥ 1`" is `0 < η ≤ η₀`, as in Theorems A and B, and
`ahom` is the number of these theorems. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

universe u

/-- `M` is the mean square of the mean displacement, the expectation in (7.35), §7.10:
`M = 𝔼 ∫_{[0,1)²} |𝐄ˣ[X_{T_r}] - x|² dx`. Here `K (ω, x)` is the law of the particle which starts at
`x` in the drift `b ω`, and `𝐄ˣ[X_{T_r}]` is `timeAverage` of the identity. The position is
integrable, so this is the expectation. -/
def IsMeanSquare {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (K : Kernel (Ω × Plane) Path) (r M : ℝ) : Prop :=
  (∀ ω x, Integrable position (pathTimeLaw (K (ω, x)) r)) ∧ 0 ≤ M ∧
    ∫⁻ ω, (∫⁻ x in unitCell, ‖timeAverage (K (ω, x)) r (fun y => y) - x‖ₑ ^ 2) ∂P =
      ENNReal.ofReal M

/-- `V` is the mean variance of the position, the expectation in (7.36), §7.10:
`V = 𝔼 ∫_{[0,1)²} 𝐄ˣ[|X_{T_r} - 𝐄ˣ[X_{T_r}]|²] dx`. -/
def IsMeanVariance {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (K : Kernel (Ω × Plane) Path) (r V : ℝ) : Prop :=
  0 ≤ V ∧
    ∫⁻ ω, (∫⁻ x in unitCell, ∫⁻ q, ‖position q - timeAverage (K (ω, x)) r (fun y => y)‖ₑ ^ 2
      ∂(pathTimeLaw (K (ω, x)) r)) ∂P = ENNReal.ofReal V

/-- (7.35) and (7.36) for the particle and one `η`, with the diffusivity `ahom`. The
particle exists and is unique (`FlowsTo`), so `K` is the kernel of `FlowsTo`. -/
def SpreadsTo {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (b : Ω → Plane → Plane)
    (Q η C ahom : ℝ) : Prop :=
  ∀ K : Kernel (Ω × Plane) Path, (∀ ω x, IsParticle η (b ω) x (K (ω, x))) →
    ∀ r : ℝ, 1 ≤ r → idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r ^ (-(1 / 16) : ℝ) ≤ r →
      ∃ M V : ℝ, IsMeanSquare P K r M ∧ IsMeanVariance P K r V ∧
        |M - 2 * ahom * idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r * r ^ 2| ≤
          C * idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r ^ (11 / 10 : ℝ) * r ^ 2 ∧
        |V - 4 * r ^ 2 * ahom * (1 + 3 / 2 * idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r)| ≤
          C * idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r ^ (11 / 10 : ℝ) * r ^ 2

/-- The mean square and the variance of the particle are the numbers of the law of `b` on the space
of drifts.

Proof: as `Process.Running.proof_of`, `Proofs/Process/Particle/Running.lean`: by
`Process.ResolventFormula` (with `f` the identity) both sides are the same integrals of the
resolvent, which depends on the class of the field only, and `Drift.Law` transfers the integrals.
Finiteness: `Flow.SquareObservables.Stmt`, `Flow.VarianceSplit.Stmt`; integrability:
`FlowUnits.memLp_id`. -/
def Process.Displacement.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q η r : ℝ) (K : Kernel (Ω × Plane) Path), IsRandomDrift P b Q →
    0 < η → 0 < r → (∀ ω x, IsParticle η (b ω) x (K (ω, x))) →
    IsMeanSquare P K r (meanSquare (driftLaw P b) η r) ∧
    IsMeanVariance P K r (meanVariance (driftLaw P b) η r)

/-- **Proposition 7.14**, §7.10, for the particle, together with Theorem B, so that
`ahom` is the number of Theorems A and B. `η₀`, `ahom` and `C` depend on the law of the drift only.

Assembly from `Flow.Variance.Stmt`, `Process.Displacement.Stmt`, `Drift.Limit` (which gives `𝒮(R)`
for every `R`) and `TheoremB`. -/
def MeanDisplacement.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q : ℝ), IsRandomDrift P b Q →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ ahom : ℝ → ℝ, HomogenizesTo P b η₀ ahom ∧
      ∃ C : ℝ, ∀ η ∈ Ioc 0 η₀, FlowsTo P b Q η C (ahom η) ∧ SpreadsTo P b Q η C (ahom η)

end PlanarDrift
