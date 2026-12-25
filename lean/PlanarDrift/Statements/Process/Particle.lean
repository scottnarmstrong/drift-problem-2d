module

public import PlanarDrift.Defs.Running
public import PlanarDrift.Statements.Main
public import PlanarDrift.Statements.Process.Semigroup

/-! The particle, third part: existence, uniqueness, (1.8), and the running quantities of
Theorem B (`u.model.particle.unique`, `u.model.particle.exist`, `u.model.particle.running`;
§1.1, §1.4). `IsParticle` is the martingale problem, `Defs/Particle.lean`.

The proof of Theorem B in the paper (§4.6) and all earlier parts use the resolvents only
(design D2). The statements of this file translate the result into the statement of Theorem B. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PlanarDrift

universe u

/-- The law of `X_{T_r}` for a solution of the martingale problem which starts at `x` is
`δ_x(1+r²𝓛)⁻¹` in the sense of test functions. Proof: the expectation of the martingale at the time
`t` is `φ(x)`; multiply by `r⁻² exp(-t/r²)` and integrate. -/
def Process.ParticleResolventLaw.Stmt : Prop :=
  ∀ (η r : ℝ) (β : Plane → Plane) (x : Plane) (Px : Measure Path), 0 < r → Measurable β →
    (∀ y, ‖β y‖ ≤ 1) → IsParticle η β x Px →
    IsResolventLaw η r β (Measure.dirac x) ((pathTimeLaw Px r).map position)

/-- `u.model.particle.unique`, first part: the martingale problem for a bounded Borel drift has at
most one solution for every starting point. Proof: for `A` in the σ-algebra at the time `s` let `ν`
be the measure `𝐏(A, X_s ∈ ·)` and `μ_r` the average of `𝐏(A, X_{s+t} ∈ ·)` over the exponential
time `t`. By the martingale property `μ_r = ν(1+r²𝓛)⁻¹`, so `Process.ResolventLawUnique` determines
it from `ν`, for all `r`, and `Bg.LaplaceUnique` determines `𝐏(A, X_{s+t} ∈ ·)` from `ν`, for all
`t`. By induction the laws of `(X_{t₁},…,X_{t_n})` are determined, and these events generate the
σ-algebra of the paths. -/
def Process.ParticleUnique.Stmt : Prop :=
  ∀ (η : ℝ) (β : Plane → Plane) (x : Plane) (Px Px' : Measure Path), 0 < η → Measurable β →
    (∀ y, ‖β y‖ ≤ 1) → IsParticle η β x Px → IsParticle η β x Px' → Px = Px'

/-- `u.model.particle.unique`, second part, (1.8), §1.4: for every solution of the
martingale problem the law of `X_{T_r}` is the measure `(1+r²𝓛)⁻¹(x, dy)`. As an identity of
measures it holds for all functions which are nonnegative or integrable, in particular for the
unbounded function in (1.9). The second clause is the form of (1.8) with a field,
used in (1.10). -/
def Process.ResolventFormula.Stmt : Prop :=
  ∀ (η r : ℝ) (β : Plane → Plane) (x : Plane) (Px : Measure Path), 0 < η → 0 < r → Measurable β →
    (∀ y, ‖β y‖ ≤ 1) → IsParticle η β x Px →
    (pathTimeLaw Px r).map position = resolventLaw η β r x ∧
    ∀ f : Plane → Plane, Measurable f → timeAverage Px r f = resolventMean η β r f x

/-- `u.model.particle.exist` and `u.model.particle.unique`, §1.1 and §1.4, as they are used in
Theorem B (`FlowsTo`): for every jointly measurable field `b` with `|b| ≤ 1` there is one kernel
which gives, for every realization and every starting point, the only solution of the martingale
problem. No property of the law of `b` is needed, and `Ω` carries no measure. -/
def Process.ParticleKernel.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (b : Ω → Plane → Plane) (η : ℝ),
    Measurable (Function.uncurry b) → (∀ ω x, ‖b ω x‖ ≤ 1) → 0 < η →
    ∃ K : Kernel (Ω × Plane) Path, ∀ ω x, IsParticle η (b ω) x (K (ω, x)) ∧
      ∀ Px, IsParticle η (b ω) x Px → Px = K (ω, x)

/-- `u.model.particle.running`, §1.4: the running diffusivity and the running strength of the
particle exist, for every length `r > 0`, and they are the numbers `runningDiffusivity`,
`runningStrength` of `Defs/Running.lean` for the law of `b` on the space of drifts. Proof: by
`Process.ResolventFormula` both sides are the same integrals of the resolvent; by
`u.model.transfer` they may be computed on the space of drifts, since `resolventLaw` depends only
on the class of the field; there the second moment is finite, the covariance decays, and the matrix
is a multiple of the identity (`x.model.running`). -/
def Process.Running.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q η r : ℝ) (K : Kernel (Ω × Plane) Path), IsRandomDrift P b Q →
    0 < η → 0 < r → (∀ ω x, IsParticle η (b ω) x (K (ω, x))) →
    IsRunningDiffusivity P K r (runningDiffusivity (driftLaw P b) η r) ∧
    IsRunningStrength P b K r (runningStrength (driftLaw P b) η r)

end PlanarDrift
