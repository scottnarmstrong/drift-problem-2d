module

public import PlanarDrift.Defs.Particle
public import PlanarDrift.Defs.Resolvent
public import PlanarDrift.Statements.Bg.ProbSemigroup

/-! The particle, first part: the resolvent of a bounded Borel drift, characterized by test
functions (`u.model.particle.unique`, `u.model.particle.exist`; §1.1, §1.4).

The paper identifies `𝐄ˣ[f(X_{T_r})]` with `(1+r²𝓛)⁻¹f(x)` without a reference. The bridge between
the two is the identity `∫ (φ + r²𝓛φ) dμ = φ(x)` for all
test functions `φ`: the law `μ` of `X_{T_r}` satisfies it by the martingale problem, the measure
`resolventLaw η β r x` of `Defs/Resolvent.lean` satisfies it by the equation, and it has only one
solution. No stochastic integral is used, and no estimate for the time which the particle spends in
small sets.

The steps, with the assembly in `Statements/Process/Assembly.lean`: resolvent (`ResolventLaw`,
`ResolventLawMeasurable`, part Model) → uniqueness (`ResolventLawUnique`) → resolvent equation and
action on `C₀` (`ResolventC0`) → transition probabilities (`TransitionFamily`, from
`Bg.C0Resolvent`) → generator and moments (`Dynkin`, `Moments`) → paths (`Bg.PathKernel`) →
martingale problem (`MartingaleOfMarkov`) → `ParticleKernel`; and `ParticleUnique`,
`ResolventFormula`, `Running`.

Integrability: `generator η β φ` is bounded and measurable with compact support for a test function
`φ` and a bounded Borel field `β`, and all measures here are finite. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace PlanarDrift

universe u

/-- `μ = ν (1+r²𝓛)⁻¹`, tested: `μ` is a finite measure with `∫ (φ + r²𝓛φ) dμ = ∫ φ dν` for every
test function `φ`; here `-𝓛 φ = generator η β φ`. If `ν` is the law of the starting point, then `μ`
is the law of `X_{T_r}`. The paper has `ν = δ_x`; other `ν` are needed for the uniqueness of the
law of the whole path. -/
structure IsResolventLaw (η r : ℝ) (β : Plane → Plane) (ν μ : Measure Plane) : Prop where
  isFiniteMeasure : IsFiniteMeasure μ
  eq : ∀ φ, IsTest univ φ → ∫ y, (φ y - r ^ 2 * generator η β φ y) ∂μ = ∫ y, φ y ∂ν

/-- What the particle needs from the resolvent of part Model, for one bounded Borel drift
(`x.model.res.kernel`, `u.model.res.all`, `u.model.res.decay`; §1.4): `resolventLaw η β r x` is
a probability measure, measurable in `x`, it inverts `1+r²𝓛` on test functions, and it maps
`C₀(ℝ²)` to continuous functions. Proof: at the base length `∑ₙ A(-ηβ·∇A)ⁿ(1+r²𝓛)φ = φ` for the
Born series, since `A(θ-Δ)φ = φ`; for the other lengths the series of §7.3. The values of `β` on a
null set play no role, because the measure has a density. -/
def Process.ResolventLaw.Stmt : Prop :=
  ∀ (η r : ℝ) (β : Plane → Plane), 0 < η → 0 < r → Measurable β → (∀ x, ‖β x‖ ≤ 1) →
    Measurable (resolventLaw η β r) ∧
    (∀ x, IsProbabilityMeasure (resolventLaw η β r x) ∧
      IsResolventLaw η r β (Measure.dirac x) (resolventLaw η β r x)) ∧
    ∀ f : C₀(Plane, ℝ), Continuous fun x => ∫ y, f y ∂(resolventLaw η β r x)

/-- The resolvent is measurable in the realization and the starting point
(`u.model.particle.running`, rule M). `Ω` is any measurable space and `b` a jointly measurable
field. Proof: the kernel is made from `b` by series and integrals, which are jointly measurable. -/
def Process.ResolventLawMeasurable.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (b : Ω → Plane → Plane) (η r : ℝ),
    Measurable (Function.uncurry b) → (∀ ω x, ‖b ω x‖ ≤ 1) → 0 < η → 0 < r →
    Measurable fun q : Ω × Plane => resolventLaw η (b q.1) r q.2

/-- Uniqueness of `ν(1+r²𝓛)⁻¹` among all finite measures, for every `r > 0`; the core of
`u.model.particle.unique`. Proof. Let `λ = r⁻²`. (1) If `λ` is large, let `G_λ = (λ-Δ)⁻¹`. With
test functions `χ_n G_λ g → G_λ g` one finds `μ(g) = ν(λG_λ g) - μ(ηβ·∇G_λ g)` for test functions
`g`, also for finite signed measures. Both sides are measures in `g`, and `sup |ηβ·∇G_λ g| ≤
Cηλ^{-1/2} sup |g|`, so that the difference of two solutions is zero. (2) If `λ` is small, take `Λ`
large and let `R_Λ` be the resolvent of `ResolventLaw`. For a solution `μ` at `λ` the signed
measure `(Λ/λ)μ - (Λ/λ-1)μR_Λ` is a solution at `Λ`, hence it is `νR_Λ` by (1). So the difference
`D` of two solutions satisfies `D = (1-λ/Λ) D R_Λ`, and `D = 0`. -/
def Process.ResolventLawUnique.Stmt : Prop :=
  ∀ (η r : ℝ) (β : Plane → Plane) (ν μ μ' : Measure Plane), 0 < η → 0 < r → Measurable β →
    (∀ x, ‖β x‖ ≤ 1) → IsFiniteMeasure ν → IsResolventLaw η r β ν μ → IsResolventLaw η r β ν μ' →
    μ = μ'

/-- The resolvents satisfy the hypotheses of `Bg.C0Resolvent`. (i) The resolvent equation, §7.3:
both sides are `δ_x(1+r²𝓛)⁻¹`. (ii), (iii) They map `C₀(ℝ²)` to functions which vanish at infinity,
and `P_r f → f` uniformly as `r → 0`: with a cutoff `φ` at the distance `ρ` from `x`, the equation
gives `P_r(x, {|y-x| ≥ 2ρ}) ≤ C r²(ρ⁻² + ηρ⁻¹)`, uniformly in `x`. -/
def Process.ResolventC0.Stmt : Prop :=
  ∀ (η : ℝ) (β : Plane → Plane), 0 < η → Measurable β → (∀ x, ‖β x‖ ≤ 1) →
    (∀ r s, 0 < s → s ≤ r → ∀ x, resolventLaw η β r x =
      ENNReal.ofReal (s ^ 2 / r ^ 2) • resolventLaw η β s x +
        ENNReal.ofReal (1 - s ^ 2 / r ^ 2) • (resolventLaw η β s x).bind (resolventLaw η β r)) ∧
    (∀ r, 0 < r → ∀ f : C₀(Plane, ℝ),
      Tendsto (fun x => ∫ y, f y ∂(resolventLaw η β r x)) (cocompact Plane) (𝓝 0)) ∧
    ∀ f : C₀(Plane, ℝ),
      TendstoUniformly (fun r x => ∫ y, f y ∂(resolventLaw η β r x)) f (𝓝[>] 0)

/-- The transition probabilities of the particle in a random environment
(`u.model.particle.exist`): a family with the identity of Chapman and Kolmogorov, measurable in
`(ω, t, x)`, whose Laplace transform is the resolvent, which maps `C₀(ℝ²)` into itself and is
continuous in time there. It follows from the statements above and `Bg.C0Resolvent` (assembly). -/
def Process.TransitionFamily.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (b : Ω → Plane → Plane) (η : ℝ),
    Measurable (Function.uncurry b) → (∀ ω x, ‖b ω x‖ ≤ 1) → 0 < η →
    ∃ T : Kernel ((Ω × ℝ≥0) × Plane) Plane, IsTransitionFamily T ∧
      (∀ r, 0 < r → ∀ ω x, resolventLaw η (b ω) r x =
        (expMeasure (r ^ 2)⁻¹).bind fun t => T ((ω, t.toNNReal), x)) ∧
      (∀ ω t, MapsC0 fun x => T ((ω, t), x)) ∧
      ∀ ω x (f : C₀(Plane, ℝ)), Continuous fun t : ℝ≥0 => ∫ y, f y ∂(T ((ω, t), x))

end PlanarDrift
