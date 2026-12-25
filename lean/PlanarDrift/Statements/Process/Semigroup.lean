module

public import PlanarDrift.Statements.Process.Resolvent

/-! The particle, second part: from the transition probabilities to the martingale problem
(`u.model.particle.exist`; §1.1, §1.4).

Since the drift is only measurable, a test function is not in the domain of the generator on
`C₀(ℝ²)`, and the formula of Dynkin does not follow from the theory of Feller semigroups. It
follows here from the equation of the resolvents at all lengths and the uniqueness of the Laplace
transform. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ZeroAtInfty

namespace PlanarDrift

universe u

/-- The formula of Dynkin: `T_t φ(x) = φ(x) + ∫₀ᵗ T_s(-𝓛φ)(x) ds` for every test function `φ`,
where `T` are transition probabilities in the environment `ω` and `-𝓛 φ = Δφ - η b(ω)·∇φ`. The
integrand is bounded and measurable in `s`. -/
def HasGenerator {Ω : Type u} [MeasurableSpace Ω] (η : ℝ) (b : Ω → Plane → Plane)
    (T : Kernel ((Ω × ℝ≥0) × Plane) Plane) : Prop :=
  ∀ φ, IsTest univ φ → ∀ ω x (t : ℝ≥0), ∫ y, φ y ∂(T ((ω, t), x)) =
    φ x + ∫ s in (0 : ℝ)..t, ∫ y, generator η (b ω) φ y ∂(T ((ω, s.toNNReal), x))

/-- If the averages of the transition probabilities over the exponential times are the resolvents,
then the formula of Dynkin holds. Proof: the Laplace transforms of the two sides agree for every `λ
= r⁻²`, by `∫ (φ + r²𝓛φ) dP_r(x,·) = φ(x)`; both sides are continuous in `t`, and
`Bg.LaplaceUnique` applies. -/
def Process.Dynkin.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (b : Ω → Plane → Plane) (η : ℝ)
    (T : Kernel ((Ω × ℝ≥0) × Plane) Plane),
    Measurable (Function.uncurry b) → (∀ ω x, ‖b ω x‖ ≤ 1) → IsTransitionFamily T →
    (∀ r, 0 < r → ∀ ω x, IsResolventLaw η r (b ω) (Measure.dirac x)
      ((expMeasure (r ^ 2)⁻¹).bind fun t => T ((ω, t.toNNReal), x))) →
    (∀ ω x (f : C₀(Plane, ℝ)), Continuous fun t : ℝ≥0 => ∫ y, f y ∂(T ((ω, t), x))) →
    HasGenerator η b T

/-- Moments of the increments, for all times, in the form needed by `Bg.PathKernel`. The constant
depends on `η` only. Proof: let `ψ₂`, `ψ₄` be smooth, equal to one for `|z| ≥ 2`, with `ψ_k(0) =
0`, `ψ_k(z) ≥ min(|z|,1)^k`, `|𝓛ψ₂| ≤ C` and `|𝓛ψ₄| ≤ Cψ₂`. The formula of Dynkin for `1 - ψ_k(· -
x)` gives `T_tψ₂ ≤ Ct` and then `T_tψ₄ ≤ C∫₀ᵗT_sψ₂ ds ≤ Ct²`. -/
def Process.Moments.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (b : Ω → Plane → Plane) (η : ℝ)
    (T : Kernel ((Ω × ℝ≥0) × Plane) Plane),
    Measurable (Function.uncurry b) → (∀ ω x, ‖b ω x‖ ≤ 1) → IsTransitionFamily T →
    HasGenerator η b T → ∃ M : ℝ≥0, ∀ ω (h : ℝ≥0) (x : Plane),
      ∫⁻ y, min (edist y x) 1 ^ 4 ∂(T ((ω, h), x)) ≤ M * (h : ℝ≥0∞) ^ 2

/-- Laws on continuous paths with the Markov property and the transition probabilities `T` solve
the martingale problem. Proof: for `A` in the σ-algebra at the time `s`, the Markov property and
the formula of Dynkin at the point `X_s` give `𝐄[1_A(φ(X_{s+t}) - φ(X_s) - ∫_s^{s+t} (-𝓛φ)(X_v)dv)]
= 0`. The integral up to the time `t` is measurable for the σ-algebra at the time `t`, because `(v,
X) ↦ (-𝓛φ)(X_{min(v,t)})` is jointly measurable. -/
def Process.MartingaleOfMarkov.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (b : Ω → Plane → Plane) (η : ℝ)
    (T : Kernel ((Ω × ℝ≥0) × Plane) Plane) (P : Kernel (Ω × Plane) Path),
    Measurable (Function.uncurry b) → (∀ ω x, ‖b ω x‖ ≤ 1) → IsTransitionFamily T →
    HasGenerator η b T → IsMarkovKernel P → (∀ ω x, ∀ᵐ X ∂(P (ω, x)), X 0 = x) →
    (∀ ω x (s t : ℝ≥0) (A : Set Path) (B : Set Plane), MeasurableSet[pathFiltration s] A →
      MeasurableSet B →
      P (ω, x) (A ∩ {X | X (s + t) ∈ B}) = ∫⁻ X in A, T ((ω, t), X s) B ∂(P (ω, x))) →
    ∀ ω x, IsParticle η (b ω) x (P (ω, x))

end PlanarDrift
