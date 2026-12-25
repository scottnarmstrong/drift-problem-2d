module

public import PlanarDrift.Defs.Particle
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Background, nodes `b.c0resolvent` and `b.pathkernel`: from resolvents to transition
probabilities, and from these to laws on continuous paths. They are used for the existence of the
particle (§1.1, §1.4). Nothing here concerns the equation.

All kernels depend measurably on a parameter `ϑ`, which will be the point `ω` of the probability
space: Theorem B is a statement on one kernel `(ω, x) ↦ 𝐏^x` (`FlowsTo`). The universe of the
parameter is that of Theorem B. The library MarkovProcess, which only proofs may use, has both
constructions, the second one with a parameter (`Parameterized/`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace PlanarDrift

universe u

/-- `T ((ϑ, t), x)` is the law at the time `t` of a Markov process in the plane which starts at
`x`: transition probabilities with the identity of Chapman and Kolmogorov, for each parameter `ϑ`.
-/
structure IsTransitionFamily {Θ : Type u} [MeasurableSpace Θ]
    (T : Kernel ((Θ × ℝ≥0) × Plane) Plane) : Prop where
  isMarkovKernel : IsMarkovKernel T
  zero : ∀ ϑ x, T ((ϑ, 0), x) = Measure.dirac x
  add : ∀ ϑ s t x, T ((ϑ, s + t), x) = (T ((ϑ, s), x)).bind fun y => T ((ϑ, t), y)

/-- `R r (ϑ, x)` is the law of the process at an independent exponential time with mean `r²`, that
is, `R r = r⁻² ∫ exp(-t/r²) T_t dt`, for every `r > 0`. -/
def IsLaplaceOf {Θ : Type u} [MeasurableSpace Θ] (R : ℝ → Kernel (Θ × Plane) Plane)
    (T : Kernel ((Θ × ℝ≥0) × Plane) Plane) : Prop :=
  ∀ r, 0 < r → ∀ ϑ x,
    R r (ϑ, x) = (expMeasure (r ^ 2)⁻¹).bind fun t => T ((ϑ, t.toNNReal), x)

/-- The kernel `κ` maps `C₀(ℝ²)` into itself. -/
def MapsC0 (κ : Plane → Measure Plane) : Prop :=
  ∀ f : C₀(Plane, ℝ), Continuous (fun x => ∫ y, f y ∂(κ x)) ∧
    Tendsto (fun x => ∫ y, f y ∂(κ x)) (cocompact Plane) (𝓝 0)

/-- `b.c0resolvent`, the theorems of Hille–Yosida and Riesz. Let `R r`, `r > 0`, be Markov kernels
which satisfy the resolvent equation `R_r = (s/r)² R_s + (1-(s/r)²) R_s R_r` for `s ≤ r`; in the
notation `R_r = (1+r²𝓛)⁻¹` this is §7.3 in the first step. Let them map `C₀(ℝ²)` into itself, and
`R_r f → f` uniformly as `r → 0`. Then they are the Laplace transform of transition probabilities,
which are continuous in time on `C₀(ℝ²)`. Proof: MarkovProcess, `Kernel/PositiveC0Resolvent.lean`
(the semigroup and its kernels), `Kernel/ConservativeResolvent.lean` (mass one), and for the
measurability in `(ϑ,t,x)` the approximation of Yosida, which is a power series in the resolvents
`R_{1/√n}`. The commutation of the resolvents follows from the equation, by a geometric series. -/
def Bg.C0Resolvent.Stmt : Prop :=
  ∀ (Θ : Type u) [MeasurableSpace Θ] (R : ℝ → Kernel (Θ × Plane) Plane),
    (∀ r, 0 < r → IsMarkovKernel (R r)) →
    (∀ r s, 0 < s → s ≤ r → ∀ ϑ x, R r (ϑ, x) = ENNReal.ofReal (s ^ 2 / r ^ 2) • R s (ϑ, x) +
      ENNReal.ofReal (1 - s ^ 2 / r ^ 2) • (R s (ϑ, x)).bind fun y => R r (ϑ, y)) →
    (∀ r, 0 < r → ∀ ϑ, MapsC0 fun x => R r (ϑ, x)) →
    (∀ ϑ (f : C₀(Plane, ℝ)),
      TendstoUniformly (fun r x => ∫ y, f y ∂(R r (ϑ, x))) f (𝓝[>] 0)) →
    ∃ T : Kernel ((Θ × ℝ≥0) × Plane) Plane, IsTransitionFamily T ∧ IsLaplaceOf R T ∧
      (∀ ϑ t, MapsC0 fun x => T ((ϑ, t), x)) ∧
      ∀ ϑ x (f : C₀(Plane, ℝ)), Continuous fun t : ℝ≥0 => ∫ y, f y ∂(T ((ϑ, t), x))

/-- `b.pathkernel`, Kolmogorov's construction. Transition probabilities which map `C₀(ℝ²)` into
itself, with `𝐄 min(|X_h - x|, 1)⁴ ≤ M h²` for all `h` and `x`, come from laws `P (ϑ, x)` on
continuous paths, with the starting point `x` and the Markov property at every time `s`. With `s =
0` the last clause gives the law of the position at the time `t`. Proof:
`Parameterized/ContinuousProcess.lean` and `ContinuousProcessProperties.lean` of MarkovProcess
(`continuousProcess_restrict_map_shift`), applied to the plane with the metric `min(|y-x|, 1)`,
which has the same topology and the same continuous paths; in the Euclidean metric the bound fails
for large `h`, where `𝐄|X_h - x|⁴` grows like `h⁴`. The library asks for a Feller semigroup, that
is, also for continuity in time in the norm of `C₀(ℝ²)`; this follows from the bound of the
moments, which is uniform in `x`. Other proof: port of an earlier project, there without a
parameter. -/
def Bg.PathKernel.Stmt : Prop :=
  ∀ (Θ : Type u) [MeasurableSpace Θ] (T : Kernel ((Θ × ℝ≥0) × Plane) Plane),
    IsTransitionFamily T → (∀ ϑ t, MapsC0 fun x => T ((ϑ, t), x)) →
    (∀ ϑ, ∃ M : ℝ≥0, ∀ (h : ℝ≥0) (x : Plane),
      ∫⁻ y, min (edist y x) 1 ^ 4 ∂(T ((ϑ, h), x)) ≤ M * (h : ℝ≥0∞) ^ 2) →
    ∃ P : Kernel (Θ × Plane) Path, IsMarkovKernel P ∧ (∀ ϑ x, ∀ᵐ ω ∂(P (ϑ, x)), ω 0 = x) ∧
      ∀ ϑ x (s t : ℝ≥0) (A : Set Path) (B : Set Plane), MeasurableSet[pathFiltration s] A →
        MeasurableSet B →
        P (ϑ, x) (A ∩ {ω | ω (s + t) ∈ B}) = ∫⁻ ω in A, T ((ϑ, t), ω s) B ∂(P (ϑ, x))

end PlanarDrift
