module

public import PlanarDrift.Defs.Gauge
public import PlanarDrift.Defs.Running

/-! Covariances: the running quantities are finite, and Lemma 3.2 "Covariance of the
residual" (Lemma 3.2, `u.model.cov.decay`, `x.model.running`; §1.4, §3.1, §5.2).

`μ` is a law on the space of drifts with (P1)–(P4). The covariances of the values at two points
decay exponentially, because the resolvent at the length `r` sees the drift at the distance `m` only
through a term `C e^{-cm/r}`; here `C` and `c` depend on a bound `A` of `ηr`, so for `r ≫ 1/η` these
bounds are useless and serve only for convergence (§5.2: "the constants may also depend on `r` and
`η`"). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- The field `𝐝(x,y) = 𝐄ˣ[G_r(y - X_{T_r}) b(X_{T_r})]`, §5.2: the drift which the particle
started at `x` meets at the time `T_r`, spread over distances of order `r`. -/
noncomputable def metDrift (η : ℝ) (b : Plane → Plane) (r : ℝ) (x y : Plane) : Plane :=
  ∫ z, smoothing r (y - z) • b z ∂(resolventLaw η b r x)

/-- (5.6), §5.2, with the bounds which permit to integrate covariances, and the
invariance of §5.2. Proof: Fubini with `∫ G_r = 1`, and `Gauge.Duality` for `G_r(y-·)b`; the
measure `resolventLaw η b r x` has a density, so the representative of `b` does not matter;
measurability from `Model.Measurable`; the last clause is `Resolvent.Affine` with `S = 1`, `O = 1`.
-/
def Covariance.Marginals.Stmt : Prop :=
  ∀ η r : ℝ, 0 ≤ η → 0 < r →
    (Measurable fun q : Drift × Plane × Plane => metDrift η q.1 r q.2.1 q.2.2) ∧
    ∃ C : ℝ, ∀ b : Drift,
      (∀ x, ∫⁻ y, ‖metDrift η b r x y‖ₑ ≤ 1 ∧ ∫ y, metDrift η b r x y = resolventMean η b r b x) ∧
      (∀ y, ∫⁻ x, ‖metDrift η b r x y‖ₑ ≤ ENNReal.ofReal C ∧
        η • ∫ x, metDrift η b r x y = residual η b r y) ∧
      ∀ z x y, metDrift η (Drift.shift z b) r x y = metDrift η b r (x + z) (y + z)

/-- `u.model.cov.decay`, (5.8), §5.2, in units of `r`:
`∫∫ |cov[𝐝(x,y), 𝐝(x',y')]| dy dy' ≤ C e^{-c(|x-x'|-1)/r}`. Proof, §5.2, with
the drift cut off to `B_m(x)`, `2m = |x-x'| - 1`, in place of the particle which is stopped there
(difference V3): `Gauge.Local`, `Resolvent.Law`, and (P2). -/
def Covariance.Decay.Stmt : Prop :=
  ∀ A : ℝ, ∃ C c : ℝ, 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ),
    IsDriftLaw μ Q → 0 ≤ η → 0 < r → η * r ≤ A → ∀ (i j : Fin 2) (x x' : Plane),
      ∫⁻ y, ∫⁻ y', ‖cov[fun b : Drift => metDrift η b r x y i,
          fun b : Drift => metDrift η b r x' y' j; μ]‖ₑ ≤
        ENNReal.ofReal (C * Real.exp (-(c * (dist x x' - 1) / r)))

/-- `u.model.cov.decay` for the fields themselves: the covariances of `𝐞_r` and of `P_r b` at two
points are at most `C η² e^{-c(|x-x'|-1)/r}` and `C e^{-c(|x-x'|-1)/r}`. They are continuous
functions of the two points and periodic: the last clause, by (P1). So all integrals of covariances
over `[0,1)² × ℝ²` converge absolutely. Proof: `Drift.CovDecay` with `Gauge.Local` and
`Gauge.Residual`; the last clause by `Resolvent.Affine`, `Gauge.Affine`. -/
def Covariance.Pointwise.Stmt : Prop :=
  ∀ A : ℝ, ∃ C c : ℝ, 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ),
    IsDriftLaw μ Q → 0 ≤ η → 0 < r → η * r ≤ A → ∀ (i j : Fin 2) (x x' : Plane),
      |cov[fun b : Drift => residual η b r x i, fun b : Drift => residual η b r x' j; μ]| ≤
        C * η ^ 2 * Real.exp (-(c * (dist x x' - 1) / r)) ∧
      |cov[fun b : Drift => resolventMean η b r b x i,
          fun b : Drift => resolventMean η b r b x' j; μ]| ≤
        C * Real.exp (-(c * (dist x x' - 1) / r)) ∧
      ∀ k : Fin 2 → ℤ,
        cov[fun b : Drift => residual η b r (x + latticePoint k) i,
            fun b : Drift => residual η b r (x' + latticePoint k) j; μ] =
          cov[fun b : Drift => residual η b r x i, fun b : Drift => residual η b r x' j; μ] ∧
        cov[fun b : Drift => resolventMean η b r b (x + latticePoint k) i,
            fun b : Drift => resolventMean η b r b (x' + latticePoint k) j; μ] =
          cov[fun b : Drift => resolventMean η b r b x i,
            fun b : Drift => resolventMean η b r b x' j; μ]

/-- `x.model.running`, §1.4: the numbers `ā_r`, `Q_r` of `Defs/Running.lean` are those of the
paper. The integral in (1.10) converges absolutely and gives `Q_r` times the identity, by
(P3) and (P1); the integral in (1.9) is finite, and `ā_r > 0`. It holds for every `r > 0`.
Proof: `Covariance.Pointwise`; for the matrix, the symmetries of the square contain the reflections
and the rotation by `π/2`, which map the cell to another cell; `Resolvent.Law` for the second
moment. -/
def Running.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ), IsDriftLaw μ Q → 0 ≤ η → 0 < r →
    CovIntegrable μ (fun b : Drift => resolventMean η b r b) ∧
    (∀ i j, covIntegral μ (fun b : Drift => resolventMean η b r b) i j =
      if i = j then runningStrength μ η r else 0) ∧
    0 < runningDiffusivity μ η r ∧
    ∫⁻ b : Drift, (∫⁻ x in unitCell, ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x)) ∂μ =
      ENNReal.ofReal (4 * r ^ 2 * runningDiffusivity μ η r)

/-- Lemma 3.2, Lemma "Covariance of the residual", §3.1: for every `r > 0` the integral
`∫∫ cov[𝐞_r(y), 𝐞_r(y+z)] dy dz` over `[0,1)² × ℝ²` converges absolutely, and it is `η² Q_r I`.
Assembly: `Covariance.proof_of` in `Proofs/Model/SetupCovariance.lean`. -/
def Covariance.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ), IsDriftLaw μ Q → 0 ≤ η → 0 < r →
    CovIntegrable μ (fun b : Drift => residual η b r) ∧
    ∀ i j, covIntegral μ (fun b : Drift => residual η b r) i j =
      if i = j then η ^ 2 * runningStrength μ η r else 0

end PlanarDrift
