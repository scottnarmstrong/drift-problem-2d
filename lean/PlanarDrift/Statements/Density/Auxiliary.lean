module

public import PlanarDrift.Defs.Shell

/-! Small facts which Sections 9 and 10 use without a proof or with one line: the functions `ψ_s`
and `φ_s` (§8.5, §9.1), comparable couplings (§9.1), and the two rules for good squares
(§9.1). -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- `x.s8.psi` and `x.s910.Z`, the functions `ψ_s = ringDensity s` and `ā φ_s = ringPotential s`,
§8.5, §9.1, §9.1. (i) `ψ_s` is a smooth probability density, positive only in
`{s/2 < |y| < s}`, even, `ψ_s(x) = s⁻² ψ_1(x/s)`. (ii) The potential is smooth, zero for `|y| ≥ 2s`,
it has the gradient zero for `|y| ≤ s/2`, and `-Δ` of it is `ψ_s - ψ_{2s}`. (iii) The derivatives of
order `i` are at most `C(i) s^{-2-i}` and `C(i) s^{-i}`.

Proof: `ringProfile` is a product of two `expNegInvGlue`. For the potential, `m(t)` vanishes near
zero and for `t ≥ 2s`, and `∇φ(y) = -m(|y|) y/(2π|y|²)`; the divergence of this field is the
derivative of `m` in polar coordinates. Reduce to `s = 1` by scaling. -/
def Density.Ring.Stmt : Prop :=
  (∀ s : ℝ, 0 < s →
    ContDiff ℝ (⊤ : ℕ∞) (ringDensity s) ∧ (∀ y, 0 ≤ ringDensity s y) ∧
    (∀ y, ringDensity s y ≠ 0 → s / 2 < ‖y‖ ∧ ‖y‖ < s) ∧ ∫ y, ringDensity s y = 1 ∧
    (∀ y y', ‖y‖ = ‖y'‖ → ringDensity s y = ringDensity s y') ∧
    (∀ y, ringDensity s y = (s ^ 2)⁻¹ * ringDensity 1 (s⁻¹ • y)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (ringPotential s) ∧ (∀ y, 2 * s ≤ ‖y‖ → ringPotential s y = 0) ∧
    (∀ y, ‖y‖ ≤ s / 2 → ringPotential s y = ringPotential s 0) ∧
    (∀ y, -divergence (∇ (ringPotential s)) y = ringDensity s y - ringDensity (2 * s) y)) ∧
  ∀ i : ℕ, ∃ C : ℝ, ∀ s : ℝ, 0 < s → ∀ y,
    ‖iteratedFDeriv ℝ i (ringDensity s) y‖ ≤ C * (s ^ (2 + i))⁻¹ ∧
    ‖iteratedFDeriv ℝ i (ringPotential s) y‖ ≤ C * (s ^ i)⁻¹

/-- `u.s910.g`, §9.1, §9.3: comparable couplings. (i) The coupling is positive, decreasing,
at most `g_1 = η²Q/(4π)`, and `g_s⁻¹ = g_r⁻¹ - log(r/s)` for `1 ≤ s ≤ r`. (ii) If `g_1` is small
depending on `n` and `P`, and `r/s ≤ g_r^{-n}` or `r/s ≤ g_s^{-n}`, then `g_r ≤ g_s ≤ 2 g_r` and
`g_s^P ≤ 2 g_r^P`. (iii) `1 + log r ≤ g_r⁻¹` if `g_1 ≤ 1`. (iv) `g_1` is small if `η` is small, with
a bound which depends on `Q` only. Proof: the formula for `g_r`, and `g log g⁻¹ → 0`. -/
def Density.Coupling.Stmt : Prop :=
  (∀ η Q : ℝ, 0 < η → 0 < Q → coupling η Q 1 = η ^ 2 * Q / (4 * Real.pi) ∧
    (∀ r, 0 < coupling η Q r ∧ coupling η Q r ≤ coupling η Q 1) ∧
    (∀ s r, s ≤ r → coupling η Q r ≤ coupling η Q s) ∧
    (∀ s r, 1 ≤ s → s ≤ r → (coupling η Q s)⁻¹ = (coupling η Q r)⁻¹ - Real.log (r / s)) ∧
    (coupling η Q 1 ≤ 1 → ∀ r, 1 ≤ r → 1 + Real.log r ≤ (coupling η Q r)⁻¹)) ∧
  (∀ n P : ℝ, 0 ≤ n → 0 ≤ P → ∃ γ : ℝ, 0 < γ ∧ ∀ η Q s r : ℝ, 0 < η → 0 < Q →
    coupling η Q 1 ≤ γ → 1 ≤ s → s ≤ r →
    r / s ≤ coupling η Q r ^ (-n) ∨ r / s ≤ coupling η Q s ^ (-n) →
    coupling η Q r ≤ coupling η Q s ∧ coupling η Q s ≤ 2 * coupling η Q r ∧
      coupling η Q s ^ P ≤ 2 * coupling η Q r ^ P) ∧
  ∀ Q γ : ℝ, 0 < Q → 0 < γ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, coupling η Q 1 ≤ γ

/-- `u.s910.g`, the sentence of §9.3 "`t g_t^{10}` increases with `t`", for `t ≥ 1` and
`g_1 ≤ 1/10`. The shell lengths of Section 10 use it. Proof: the derivative of
`log t + 10 log g_t` with respect to `log t` is `1 - 10 g_t ≥ 0`, as `g_t⁻¹ = g_1⁻¹ + log t`. -/
def Density.CouplingLength.Stmt : Prop :=
  ∀ η Q : ℝ, 0 < η → 0 < Q → coupling η Q 1 ≤ 1 / 10 →
    MonotoneOn (fun t : ℝ => t * coupling η Q t ^ (10 : ℕ)) (Ici 1)

/-- `u.s910.good`, (9.1), §9.1: under `𝒮(R)` a square of side `S ≤ M g_r^{-a} r` is
`g_r^κ`-good at the length `r`, with probability at least `1 - C M² g_r^{P-2a}`, if
`(9/8) a + κ < 1/2`. The paper has the number `δ` of (9.1) with `S ≤ g_r^{-2/5} r` and
`1 - C g_r^{P-4/5}`; every use is of the present form. With `κ > 0` the square is `δ`-good for each
fixed `δ > 0`, if `η` is small, by (ii). The outer measure is used, so nothing has to be measurable.

Inputs: `Good.Probability.Stmt` (Lemma 8.3), `Flow.Running.Stmt` for `ā_r ∈ [1/2, 2]`,
`Density.Coupling.Stmt`. -/
def Density.GoodScale.Stmt : Prop :=
  (∃ C : ℝ, ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ a κ M : ℝ, 0 ≤ a → 0 < κ → 1 ≤ M → 9 / 8 * a + κ < 1 / 2 →
      UnderInduction μ Q P₀ fun _ P η R => ∀ r ∈ Icc 1 R, ∀ S : ℝ, r ≤ S →
        S ≤ M * coupling η Q r ^ (-a) * r → ∀ x : Plane,
          μ {b | ¬IsGoodSquare η (runningDiffusivity μ η r) r (coupling η Q r ^ κ) b x S} ≤
            ENNReal.ofReal (C * M ^ 2 * coupling η Q r ^ (P - 2 * a))) ∧
  ∀ (η σ r δ δ' : ℝ) (b : Drift) (x : Plane) (S : ℝ), δ ≤ δ' → δ' ≤ 1 →
    IsGoodSquare η σ r δ b x S → IsGoodSquare η σ r δ' b x S

/-- `u.s910.average`, (9.2), §9.1: (i) in a `δ`-good square of side `S` the density
`ρ_r` is close to one in the sense of distributions; (ii) the averages of `ρ_r` with the weights
`ψ_s`, `s ≥ r/8`, lie in `[1/2, 2]` if `δ ≤ δ₀`. Inputs: `|𝐞_r| ≤ δ/S` by the definition of a good
square, and `ρ_r - 1 = r² ∇·𝐞_r` ((3.3), Lemma 3.1 (ii)). -/
def Density.SmallAverage.Stmt : Prop :=
  (∀ (η σ r δ : ℝ) (b : Drift) (x : Plane) (S : ℝ), IsGoodSquare η σ r δ b x S →
    ∀ f, IsTest (openSquare x S) f →
      |∫ y, (density η b r y - 1) * f y| ≤ δ * (r ^ 2 / S) * ∫ y, ‖∇ f y‖) ∧
  ∃ δ₀ : ℝ, δ₀ ∈ Ioc (0 : ℝ) 1 ∧ ∀ (η σ r : ℝ) (b : Drift) (x a : Plane) (S s : ℝ),
    IsGoodSquare η σ r δ₀ b x S → r / 8 ≤ s → ball a s ⊆ openSquare x S →
      ∫ y, density η b r y * ringDensity s (y - a) ∈ Icc (1 / 2 : ℝ) 2

end PlanarDrift
