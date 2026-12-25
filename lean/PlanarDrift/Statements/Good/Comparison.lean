module

public import PlanarDrift.Defs.Gauged

/-! Section 8: the maximum principle for `θ+𝓛*`, Lemma 8.6 (§8.3), the one for
`θ+𝓛` ("the maximum principle for `𝓛`", §8.3, §10.1), and the form of the first for the
quotient `ζ = w/ρ`, in which Section 8 applies it.
 The sets are arbitrary bounded open sets, and the drift `(η, b)` has any amplitude, so the
statements hold in every unit of length. Boundary values are inequalities between functions in
`H¹₀`. For functions which are continuous on the closure, `Bg.H10OfContinuous` and `Bg.H10Sandwich`
give the hypothesis on the negative part from the values on the boundary. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- Lemma 8.6, §8.3: if `θ ≥ 0`, `w ∈ H¹(Ω)` satisfies `(θ+𝓛*)w ≥ 0` in `Ω`, that is,
on nonnegative test functions, and `w₋ ∈ H¹₀(Ω)`, then `w ≥ 0`.

Proof: test the inequality with `T = S(w₋/ε)`, where `S` is a smooth step function. This gives
`∫|∇T|² ≤ C |{0 < w₋ ≤ ε}|`, and Poincaré's inequality and `ε → 0` give `w₋ = 0`. The paper uses a
solution of the dual problem (difference V26). -/
def Good.Comparison.Stmt : Prop :=
  ∀ (Ω : Set Plane) (η : ℝ) (b : Plane → Plane) (θ : ℝ), IsOpen Ω → Bornology.IsBounded Ω → 0 < η →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → 0 ≤ θ →
    ∀ (w : Plane → ℝ) (p : Plane → Plane), IsH1 Ω w p →
    (∀ φ, IsTest Ω φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in Ω, (⟪p x + (η * w x) • b x, ∇ φ x⟫ + θ * w x * φ x)) →
    (∃ r, IsH10 Ω (fun x => max (-w x) 0) r) → ∀ᵐ x ∂volume.restrict Ω, 0 ≤ w x

/-- The maximum principle for `𝓛`, which §8.3, §10.1 use without a statement:
if `θ ≥ 0`, `(θ+𝓛)u ≥ 0` in `Ω` and `u₋ ∈ H¹₀(Ω)`, then `u ≥ 0`. For the difference to a constant
take `θ = 0`. Proof: as for `Good.Comparison`, with a solution `v ≥ 0` of `(θ+𝓛*)v = f`; or
directly, by the truncations `(u₋ - m)₊` with `m ↑ sup u₋`. -/
def Good.MaxPrinciple.Stmt : Prop :=
  ∀ (Ω : Set Plane) (η : ℝ) (b : Plane → Plane) (θ : ℝ), IsOpen Ω → Bornology.IsBounded Ω → 0 < η →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → 0 ≤ θ →
    ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH1 Ω u p →
    (∀ φ, IsTest Ω φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in Ω, (⟪p x, ∇ φ x⟫ + (η * ⟪b x, p x⟫ + θ * u x) * φ x)) →
    (∃ r, IsH10 Ω (fun x => max (-u x) 0) r) → ∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x

/-- Lemma 8.6 for the quotient: if `ζ ∈ H¹(Ω)` satisfies
`-∇·(𝐚ᵗ∇ζ + ζ𝐞) + θρζ ≥ 0` in `Ω` and `ζ₋ ∈ H¹₀(Ω)`, then `ζ ≥ 0`. This is the lemma for `w = ρζ`
(§8.3, §8.4).

Proof: as for `Good.Comparison`. Only `ρζ₋`, and not `ρζ`, has to be in `H¹`
(`Good.GaugeProduct`). -/
def Good.QuotientComparison.Stmt : Prop :=
  ∀ (Ω : Set Plane) (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (r θ : ℝ),
    IsOpen Ω → Bornology.IsBounded Ω → 0 < η → Measurable b → (∀ x, ‖b x‖ ≤ 1) → 0 < r →
    IsLocalGauge Ω r (fun y => η • b y) ρ k e → MemLp e ∞ (volume.restrict Ω) → 0 ≤ θ →
    ∀ (ζ : Plane → ℝ) (p : Plane → Plane), IsH1 Ω ζ p →
    (∀ φ, IsTest Ω φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in Ω, (⟪flux ρ (-k) p x + ζ x • e x, ∇ φ x⟫ + θ * (ρ x * ζ x) * φ x)) →
    (∃ r, IsH10 Ω (fun x => max (-ζ x) 0) r) → ∀ᵐ x ∂volume.restrict Ω, 0 ≤ ζ x

end PlanarDrift
