module

public import PlanarDrift.Defs.Gauged

/-! The equations of Subsection 6.1 for solutions of `(θ+𝓛)f = q` and for quotients with the
density, (6.2), (6.3), (6.4), §6.1, and Corollary 6.8,
§6.4.

The identities are statements about a local gauge `(ρ, k, 𝐞)` at the length `r` in an open set
(`IsLocalGauge`), in the original units. In the paper the unit of length is `S`; its `θ` is `S² θ`
here, its `ω` is `(r/S)²`, and `θω` is `r² θ`. So the conditions `|c₁|, |c₂| ≤ 10`, `|c₃| S² ≤ 10`
of Propositions Proposition 6.7 and Proposition 6.9 (`TK.Interior`, `TK.Harmonic`, with `L = S`)
follow
from `S² θ ≤ 1` and `r ≤ 3 S`, and from nothing if `θ = 0`. The identities (6.1) are
`Good.GaugePrimal.Stmt` and `Good.GaugeAdjoint.Stmt`; (3.8) is the second one with
`θ = 0`, `f = 0`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- (6.2), §6.1: `ρ v = v + r² (∇·(v 𝐞) - 𝐞·∇v)`, tested. Proof: (3.3) at
every point, and integration by parts with `v φ ∈ H¹₀` and `𝐞 ∈ C¹` (`Bg.H1Parts`). All integrands
are integrable, since `ρ`, `𝐞` are bounded on the support of `φ`. -/
def TK.Density.Stmt : Prop :=
  ∀ (U : Set Plane) (r : ℝ) (β e : Plane → Plane) (ρ k : Plane → ℝ), IsOpen U →
    IsLocalGauge U r β ρ k e → ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH1Loc U v p →
    ∀ φ, IsTest U φ → ∫ x in U, ρ x * v x * φ x =
      ∫ x in U, (v x * φ x - r ^ 2 * (v x * ⟪e x, ∇ φ x⟫ + ⟪e x, p x⟫ * φ x))

/-- (6.3), §6.1, for a solution of `(θ+𝓛)f = q` with `q ∈ H¹_loc`: the equation
(6.5) with `c₁ = -r²θ`, `c₂ = r²θ - 1`, `c₃ = -θ`, and with the terms of `q` as additional
sources, `∇·(r² q 𝐞) + q - r² 𝐞·∇q`. For `q = 0` it is `IsPerturbedSol` with `g = 0`, by definition;
otherwise apply `TK.SourceField` in the square of the proposition.

Proof: `Good.GaugePrimal` with the right side `q - θ f`, then `TK.Density` for `v = q - θ f`. As `q`
and `f` are in `L²_loc(U)` only, apply the first one in a neighbourhood of the support of `φ`. -/
def TK.Primal.Stmt : Prop :=
  ∀ (U : Set Plane) (η r θ : ℝ) (b e : Plane → Plane) (ρ k : Plane → ℝ), IsOpen U → 0 < r →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → IsLocalGauge U r (fun y => η • b y) ρ k e →
    ∀ (f q : Plane → ℝ) (p pq : Plane → Plane), IsH1Loc U f p → IsH1Loc U q pq →
    IsWeakDriftSol U η b θ q f p →
    IsWeakSol U ρ k (fun x => (-(r ^ 2 * θ) * f x) • e x + (r ^ 2 * q x) • e x)
      (fun x => (r ^ 2 * θ - 1) * ⟪e x, p x⟫ + -θ * f x + (q x - r ^ 2 * ⟪e x, pq x⟫)) p

/-- (6.4), §6.1, for the quotient `f = w/ρ` of a solution of `(θ+𝓛*)w = θλ` with a
constant `λ`. It is stated for `f - λ`, which is where it is used: the constant source and the term
`-θf` give `-θ(f-λ)`, and `f 𝐞 = (f-λ) 𝐞 + λ 𝐞`. So the field `g` of (6.5) is
`(1-r²θ) λ 𝐞`, and no linear field with the divergence `θλ` is needed (§6.1). The coefficient field
is `𝐚ᵗ = (ρ, -k)`. For the density at another length `s`, `w = ρ_s`, `θ = s⁻²`, `λ = 1`.

Proof: `Good.GaugeAdjoint` in a neighbourhood of the support of `φ`, then `TK.Density` for `v = f`.
-/
def TK.Ratio.Stmt : Prop :=
  ∀ (U : Set Plane) (η r θ lam : ℝ) (b e : Plane → Plane) (ρ k : Plane → ℝ), IsOpen U → 0 < r →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → IsLocalGauge U r (fun y => η • b y) ρ k e →
    ∀ (w f : Plane → ℝ) (pw p : Plane → Plane), IsH1Loc U w pw → IsH1Loc U f p →
    (∀ᵐ x ∂volume.restrict U, w x = ρ x * f x) →
    IsWeakAdjointSol U η b θ (fun _ => θ * lam) w pw →
    IsPerturbedSol U ρ (-k) e (1 - r ^ 2 * θ) (r ^ 2 * θ) (-θ)
      (fun x => ((1 - r ^ 2 * θ) * lam) • e x) (fun x => f x - lam) p

/-- §6.2: in a square, additional sources `∇·F + h` in (6.5) with a norm at most `Y`
in `H^{-9/10}` can be written as `∇·g` with a field `g` of order `1/10`. This is `TK.NormsSource`
with `s = 1/10`, for the equation. -/
def TK.SourceField.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l Y : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane) (c₁ c₂ c₃ : ℝ)
    (F p : Plane → Plane) (h f : Plane → ℝ), 0 < l → 0 ≤ Y →
    MemLp F 2 (volume.restrict (openSquare z l)) → MemLp h 2 (volume.restrict (openSquare z l)) →
    holderNorm (1 / 8) z l e ≠ ∞ → IsH1Loc (openSquare z l) f p →
    IsWeakSol (openSquare z l) ρ k (fun x => (c₁ * f x) • e x + F x)
      (fun x => c₂ * ⟪e x, p x⟫ + c₃ * f x + h x) p →
    sourceNorm (1 / 10) z l (source z l F h) ≤ ENNReal.ofReal Y →
    ∃ g : Plane → Plane, ENNReal.ofReal l * posNorm (1 / 10) z l g ≤ ENNReal.ofReal (C * Y) ∧
      IsPerturbedSol (openSquare z l) ρ k e c₁ c₂ c₃ g f p

/-- **Corollary 6.8**, Averages of the weighted drift, §6.4, proof §6.4. The square has
centre `z` and side `r`, `β = η𝐛` is the drift, `w` (`u` in the paper) solves
`(θ r⁻² + 𝓛*)w = θλ r⁻²` in `3□`, and the norm of `w/ρ` is normalized. `ψ` is a field of class `C²`
with compact support in `2□`.

The hypothesis `u ∈ H¹(3□)` of the paper is `IsH1Loc` here. That `w/ρ` is in `H¹_loc` is an
assumption of this lemma; the corollary of the paper, without it, is `Good.WeightedDrift`.

Proof: `TK.Ratio` and `TK.Interior` with `K = 2`, `L = r`; test (3.4) with `f ψ`, integrate by
parts (`Bg.H1Parts`), use (3.3) and the definition of `k`; the integrals are pairings,
`TK.Product`. -/
def TK.WeightedDrift.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (η r σ θ lam : ℝ) (b e : Plane → Plane) (ρ k : Plane → ℝ), 0 < r →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → σ ∈ Icc (1 / 2 : ℝ) 2 → θ ∈ Icc (0 : ℝ) 1 →
    IsLocalGauge (openSquare z (3 * r)) r (fun y => η • b y) ρ k e →
    excess z (3 * r) ρ k σ ≤ 1 → ENNReal.ofReal r * holderNorm (1 / 8) z (3 * r) e ≤ 1 →
    ∀ (w f : Plane → ℝ) (pw p : Plane → Plane), IsH1Loc (openSquare z (3 * r)) w pw →
    IsH1Loc (openSquare z (3 * r)) f p →
    (∀ᵐ x ∂volume.restrict (openSquare z (3 * r)), w x = ρ x * f x) →
    IsWeakAdjointSol (openSquare z (3 * r)) η b (θ * (r ^ 2)⁻¹) (fun _ => θ * lam * (r ^ 2)⁻¹)
      w pw →
    ∀ ψ : Plane → Plane, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ openSquare z (2 * r) →
    (∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ (r ^ j)⁻¹) →
    ENNReal.ofReal (r⁻¹ * |∫ x, ⟪ψ x, η • b x⟫ * w x|) ≤
      ENNReal.ofReal C * (avgNorm 2 z (3 * r) f + ENNReal.ofReal |lam|)

end PlanarDrift
