module

public import PlanarDrift.Defs.Gauged

/-! Section 8: the qualitative facts about the gauge (`x.s8.unit`, §6.1, §8.3). They hold for
each realization, at every length and in every unit, and contain no constant.
 The identities (6.1) are statements about a local gauge in an open set, `IsLocalGauge`; so
they serve for the original gauge (`Excess.LocalGauge.Stmt`) and in units of any length. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- Products and quotients with the density, §6.4, §8.3. In `H¹₀(U)` for all functions, in `H¹(U)`
for bounded and in `H¹_loc(U)` for continuous ones. The gradients are those of the product rule;
they are not needed, since a weak gradient is unique (`Bg.WeakGradUnique`).

Proof: by (3.4) and (3.3), `-Δρ - η∇·(ρb) = r⁻²(1-ρ)` weakly in `U`. The test with
`ρφ²`, `φ ∈ C_c^∞(U)`, gives `∫ φ²|∇ρ|² ≤ C ∫ (φ² + |∇φ|²)`, and this passes to `H¹₀(U)`. So the
products of `∇ρ` with functions in `H¹₀(U)` are in `L²`, and `Bg.H10Mul`, `Bg.H1Div` apply. No bound
of `∇ρ` in `L⁴` is needed. -/
def Good.GaugeProduct.Stmt : Prop :=
  ∀ (U : Set Plane) (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (r : ℝ),
    IsOpen U → Measurable b → (∀ x, ‖b x‖ ≤ 1) → 0 < r →
    IsLocalGauge U r (fun y => η • b y) ρ k e → ∀ (u : Plane → ℝ) (p : Plane → Plane),
    (IsH10 U u p → (∃ q, IsH10 U (fun x => ρ x * u x) q) ∧ ∃ q, IsH10 U (fun x => u x / ρ x) q) ∧
    (IsH1 U u p → (∃ M, ∀ᵐ x ∂volume.restrict U, |u x| ≤ M) →
      (∃ q, IsH1 U (fun x => ρ x * u x) q) ∧ ∃ q, IsH1 U (fun x => u x / ρ x) q) ∧
    (IsH1Loc U u p → ContinuousOn u U →
      (∃ q, IsH1Loc U (fun x => ρ x * u x) q) ∧ ∃ q, IsH1Loc U (fun x => u x / ρ x) q)

/-- (6.1), §6.1, the first identity of (6.1) for a weak solution:
`𝓛u = f` if and only if `-∇·(𝐚∇u) + 𝐞·∇u = ρf`. Proof: test the first equation with `ρφ`, which is
in `H¹₀(U)` and bounded, and the second one with `φ/ρ`; use (3.4), the antisymmetry of `J` and
`Bg.ConstantSkew`. -/
def Good.GaugePrimal.Stmt : Prop :=
  ∀ (U : Set Plane) (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (r : ℝ),
    IsOpen U → Measurable b → (∀ x, ‖b x‖ ≤ 1) → 0 < r →
    IsLocalGauge U r (fun y => η • b y) ρ k e →
    ∀ (u f : Plane → ℝ) (p : Plane → Plane), IsH1Loc U u p → MemLp f 2 (volume.restrict U) →
      (IsWeakDriftSol U η b 0 f u p ↔ IsGaugedSol U ρ k e 0 (fun x => ρ x * f x) p)

/-- (6.1), §6.1, the second identity of (6.1) for a weak solution, with a mass, and
§8.3, §8.4: for `w = ρζ`, `(θ+𝓛*)w = f` if and only if
`-∇·(𝐚ᵗ∇ζ + ζ𝐞) + θρζ = f`. No condition on the values: the products are in `L¹_loc`. Proof: the
product rule `∇w = ρ∇ζ + ζ∇ρ` (`Bg.H1Mul`, tested), (3.4), and `∫ J∇(kζ)·∇φ = 0`. -/
def Good.GaugeAdjoint.Stmt : Prop :=
  ∀ (U : Set Plane) (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (r : ℝ),
    IsOpen U → Measurable b → (∀ x, ‖b x‖ ≤ 1) → 0 < r →
    IsLocalGauge U r (fun y => η • b y) ρ k e →
    ∀ (θ : ℝ) (w ζ f : Plane → ℝ) (P p : Plane → Plane), IsH1Loc U w P → IsH1Loc U ζ p →
      (∀ᵐ x ∂volume.restrict U, w x = ρ x * ζ x) → MemLp f 2 (volume.restrict U) →
      (IsWeakAdjointSol U η b θ f w P ↔ IsQuotientSol U ρ k e θ 0 f ζ p)

/-- `x.s8.unit`: change of units, §6.1, §8.1. The map `y ↦ a + S y` carries a gauged square
to a gauged square with the same `σ` and `δ`; the drift becomes `(Sη, b(a + S·))` and `𝐞` becomes `S
𝐞(a + S·)`. Its use is to apply Propositions Proposition 6.7 and Proposition 6.9, which are stated in
squares of side three, and to fix the domains of Section 8 in the unit square. Inputs: the behaviour
of the excess and of the Hölder norm under similarities (`x.BC.units`), `Bg.H1Affine`. -/
def Good.Dilate.Stmt : Prop :=
  ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ) (z : Plane)
    (l : ℝ) (a : Plane) (S : ℝ), 0 < S → IsGaugedSquare η b ρ k e σ r δ z l →
    IsGaugedSquare (S * η) (rescale a S b) (rescale a S ρ) (rescale a S k)
      (rescale a S fun x => S • e x) σ (r / S) δ (S⁻¹ • (z - a)) (l / S)

/-- **Corollary 6.8**, Averages of the weighted drift, §6.4, for every solution `w ∈ H¹(3□)` of
`(θ r⁻² + 𝓛*)w = θλ r⁻²` (`u` in the paper), with no assumption on the quotient `w/ρ`. The square
has centre `z` and side `r`.

Proof, §6.4: `TK.WeightedDrift` is this estimate under the assumption that `w/ρ` is in
`H¹_loc`. To remove it: `χw` is in `H¹₀(3□)` for `χ ∈ C_c^∞(3□)`, so `χw/ρ` is in `H¹₀(3□)` by the
first clause of `Good.GaugeProduct`. -/
def Good.WeightedDrift.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (η r σ θ lam : ℝ) (b e : Plane → Plane) (ρ k : Plane → ℝ), 0 < r →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → σ ∈ Icc (1 / 2 : ℝ) 2 → θ ∈ Icc (0 : ℝ) 1 →
    IsLocalGauge (openSquare z (3 * r)) r (fun y => η • b y) ρ k e →
    excess z (3 * r) ρ k σ ≤ 1 → ENNReal.ofReal r * holderNorm (1 / 8) z (3 * r) e ≤ 1 →
    ∀ (w : Plane → ℝ) (pw : Plane → Plane), IsH1 (openSquare z (3 * r)) w pw →
    IsWeakAdjointSol (openSquare z (3 * r)) η b (θ * (r ^ 2)⁻¹) (fun _ => θ * lam * (r ^ 2)⁻¹)
      w pw →
    ∀ ψ : Plane → Plane, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ openSquare z (2 * r) →
    (∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ (r ^ j)⁻¹) →
    ENNReal.ofReal (r⁻¹ * |∫ x, ⟪ψ x, η • b x⟫ * w x|) ≤
      ENNReal.ofReal C * (avgNorm 2 z (3 * r) (fun x => w x / ρ x) + ENNReal.ofReal |lam|)

end PlanarDrift
