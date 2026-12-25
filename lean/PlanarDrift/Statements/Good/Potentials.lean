module

public import PlanarDrift.Defs.Gauged

/-! Section 8: solutions with a forcing term and potentials in squares (Lemma 8.5,
§8.2; Lemma 8.7, §8.3; Step 1 of the proof of Theorem 8.9, §8.4), and
the level sets of Step 2 (§8.4). A *potential* of the function `q` in the open set `U` with
the mass `θ` is a function `ζ ∈ H¹₀(U)` with `IsQuotientSol U ρ k e θ 0 q ζ p`. The paper has
measures as right sides. Here they are bounded functions, and the constants depend on their norm in
`H^{-9/10}` only: the measure on the segments in `Good.LevelSet` is spread over a small
neighborhood. So continuity up to the boundary (§8.4) is not needed. A right side `q` is `l² q` in
units of the side `l`; the functional `source z l g q` and the integral of `q` do not depend on the
unit. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- Lemma 8.5 for `U = □` with zero boundary values, §8.2, for both equations, with the
norm of `H^{9/10}(□)`. (With the values of `h ∈ H²` in Lipschitz domains the statement is
`Good.DirichletGauged`, for the norm of `L²`; difference V5.) `A` is the norm of `G = ∇·g + q`.
 Proof, §8.2, with `W = □`: Proposition 6.4 for `(ρ, ±k)`; `Good.ResidualNorms` and
`TK.NormsGradient` for `G'`; the equation tested with `u`; then `TK.NormsDual` for the difference,
whose equation has the right side `∇·((𝐦-σ)∇u) - G'`. -/
def Good.DirichletSquare.Stmt : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane)
    (σ r δ : ℝ) (z : Plane) (l : ℝ), IsGaugedSquare η b ρ k e σ r δ z l → δ ≤ δ₀ →
    ∀ (g : Plane → Plane) (q : Plane → ℝ) (A : ℝ), MemLp g 2 (volume.restrict (openSquare z l)) →
      MemLp q 2 (volume.restrict (openSquare z l)) → 0 ≤ A →
      sourceNorm (1 / 10) z l (source z l g q) ≤ ENNReal.ofReal A →
    ∀ (u v : Plane → ℝ) (p p' : Plane → Plane), IsH10 (openSquare z l) u p →
      (IsGaugedSol (openSquare z l) ρ k e g q p ∨ IsQuotientSol (openSquare z l) ρ k e 0 g q u p) →
      IsH10 (openSquare z l) v p' → IsWeakSol (openSquare z l) (fun _ => σ) 0 g q p' →
      funNorm (1 / 10) z l (fun x => u x - v x) (fun x => p x - p' x) ≤ ENNReal.ofReal (C * δ * A)

/-- `x.s8.potential`, §8.3, §8.4: for each drift the potential of a bounded function exists,
is unique, and has a continuous version. No smallness; the gauge need not be in a square. Proof: `w
= ρζ` solves `(θ+𝓛*)w = q` with zero boundary values (`Good.GaugeProduct`, `Good.GaugeAdjoint`), and
`u.model.killed.exist` applies. (The form of the equation for `ζ` need not be coercive.) -/
def Good.PotentialExists.Stmt : Prop :=
  ∀ (Ω : Set Plane) (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (r θ : ℝ),
    IsOpen Ω → Bornology.IsBounded Ω → 0 < η → Measurable b → (∀ x, ‖b x‖ ≤ 1) → 0 < r →
    IsLocalGauge Ω r (fun y => η • b y) ρ k e → MemLp e ∞ (volume.restrict Ω) → 0 ≤ θ →
    ∀ q : Plane → ℝ, MemLp q ∞ (volume.restrict Ω) →
    ∃ ζ p, ContinuousOn ζ Ω ∧ IsH10 Ω ζ p ∧ IsQuotientSol Ω ρ k e θ 0 q ζ p ∧
      ∀ ζ' p', IsH10 Ω ζ' p' → IsQuotientSol Ω ρ k e θ 0 q ζ' p' → ζ' =ᵐ[volume.restrict Ω] ζ

/-- Lemma 8.7, first part, §8.3, proof §8.3: the potential of `G = ∇·g + q` in a
gauged square is at most `C ‖G‖_{H^{-9/10}(□)}` in the square of half the side.
 Proof: `Good.DirichletSquare` and `TK.NormsDual` bound the norm in `L²(□)`; `TK.NormsSource` writes
`G` as a divergence, and Proposition 6.7 applies in squares of a fixed side. -/
def Good.PotentialBound.Stmt : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane)
    (σ r δ : ℝ) (z : Plane) (l : ℝ), IsGaugedSquare η b ρ k e σ r δ z l → δ ≤ δ₀ →
    ∀ (g : Plane → Plane) (q : Plane → ℝ) (A : ℝ), MemLp g 2 (volume.restrict (openSquare z l)) →
      MemLp q 2 (volume.restrict (openSquare z l)) → 0 ≤ A →
      sourceNorm (1 / 10) z l (source z l g q) ≤ ENNReal.ofReal A →
    ∀ (ζ : Plane → ℝ) (p : Plane → Plane), IsH10 (openSquare z l) ζ p →
      IsQuotientSol (openSquare z l) ρ k e 0 g q ζ p →
      ∀ᵐ x ∂volume.restrict (openSquare z (1 / 2 * l)), |ζ x| ≤ C * A

/-- Lemma 8.7, second part, §8.3, proof §8.3: potentials of a function `q ≥ 0` in `U ⊆ V`
with the masses `θ ≥ θ' ≥ 0` satisfy `0 ≤ ζ_U ≤ ζ_V`. The paper has equal masses here, and the case
`U = V`, `θ' = 0` at §8.4. For arbitrary bounded open sets; no smallness.
 Proof: `Good.QuotientComparison` for `ζ_U`, `ζ_V`, and in `U` for `ζ_V - ζ_U`, whose negative part
is at most `ζ_U` (`Bg.H10Sandwich`). -/
def Good.PotentialOrder.Stmt : Prop :=
  ∀ (U V : Set Plane) (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane)
    (r θ θ' : ℝ), IsOpen U → IsOpen V → U ⊆ V → Bornology.IsBounded V → 0 < η → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → 0 < r → IsLocalGauge V r (fun y => η • b y) ρ k e →
    MemLp e ∞ (volume.restrict V) → 0 ≤ θ' → θ' ≤ θ →
    ∀ (q ζ ζ' : Plane → ℝ) (p p' : Plane → Plane), MemLp q 2 (volume.restrict V) → (∀ x, 0 ≤ q x) →
      IsH10 U ζ p → IsQuotientSol U ρ k e θ 0 q ζ p →
      IsH10 V ζ' p' → IsQuotientSol V ρ k e θ' 0 q ζ' p' →
      ∀ᵐ x ∂volume.restrict U, 0 ≤ ζ x ∧ ζ x ≤ ζ' x

/-- (8.6), §8.4: a solution `ζ₀` of the homogeneous equation in `□` which is one on the
boundary, and close to one in `½□`. Proof: `ζ₀ - 1` is the potential of `∇·𝐞 = r⁻²(ρ-1)`, which is a
bounded function (`Good.PotentialExists`); its norm is at most `C δ` by `Good.ResidualNorms`, and
`Good.PotentialBound` applies. -/
def Good.UnitSolution.Stmt : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane)
    (σ r δ : ℝ) (z : Plane) (l : ℝ), IsGaugedSquare η b ρ k e σ r δ z l → δ ≤ δ₀ →
    ∃ ζ₀ p₀, ContinuousOn ζ₀ (openSquare z l) ∧ IsH1 (openSquare z l) ζ₀ p₀ ∧
      IsH10 (openSquare z l) (fun x => ζ₀ x - 1) p₀ ∧
      IsQuotientSol (openSquare z l) ρ k e 0 0 0 ζ₀ p₀ ∧
      ∀ x ∈ openSquare z (1 / 2 * l), |ζ₀ x - 1| ≤ C * δ

/-- `u.s8.potential.bounds`, (8.5), Step 1, §8.4: the potential in `½□`, with a
small mass, of a function `f ≥ 0` with a bounded norm in `H^{-9/10}(□)` which has a part of its mass
in `⅜□`, is between zero and `C`, and at least `c` in `¼□`. The constants depend on `A`.
 Proof: §8.4. The upper bound: `Good.PotentialExists`, `Good.PotentialBound`,
`Good.PotentialOrder`. The lower bound for `θ = 0`: `Bg.GreenSquare` for `-σΔ` in `½□` (with `f` as
a divergence by `Bg.LaxMilgram`), `Good.DirichletSquare` in `½□` with `TK.LineSquare`,
`Good.UnitSolution` and `Good.QuotientComparison` in the square `V`. For `θ > 0`: `z⁰ - z` is the
potential of `θρz ≤ Cθρ`, and `Good.DensityNorm` with the function one bounds `ρ`. -/
def Good.PotentialMass.Stmt : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ δ₀ θ₀ c C : ℝ, 0 < δ₀ ∧ 0 < θ₀ ∧ 0 < c ∧ 0 < C ∧ ∀ (η : ℝ)
    (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ) (z : Plane) (l : ℝ),
    IsGaugedSquare η b ρ k e σ r δ z l → δ ≤ δ₀ → ∀ θ : ℝ, 0 ≤ θ → θ * l ^ 2 ≤ θ₀ →
    ∀ f : Plane → ℝ, MemLp f ∞ (volume.restrict (openSquare z l)) → (∀ x, 0 ≤ f x) →
      sourceNorm (1 / 10) z l (source z l 0 f) ≤ ENNReal.ofReal A →
      A⁻¹ ≤ ∫ x in openSquare z (3 / 8 * l), f x →
    ∀ (ζ : Plane → ℝ) (p : Plane → Plane), IsH10 (openSquare z (1 / 2 * l)) ζ p →
      IsQuotientSol (openSquare z (1 / 2 * l)) ρ k e θ 0 f ζ p →
      (∀ᵐ x ∂volume.restrict (openSquare z (1 / 2 * l)), 0 ≤ ζ x ∧ ζ x ≤ C) ∧
      ∀ᵐ x ∂volume.restrict (openSquare z (1 / 4 * l)), c ≤ ζ x

/-- `u.s8.level.set`, §8.4 with Figure f.EX.level: the level set of a subsolution carries a
function with a bounded norm in `H^{-9/10}`. Let `F` be continuous in `½□` and `-∇·(𝐚ᵗ∇F + F𝐞) + θρF
≤ 0` there, and `F(y) > 0` at a point `y` of the closure of `¼□`. Then there are a compact set `T ⊆
{F > 0} ∩ ⅜□` and a bounded function `f ≥ 0`, zero outside `T`, with integral one, whose norm in
`H^{-9/10}(□)` is at most a universal constant. No smallness. The user takes `F = ζ - ½Mζ₀`.
 Proof: the component `Ω` of `{F > 0} ∩ ⅜□` which contains `y` reaches the boundary of `⅜□`, since
otherwise `F₊ 1_Ω ∈ H¹₀(Ω)` and `Good.QuotientComparison` for `-F` in `Ω` gives `F ≤ 0`. So one of
its projections contains an interval of length `l/16`. Choose finitely many segments in `Ω` parallel
to the axis whose projections cover an interval `I` of length `l/20` without overlap, up to end
points; `f` is `1/(2ε|I|)` on the points at distance less than `ε` from these segments in the other
direction. For `φ ∈ H¹₀(□)` continuous, `|∫fφ| ≤ ⨍_I sup |φ(x₁,·)| dx₁`, and `TK.Lines` applies. The
selection of the segments (`exists_step_selection`, `exists_projection`, `frontier_component`) is
in `Proofs/Good/Potentials/`. -/
def Good.LevelSet.Stmt : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane)
    (σ r δ : ℝ) (z : Plane) (l θ : ℝ), IsGaugedSquare η b ρ k e σ r δ z l → 0 ≤ θ →
    ∀ (F : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z (1 / 2 * l)) F p →
      ContinuousOn F (openSquare z (1 / 2 * l)) →
      (∀ φ, IsTest (openSquare z (1 / 2 * l)) φ → (∀ x, 0 ≤ φ x) →
        ∫ x in openSquare z (1 / 2 * l), (⟪flux ρ (-k) p x + F x • e x, gradient φ x⟫ +
          θ * (ρ x * F x) * φ x) ≤ 0) →
      ∀ y ∈ closure (openSquare z (1 / 4 * l)), 0 < F y →
      ∃ (T : Set Plane) (f : Plane → ℝ), IsCompact T ∧
        T ⊆ {x ∈ openSquare z (3 / 8 * l) | 0 < F x} ∧ MemLp f ∞ volume ∧ (∀ x, 0 ≤ f x) ∧
        (∀ x ∉ T, f x = 0) ∧ ∫ x, f x = 1 ∧
        sourceNorm (1 / 10) z l (source z l 0 f) ≤ ENNReal.ofReal C

end PlanarDrift
