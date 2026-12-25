module

public import PlanarDrift.Defs.Gauged
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! Section 8, flatness and Subsection "Averages and ratios of positive solutions" (§§8.4–8.5):
Propositions Proposition 8.11, Proposition 8.12, Proposition 8.13 and the steps of their proofs.
Sections 9 and
10 use the three propositions (§9.1, §9.2, §9.3). `fluxSols η b (annulus a c d)` is the set of
positive solutions with zero flux, (8.8). The paper has the centre `0` for the squares, the
annuli and the disks; here the centre is any point `a`. The profile `ψ` is `ringDensity 1`, and
`ψ_s` is `ringDensity s`. The radii `d₋ < d₊` of the paper are `dm`, `dp`. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-! ### The main statements -/

/-- Proposition 8.11, §8.4. Let the squares with centre `x` and sides `S` and `4λS` be `δ`-good
and `δ'`-good at the same length, with `λ ≤ 1/64`, and let `w` be a positive solution in the first
one. For a constant `c_w > 0` the quotient `ζ = w/(c_w ρ_r)` is within `C(λ+δ+δ')` of one in the
square of side `λS`, `∇ζ` has a norm of at most `C(λ+δ+δ')` in `H^{-1/10}`, and `(𝐚ᵗ-ā_r)∇ζ` one of
at most `Cδ'(λ+δ+δ')`; the factor `λS` puts gradients in units of the side. The statement also says
that `ζ` is in `H¹_loc` and solves the equation of the quotients, which the user (§9.1) needs with
the same `ζ`.

Proof, §8.4: `c_w = w(x)/ρ_r(x)`; `Good.HarnackGauged`; Proposition 6.9 and
`Bg.InteriorDerivatives`; Proposition 6.7 in the square of side `3λS`; `Good.GaugeProduct`,
`Good.GaugeAdjoint`. -/
def Good.Flatness.Stmt : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η σ r δ δ' lam : ℝ) (b : Drift) (x : Plane) (S : ℝ),
    lam ∈ Ioc (0 : ℝ) (1 / 64) → IsGoodSquare η σ r δ b x S →
    IsGoodSquare η σ r δ' b x (4 * lam * S) → δ ≤ δ₀ → δ' ≤ δ₀ →
    ∀ w ∈ posSols η b (openSquare x S), ∃ (c : ℝ) (p : Plane → Plane), 0 < c ∧
      IsH1Loc (openSquare x S) (fun y => w y / (c * density η b r y)) p ∧
      IsQuotientSol (openSquare x S) (density η b r) (stream η b r) (residual η b r) 0 0 0
        (fun y => w y / (c * density η b r y)) p ∧
      (∀ y ∈ openSquare x (lam * S),
        |w y / (c * density η b r y) - 1| ≤ C * (lam + δ + δ')) ∧
      ENNReal.ofReal (lam * S) * negNorm (1 / 10) x (lam * S) p ≤
        ENNReal.ofReal (C * (lam + δ + δ')) ∧
      ENNReal.ofReal (lam * S) * negNorm (1 / 10) x (lam * S)
          (fun y => flux (density η b r) (-stream η b r) p y - σ • p y) ≤
        ENNReal.ofReal (C * δ' * (lam + δ + δ'))

/-- Proposition 8.12, §8.5: for `N ≥ 8`, a `δ`-good square with centre `a` and side between
`2Ns` and `4Ns`, and a positive solution with zero flux in `{s/N < |y-a| < Ns}`, the averages
against `ψ_{2s}` and `ψ_s` differ by a factor `e^{±Cδ}`, for `w` and for `w/ρ_r`. For a solution in
the disk use `Density.SolutionRules.Stmt`, (vii).

Proof: `Good.OfGood`, `Good.AveragesGauged`. -/
def Good.Averages.Stmt : Prop :=
  ∀ N : ℝ, 8 ≤ N → ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η σ r δ : ℝ) (b : Drift) (a : Plane)
    (S s : ℝ), IsGoodSquare η σ r δ b a S → δ ≤ δ₀ → 0 < s → S ∈ Icc (2 * N * s) (4 * N * s) →
    ∀ w ∈ fluxSols η b (annulus a (s / N) (N * s)),
      |Real.log ((∫ x, w x * ringDensity (2 * s) (x - a)) / ∫ x, w x * ringDensity s (x - a))| ≤
        C * δ ∧
      |Real.log ((∫ x, w x / density η b r x * ringDensity (2 * s) (x - a)) /
        ∫ x, w x / density η b r x * ringDensity s (x - a))| ≤ C * δ

/-- Proposition 8.13 (i), §8.5, and Proposition 8.13 (ii), §8.5, with the same constants. `F ≥ N`
is real, `N^n ≤ F < N^{n+1}`. The good squares have the sides `4N^{1+j}dm` and `4N^{1-j}dp`, `1 ≤ j
≤ n`; they may be good at different lengths. The oscillation of `log (w₁/w₂)` over a set is at most
`CF^{-3/4}`: the inequality holds for each pair of points.

Proof, Step 3, §8.5: iterate `Good.RatioStep`. -/
def Good.Ratios.Stmt : Prop :=
  ∃ (N : ℕ) (δ₀ C : ℝ), 8 ≤ N ∧ δ₀ ∈ Ioc (0 : ℝ) 1 ∧ 0 < C ∧ ∀ (η : ℝ) (b : Drift) (a : Plane)
    (F dp : ℝ) (n : ℕ), (N : ℝ) ≤ F → (N : ℝ) ^ n ≤ F → F < (N : ℝ) ^ (n + 1) → 0 < dp →
    (∀ j ∈ Finset.Icc 1 n, IsGoodSomeLength η δ₀ b a (4 * N * (dp / N ^ j))) →
    (∀ dm : ℝ, 0 < dm → dm < (F ^ 2)⁻¹ * dp →
      (∀ j ∈ Finset.Icc 1 n, IsGoodSomeLength η δ₀ b a (4 * N * (N ^ j * dm))) →
      ∀ w₁ ∈ fluxSols η b (annulus a dm dp), ∀ w₂ ∈ fluxSols η b (annulus a dm dp),
      ∀ x y, F * dm ≤ dist x a → dist x a ≤ dp / F → F * dm ≤ dist y a → dist y a ≤ dp / F →
        Real.log (w₁ x / w₂ x) - Real.log (w₁ y / w₂ y) ≤ C * F ^ (-(3 / 4) : ℝ)) ∧
    ∀ w₁ ∈ posSols η b (ball a dp), ∀ w₂ ∈ posSols η b (ball a dp),
      ∀ x ∈ ball a (dp / F), ∀ y ∈ ball a (dp / F),
        Real.log (w₁ x / w₂ x) - Real.log (w₁ y / w₂ y) ≤ C * F ^ (-(3 / 4) : ℝ)

/-! ### The functions `ψ_s` and `φ_s` -/

/-- `x.s8.psi`, §8.5: `ψ_s` is a smooth radial probability density with support in `{s/2 < |y| <
s}`, and `ψ_s = s⁻²ψ(·/s)`. -/
def Good.RingDensity.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → IsTest (annulus 0 (s / 2) s) (ringDensity s) ∧ (∀ y, 0 ≤ ringDensity s y) ∧
    (∀ y y', ‖y‖ = ‖y'‖ → ringDensity s y = ringDensity s y') ∧ ∫ y, ringDensity s y = 1 ∧
    ∀ y, ringDensity s y = (s ^ 2)⁻¹ * ringDensity 1 (s⁻¹ • y)

/-- `x.s8.psi`, §8.5: the radial solution `φ_s` of `-Δφ_s = ψ_s - ψ_{2s}` is smooth, zero for `|y|
≥ 2s` and constant for `|y| ≤ s/2`, and `φ_s = φ_1(·/s)`; its derivatives of order `i` are at most
`C_i s^{-i}`. So translates of `φ_s` are test functions in (8.8), in every annulus which
contains `{s/2 ≤ |y| ≤ 2s}`. -/
def Good.RingPotential.Stmt : Prop :=
  ∃ C : ℕ → ℝ, ∀ s : ℝ, 0 < s → ContDiff ℝ (⊤ : ℕ∞) (ringPotential s) ∧
    (∀ y, 2 * s ≤ ‖y‖ → ringPotential s y = 0) ∧
    (∀ y, ‖y‖ ≤ s / 2 → ringPotential s y = ringPotential s 0) ∧
    (∀ y, Δ (ringPotential s) y = ringDensity (2 * s) y - ringDensity s y) ∧
    (∀ y, ringPotential s y = ringPotential 1 (s⁻¹ • y)) ∧
    ∀ (i : ℕ) (y : Plane), ‖iteratedFDeriv ℝ i (ringPotential s) y‖ ≤ C i / s ^ i

/-! ### Zero flux -/

/-- (8.9), §8.5: for a solution with zero flux in `V` the quotient `ζ = w/ρ`,
with the gradient `q`, satisfies `∫ (𝐚ᵗ∇ζ + ζ𝐞)·∇φ = 0` for the functions `φ` of (8.8). Proof:
(3.4) times `ζ`; the term `J∇(kζ)` is orthogonal to `∇φ`, since `kζ` can be cut off outside
the support of `∇φ` (`Bg.ConstantSkew`). That `ζ` is in `H¹_loc` is `Good.GaugeProduct`. -/
def Good.QuotientFlux.Stmt : Prop :=
  ∀ (V : Set Plane) (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (r : ℝ),
    IsOpen V → Measurable b → (∀ x, ‖b x‖ ≤ 1) → 0 < r →
    IsLocalGauge V r (fun y => η • b y) ρ k e → ∀ w ∈ fluxSols η b V, ∀ q : Plane → Plane,
      IsH1Loc V (fun x => w x / ρ x) q → ∀ φ, IsFluxTest V φ →
        ∫ x in V, ⟪flux ρ (-k) q x + (w x / ρ x) • e x, ∇ φ x⟫ = 0

/-- (8.8) for test functions in `H¹`, "by approximation", §8.5: `φ` is constant in `B_s(a)`,
with `s > dm`, and vanishes outside `B_{s'}(a)`, `s' < dp`. Proof: mollify `φ`. -/
def Good.FluxH1.Stmt : Prop :=
  ∀ (η : ℝ) (b : Plane → Plane) (a : Plane) (dm dp s s' c : ℝ) (w φ : Plane → ℝ)
    (p q : Plane → Plane), 0 ≤ dm → dm < s → s < s' → s' < dp → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    IsAdjointSol η b (annulus a dm dp) w p →
    (∀ ψ, IsFluxTest (annulus a dm dp) ψ →
      ∫ x in annulus a dm dp, ⟪p x + (η * w x) • b x, ∇ ψ x⟫ = 0) →
    IsH1 (ball a dp) φ q → (∀ x ∈ ball a s, φ x = c) → (∀ x, s' ≤ dist x a → φ x = 0) →
    ∫ x in annulus a dm dp, ⟪p x + (η * w x) • b x, q x⟫ = 0

/-- `u.s8.ranges`, Step 2, §8.5: the quotient of two positive solutions with zero flux in an
annulus takes a common value on any two circles in it. No good squares.
 Proof: §8.5. If not, one of `v/w`, `w/v` has a truncation `φ` which is one on the smaller
circle and zero on the larger one; `Good.FluxH1` for `v` with `φ` and for `w` with `∫₀^φ` of the
quotient gives `∫ w|∇φ|² = 0`. The circles are connected, so the values on each form an interval. -/
def Good.Ranges.Stmt : Prop :=
  ∀ (η : ℝ) (b : Plane → Plane) (a : Plane) (dm dp s s' : ℝ), Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    0 ≤ dm → dm < s → s < s' → s' < dp → ∀ v ∈ fluxSols η b (annulus a dm dp),
    ∀ w ∈ fluxSols η b (annulus a dm dp),
      ∃ x x', dist x a = s ∧ dist x' a = s' ∧ v x / w x = v x' / w x'

/-! ### Steps in gauged squares -/

/-- Proposition 8.12 for a gauged square, §8.5; `Good.Ring` needs it in this form.
 Proof: with `C(N)`. `Good.HarnackGauged` in the concentric square of side `2Ns` (`Good.Smaller`),
for `D = {1/(2N²) < |y| < 1/2}` and `K = {1/(8N) ≤ |y| ≤ 2/N}`, bounds `ζ/∫ζψ_s`;
`Good.QuotientFlux` with `φ = φ_s(·-a)` (`Good.RingPotential`); Proposition 6.7 in the
squares of side `cs` of a grid. A partition of unity reduces the integral to these squares. For `w`
in place of `ζ`
write `ρ - 1 = r²∇·𝐞` and use the same squares for `∫ ⟪∇ζ, r²ψ𝐞⟫`. -/
def Good.AveragesGauged.Stmt : Prop :=
  ∀ N : ℝ, 8 ≤ N → ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ)
    (e : Plane → Plane) (σ r δ : ℝ) (a : Plane) (l s : ℝ), IsGaugedSquare η b ρ k e σ r δ a l →
    δ ≤ δ₀ → 0 < s → l ∈ Icc (2 * N * s) (4 * N * s) →
    ∀ w ∈ fluxSols η b (annulus a (s / N) (N * s)),
      |Real.log ((∫ x, w x * ringDensity (2 * s) (x - a)) / ∫ x, w x * ringDensity s (x - a))| ≤
        C * δ ∧
      |Real.log ((∫ x, w x / ρ x * ringDensity (2 * s) (x - a)) /
        ∫ x, w x / ρ x * ringDensity s (x - a))| ≤ C * δ

/-- `u.s8.ring`, Step 1, (8.10), §8.5: in a gauged square of side `4Ns` a positive
solution with zero flux in `{s/N < |y-a| < Ns}` is a multiple of `ρ` on the circle of radius `s`,
with a relative error of at most `5/N`; a solution in `B_{Ns}(a)` in the closed disk of radius `s`.
Proof without compactness: `ζ/∫ζψ_s` is bounded on `{s/N' ≤ |y-a| ≤ N's}` for `N' < N` near `N`
(`Good.HarnackGauged`), within `C(N)δ` of a function `h` with `|Δh| ≤ C(N)δ s⁻²`, which is glued
from the harmonic functions of Proposition 6.9 in small squares, and `Good.AveragesGauged` gives its
two means. Then the bound of `Bg.FourierCircle` for `N'`, since `4/(N'-1) < 5/N`. The paper argues
by compactness (difference V24). -/
def Good.Ring.Stmt : Prop :=
  ∀ N : ℝ, 8 ≤ N → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ)
    (e : Plane → Plane) (σ r δ : ℝ) (a : Plane) (s : ℝ), 0 < s →
    IsGaugedSquare η b ρ k e σ r δ a (4 * N * s) → δ ≤ δ₀ →
    (∀ w ∈ fluxSols η b (annulus a (s / N) (N * s)), ∃ c : ℝ, 0 < c ∧
      ∀ x, dist x a = s → |w x / (c * ρ x) - 1| ≤ 5 / N) ∧
    ∀ w ∈ posSols η b (ball a (N * s)), ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ closedBall a s, |w x / (c * ρ x) - 1| ≤ 5 / N

/-- (8.11), one step of the iteration in Step 3, §8.5, with a constant `C` which
does not depend on `N ≥ 8`. (i) For `v`, `w` positive with zero flux in `{dm < |y-a| < dp}`, and
good squares of the sides `4N·Ndm` and `4N·dp/N`, the oscillation of `v/w` in `{N dm ≤ |y-a| ≤
dp/N}` is at most `C/N` times its infimum, that is, times each of its values. (ii) The same in a
disk. The user takes `v = w₁ - m w₂`. Proof: `Good.Ring` for `v` and `w` on both circles, in the
smaller annuli `{s/N < |y-a| < Ns}`; `Good.Ranges`; and `Good.Comparison` for `v - λw` and `λw - v`
between the circles. For (ii) `Good.Ring` alone. -/
def Good.RatioStep.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 8 ≤ N → ∃ δ₀ ∈ Ioc (0 : ℝ) 1, ∀ (η : ℝ) (b : Drift) (a : Plane)
    (dp : ℝ), 0 < dp → IsGoodSomeLength η δ₀ b a (4 * N * (dp / N)) →
    (∀ dm : ℝ, 0 < dm → N * dm ≤ dp / N → IsGoodSomeLength η δ₀ b a (4 * N * (N * dm)) →
      ∀ v ∈ fluxSols η b (annulus a dm dp), ∀ w ∈ fluxSols η b (annulus a dm dp),
      ∀ x y u, N * dm ≤ dist x a → dist x a ≤ dp / N → N * dm ≤ dist y a → dist y a ≤ dp / N →
        N * dm ≤ dist u a → dist u a ≤ dp / N →
        v x / w x - v y / w y ≤ C / N * (v u / w u)) ∧
    ∀ v ∈ posSols η b (ball a dp), ∀ w ∈ posSols η b (ball a dp),
      ∀ x ∈ closedBall a (dp / N), ∀ y ∈ closedBall a (dp / N), ∀ u ∈ closedBall a (dp / N),
        v x / w x - v y / w y ≤ C / N * (v u / w u)

end PlanarDrift
