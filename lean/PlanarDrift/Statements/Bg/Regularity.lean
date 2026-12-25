module

public import PlanarDrift.Defs.Coarse
public import PlanarDrift.Defs.Gauge

/-! Background on regularity in the plane: `b.sobolev.w11` (§10.1), `b.interior.continuity`
(§6.4), `b.local.max` and `b.hoelder.classical` (§6.4, §9.2, §9.3), `b.harnack.classical`
(§9.2, §10.1, §10.2), `b.riesz.holder` (§10.4).

The paper quotes Theorems 8.20 and 8.24 of Gilbarg and Trudinger. The statements here are for the
plane only and have short proofs there (`docs/design.md`, D8): hole filling for the Hölder bound, a
circle on which the logarithm has a small oscillation and the maximum principle for Harnack's
inequality. The constants depend on the ellipticity and on the bound for the drift, in units of the
square or the disk. This is what the users need: they apply the statements for one fixed drift, or
at lengths of order `η⁻¹`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- `b.sobolev.w11`: Sobolev's inequality of `W^{1,1}` in `L²`, for `H¹₀(U)`. The right side may be
infinite. Port of `eLpNorm_le_grad_one` of an earlier project; for
test functions it is `eLpNorm_le_eLpNorm_fderiv_one` of Mathlib. -/
def Bg.SobolevW11.Stmt : Prop :=
  ∃ C : ℝ, ∀ (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane), IsOpen U → IsH10 U u p →
    eLpNorm u 2 (volume.restrict U) ≤ ENNReal.ofReal C * eLpNorm p 1 (volume.restrict U)

/-- `b.sobolev.w11`, addition: `H¹` of a square is contained in every `L^q`, `q < ∞`; `q = 4` at
§6.4 and for the products in Section 6. -/
def Bg.H1Lp.Stmt : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∃ C : ℝ, ∀ (z : Plane) (l : ℝ) (u : Plane → ℝ) (p : Plane → Plane), 0 < l →
    IsH1 (openSquare z l) u p →
    eLpNorm (fun x => u x - ⨍ y in openSquare z l, u y) (ENNReal.ofReal q)
      (volume.restrict (openSquare z l)) ≤
        ENNReal.ofReal (C * l ^ (2 / q)) * eLpNorm p 2 (volume.restrict (openSquare z l))

/-- `b.interior.continuity`, §6.4. Solutions of `-∇·(𝐚∇u) = ∇·g + q` with `g ∈ L^P`, `P > 2`, and
`q ∈ L²` have a continuous version, with a Hölder bound in the square of half the side. `α` and `C`
depend on the ellipticity `λ` and on `P` only. The norms are not averages; the powers of `l` make
the statement invariant under scaling.

Proof: test with `(u-c)ζ²`. By Poincaré's inequality in the shell the energy `D(s)` in the square of
side `s` satisfies `D(s) ≤ θ D(3s) + C s^{2-4/P} ‖g‖² + C s² ‖q‖²`, so it decays like a power, and
Campanato's lemma applies. An earlier project has the case of constant `ρ` and a bounded source. -/
def Bg.InteriorHolder.Stmt : Prop :=
  ∀ lam P : ℝ, 0 < lam → lam ≤ 1 → 2 < P → ∃ α C : ℝ, 0 < α ∧ α < 1 ∧
    ∀ (U : Set Plane) (ρ k u q : Plane → ℝ) (p g : Plane → Plane), IsOpen U → IsCoeff U ρ k →
    (∀ᵐ x ∂volume.restrict U, lam ≤ ρ x ∧ ρ x ≤ lam⁻¹ ∧ |k x| ≤ lam⁻¹) → IsH1Loc U u p →
    (∀ z l, closure (openSquare z l) ⊆ U →
      MemLp g (ENNReal.ofReal P) (volume.restrict (openSquare z l)) ∧
      MemLp q 2 (volume.restrict (openSquare z l))) →
    IsWeakSol U ρ k g q p →
    ∃ v : Plane → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
      ∀ (z : Plane) (l N : ℝ), 0 < l → closure (openSquare z l) ⊆ U →
        N = √(∫ x in openSquare z l, ‖p x‖ ^ 2) + l * √(∫ x in openSquare z l, q x ^ 2) +
          l ^ (1 - 2 / P) *
            (eLpNorm g (ENNReal.ofReal P) (volume.restrict (openSquare z l))).toReal →
        ∀ x ∈ openSquare z (l / 2), ∀ y ∈ openSquare z (l / 2),
          |v x - v y| ≤ C * N * (‖x - y‖ / l) ^ α ∧
          |v x| ≤ C * (l⁻¹ * √(∫ x' in openSquare z l, u x' ^ 2) + N)

/-- `b.hoelder.classical` and `b.local.max`. The same for the equation `-∇·(∇u + u b₁) + b₂·∇u = f`
with bounded fields: `b₁ = 0` for `𝓛`, `b₂ = 0` for `𝓛*`. The constants depend on a bound `A` for
the drift in units of the square. The right side contains `u` in `L²`, not its gradient.

Proof: `Bg.InteriorHolder` with `ρ = 1`, `k = 0`, `g = u b₁`, `q = f - b₂·∇u`, the inequality of
Caccioppoli and `Bg.H1Lp`. -/
def Bg.DriftHolder.Stmt : Prop :=
  ∀ A : ℝ, ∃ α C : ℝ, 0 < α ∧ α < 1 ∧
    ∀ (U : Set Plane) (b₁ b₂ p : Plane → Plane) (u f : Plane → ℝ) (B : ℝ), IsOpen U →
    AEStronglyMeasurable b₁ (volume.restrict U) → AEStronglyMeasurable b₂ (volume.restrict U) →
    (∀ᵐ x ∂volume.restrict U, ‖b₁ x‖ ≤ B ∧ ‖b₂ x‖ ≤ B) → IsH1Loc U u p →
    (∀ z l, closure (openSquare z l) ⊆ U → MemLp f 2 (volume.restrict (openSquare z l))) →
    (∀ φ, IsTest U φ →
      ∫ x in U, (⟪p x + u x • b₁ x, ∇ φ x⟫ + ⟪b₂ x, p x⟫ * φ x) = ∫ x in U, f x * φ x) →
    ∃ v : Plane → ℝ, ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧
      ∀ (z : Plane) (l N : ℝ), 0 < l → closure (openSquare z l) ⊆ U → B * l ≤ A →
        N = l⁻¹ * √(∫ x in openSquare z l, u x ^ 2) + l * √(∫ x in openSquare z l, f x ^ 2) →
        ∀ x ∈ openSquare z (l / 2), ∀ y ∈ openSquare z (l / 2),
          |v x| ≤ C * N ∧ |v x - v y| ≤ C * N * (‖x - y‖ / l) ^ α

/-- `b.harnack.classical`, (9.9), for nonnegative solutions of `𝓛*w = 0`, that is, of `∇·(∇w
+ w β) = 0`. All uses in the paper are for this equation: §9.2, §10.1, §10.2. `A` bounds the drift
in units of the disk; the paper has `β = ηb` and `r ≤ Aη⁻¹`. The inequality holds for almost all
pairs of points, hence for all of them for the continuous version of `Bg.DriftHolder`.

Proof: the energy of `log (w + ε)` is bounded, so there is a circle on which it oscillates by at
most `C`. The logarithm satisfies the maximum and the minimum principle up to a multiple of `B R`,
and this carries the bound to the disk. -/
def Bg.Harnack.Stmt : Prop :=
  ∀ A : ℝ, ∃ C : ℝ, ∀ (z : Plane) (R B : ℝ) (β p : Plane → Plane) (w : Plane → ℝ), 0 < R →
    B * R ≤ A → AEStronglyMeasurable β (volume.restrict (Metric.ball z (2 * R))) →
    (∀ᵐ x ∂volume.restrict (Metric.ball z (2 * R)), ‖β x‖ ≤ B ∧ 0 ≤ w x) →
    IsH1Loc (Metric.ball z (2 * R)) w p →
    (∀ φ, IsTest (Metric.ball z (2 * R)) φ →
      ∫ x in Metric.ball z (2 * R), ⟪p x + w x • β x, ∇ φ x⟫ = 0) →
    ∀ᵐ x ∂volume.restrict (Metric.ball z R), ∀ᵐ y ∂volume.restrict (Metric.ball z R),
      w x ≤ C * w y

/-- `b.riesz.holder`, §10.4. A field with compact support is Hölder continuous with the
exponent `1 - 2/P`, which is `.99` for `P = 200`, if its divergence and its curl are in `L^P`. The
user cuts off the residual, which is of class `C¹`.

Proof: with `K(y) = y/(2π|y|²)` one has `F = K * ∇·F + J (K * curl F)`, and `|K(x-y) - K(x'-y)| ≤ C
|x-x'|/(|x-y||x'-y|)`; then Hölder's inequality. The kernel does not occur in the statement. -/
def Bg.FieldHolder.Stmt : Prop :=
  ∀ P : ℝ, 2 < P → ∃ C : ℝ, ∀ F : Plane → Plane, ContDiff ℝ 1 F → HasCompactSupport F →
    ∀ x x', ‖F x - F x'‖ ≤ C * ‖x - x'‖ ^ (1 - 2 / P) *
      ((eLpNorm (divergence F) (ENNReal.ofReal P) volume).toReal +
        (eLpNorm (curl F) (ENNReal.ofReal P) volume).toReal)

end PlanarDrift
