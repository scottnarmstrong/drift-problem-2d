module

public import PlanarDrift.Defs.Gauged
public import PlanarDrift.Defs.Particle
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-! The resolvents `P_r = (1+r²𝓛)⁻¹` in the plane (`x.model.res.kernel`, `u.model.res.*`,
`u.model.energy`; §1.4, §5.1, §7.3, §7.4).

**Constants.** The drift is `η b` with a measurable field `b`, `|b| ≤ 1`, given at every point; a
drift `b : Drift` is such a field (`Drift.measurable_coe`, `Drift.norm_value_le`). There is no
smallness of `η`. The constants depend on a bound `A` of `η r`, the size of the drift in units of
`r`, and on nothing else; so for a fixed `η` they hold for all `r ≤ A/η`, and for each `r` with some
`A`.

**Route.** `Born` and `Kernel` are estimates of the two series which define the kernel. They give
integrability and measurability everywhere below. `Solves` follows at the base length from the first
series and `Bg.YukawaConv`, and at all lengths since `u = P_r f` solves an equation at the base
length with the right side `f + const · u`. `Unique` gives all identities. No maximum principle is
needed except for the sign of the kernel at the base length.

What the particle needs (`Process.ResolventLaw`, `Process.ResolventC0`) follows from `Law`,
`Equation`, `Solves` and `Poly`; it is stated in `Statements/Process/Resolvent.lean`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-! ### The two series -/

/-- `x.model.res.kernel`: the series of `(θ+𝓛)⁻¹` at the base length, `θ ≥ 16 η²`, §5.1. Each
term is integrable in each variable, with a geometric bound, since `∫ |∇A| ≤ (π/2) θ^{-1/2}`
(`Bg.YukawaBasic`). The series converges at every pair of points, because the terms `n ≥ 1` are
bounded, and its sum is nonnegative for `x ≠ y`. Proof of the last clause: for `f ≥ 0` the function
`∑ₙ A(-ηb·∇A)ⁿf` is a bounded solution of `(θ+𝓛)u = f`, and `u₋ = 0` by testing with `u₋ e^{-c|x|}`;
the sum is continuous for `x ≠ y`. -/
def Resolvent.Born.Stmt : Prop :=
  ∀ (η θ : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < θ → 16 * η ^ 2 ≤ θ → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) →
    (∀ n, Measurable (Function.uncurry (bornTerm η b θ n))) ∧
    (∀ n x, Integrable (fun y => bornTerm η b θ n x y) ∧
      ∫ y, |bornTerm η b θ n x y| ≤ θ⁻¹ * (Real.pi / 8) ^ n) ∧
    (∀ n y, Integrable (fun x => bornTerm η b θ n x y) ∧
      ∫ x, |bornTerm η b θ n x y| ≤ θ⁻¹ * (Real.pi / 8) ^ n) ∧
    ∀ x y, Summable (fun n => bornTerm η b θ n x y) ∧
      (x ≠ y → 0 ≤ ∑' n, bornTerm η b θ n x y)

/-- `u.model.res.decay`: the kernel of `(θ+𝓛)⁻¹`, `θ = r⁻²`, has the bound of the kernel without a
drift, §5.1, with other constants. It has no dimension in the plane. All integrability and
the bounds of `ρ_r` follow from it.

Proof: at the base length use the weight `e^{c|x-y|}` in the series of `Resolvent.Born`; the terms
`n ≥ 1` are bounded. In the second series the kernel of `mB` has mass `m/(θ+m) < 1`, also with the
weight if `c` is small, and `B²` is bounded. -/
def Resolvent.Kernel.Stmt : Prop :=
  ∀ A : ℝ, ∃ C c : ℝ, 0 < c ∧ ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    Measurable (Function.uncurry (greenDensity η b (r ^ 2)⁻¹)) ∧
    ∀ x y, x ≠ y → greenDensity η b (r ^ 2)⁻¹ x y ≤
      ENNReal.ofReal (C * (1 + Real.posLog (r / ‖x - y‖)) * Real.exp (-(c * ‖x - y‖ / r)))

/-- `u.model.res.all`, `u.model.res.decay`, §1.4, §5.2: `P_r 1 = 1`, so
`resolventLaw η b r x` is a probability measure. It is measurable in `x`, and it has exponential
moments, which replaces the path estimate `|X_t - x| ≤ √2 |W_t| + η t`. Proof:
`∫ B(x,y) dy = 1/(θ+m)` from the first series, since the integral of `∇A` is zero, and the geometric
series; then `Resolvent.Kernel`. -/
def Resolvent.Law.Stmt : Prop :=
  ∀ A : ℝ, ∃ C c : ℝ, 0 < c ∧ ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    Measurable (resolventLaw η b r) ∧ ∀ x, IsProbabilityMeasure (resolventLaw η b r x) ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp (c * ‖y - x‖ / r)) ∂(resolventLaw η b r x) ≤ ENNReal.ofReal C

/-- `u.model.res.all`, the resolvent equation, §7.3: with `θ = (s/r)²`, `γ = 1-θ` one has
`P_r = θ P_s + γ P_s P_r = θ P_s + γ P_r P_s`, as measures. Iterated it is the series
`P_r = θ ∑ₖ γᵏ P_s^{k+1}` of §7.3. The first identity is also the one in `Process.ResolventC0`.
Proof: algebra of the second series, if both lengths have the same `m`; the kernel does not depend
on `m`, by the same algebra. Or from `Resolvent.Solves` and `Resolvent.Unique`. -/
def Resolvent.Equation.Stmt : Prop :=
  ∀ (η r s : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < s → s ≤ r → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ∀ x, resolventLaw η b r x = ENNReal.ofReal (s ^ 2 / r ^ 2) • resolventLaw η b s x +
        ENNReal.ofReal (1 - s ^ 2 / r ^ 2) • (resolventLaw η b s x).bind (resolventLaw η b r) ∧
      resolventLaw η b r x = ENNReal.ofReal (s ^ 2 / r ^ 2) • resolventLaw η b s x +
        ENNReal.ofReal (1 - s ^ 2 / r ^ 2) • (resolventLaw η b r x).bind (resolventLaw η b s)

/-! ### The equation -/

/-- `u.model.res.one`, `u.model.res.all`, §1.4, §7.8: `u = P_r f` is of class `C¹` and
solves `(1+r²𝓛)u = f`, written as `(r⁻²+𝓛)u = r⁻²f`. The function `f` may grow like `e^{c|x-z|/r}`,
for any point `z`; so polynomials are allowed, and for a bounded `f`, with `z = x`, one has
`|∇P_r f(x)| ≤ (C/r) sup |f|`. If `f` vanishes in `B_m(x)`, then `z = x` gives a factor `e^{-cm/r}`.

Integrability: `Resolvent.Kernel`. Proof: `(r⁻²+m+𝓛)u = r⁻²f + mu` with `m = 16η²`, and at this
length `u = A(…) - A(ηb·∇u)`, a contraction for `∇u` in the supremum norm with the weight;
`Bg.YukawaConv` gives `C¹` and the weak equation. -/
def Resolvent.Solves.Stmt : Prop :=
  ∀ A : ℝ, ∃ C c : ℝ, 0 < c ∧ ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ (f : Plane → ℝ) (z : Plane) (B : ℝ),
    AEStronglyMeasurable f volume → (∀ᵐ x, |f x| ≤ B * Real.exp (c * ‖x - z‖ / r)) →
    (∀ x, Integrable f (resolventLaw η b r x)) ∧
    ContDiff ℝ 1 (resolventMean η b r f) ∧
    (∀ x, |resolventMean η b r f x| ≤ C * B * Real.exp (c * ‖x - z‖ / r) ∧
      ‖∇ (resolventMean η b r f) x‖ ≤ C / r * B * Real.exp (c * ‖x - z‖ / r)) ∧
    IsWeakDriftSol univ η b (r ^ 2)⁻¹ (fun x => (r ^ 2)⁻¹ * f x) (resolventMean η b r f)
      (∇ (resolventMean η b r f))

/-- `u.model.energy`, `u.model.res.one`: a weak solution of `(1+r²𝓛)u = 0`, or of `(1+r²𝓛*)u = 0`,
in the plane which grows at most like `e^{c|x-z|/r}` is zero. (For `η = 0` the function `e^{x₁/r}`
is a solution, so `c < 1`.) It identifies `P_r f` and `ρ_r` with any other solution.

Proof for `𝓛`: with a cutoff `χ` at the distance `R`, `(r⁻²+𝓛)(χu)` lives in an annulus, and its
norm is at most `C e^{cR/r}` by the inequality of Caccioppoli; the maximum principle in a large disk
(`Good.MaxPrinciple`) and the decay of the kernel give `u = 0`. For `𝓛*` pair with `P_r f`,
`f ∈ C_c^∞`, which decays with its gradient by `Resolvent.Solves`. -/
def Resolvent.Unique.Stmt : Prop :=
  ∀ A : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ∀ (u : Plane → ℝ) (p : Plane → Plane) (z : Plane) (B : ℝ), IsH1Loc univ u p →
    (∀ᵐ x, |u x| ≤ B * Real.exp (c * ‖x - z‖ / r)) →
    IsWeakDriftSol univ η b (r ^ 2)⁻¹ 0 u p ∨ IsWeakAdjointSol univ η b (r ^ 2)⁻¹ 0 u p →
    u =ᵐ[volume] 0

/-! ### Polynomials -/

/-- `u.model.res.poly`, §5.1, §7.4, §12.4: `P_r(φ + r²𝓛φ) = φ` for functions of
class `C²` of polynomial growth; here `-𝓛φ = generator η b φ`. The other clauses are the cases
`φ(y) = yᵢ`, `(p·(y-z))²` and `|y-z|²`; they replace Itô's formula. For `z = x` the last one is
`𝐄ˣ|X_T-x|² = 4r² - 2r² 𝐄ˣ[ηb(X_T)·(X_T-x)]`, §5.1. All integrands have polynomial growth, so they
are integrable by `Resolvent.Law`. Proof: `φ` solves the equation with the right side `φ + r²𝓛φ`,
and `Resolvent.Unique` applies. -/
def Resolvent.Poly.Stmt : Prop :=
  ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    (∀ (φ : Plane → ℝ) (B : ℝ) (n : ℕ), ContDiff ℝ 2 φ →
      (∀ y, |φ y| + ‖∇ φ y‖ + |Δ φ y| ≤ B * (1 + ‖y‖) ^ n) → ∀ x,
      Integrable φ (resolventLaw η b r x) ∧ Integrable (generator η b φ) (resolventLaw η b r x) ∧
      ∫ y, φ y ∂(resolventLaw η b r x) =
        φ x + r ^ 2 * ∫ y, generator η b φ y ∂(resolventLaw η b r x)) ∧
    (∀ x z, ∫ y, (y - z) ∂(resolventLaw η b r x) =
      x - z - (r ^ 2 * η) • resolventMean η b r b x) ∧
    (∀ p x z : Plane, ∫ y, ⟪p, y - z⟫ ^ 2 ∂(resolventLaw η b r x) =
      ⟪p, x - z⟫ ^ 2 + 2 * r ^ 2 * ‖p‖ ^ 2 -
        2 * r ^ 2 * η * ∫ y, ⟪p, b y⟫ * ⟪p, y - z⟫ ∂(resolventLaw η b r x)) ∧
    ∀ x z : Plane, ∫ y, ‖y - z‖ ^ 2 ∂(resolventLaw η b r x) =
      ‖x - z‖ ^ 2 + 4 * r ^ 2 -
        2 * r ^ 2 * η * ∫ y, ⟪b y, y - z⟫ ∂(resolventLaw η b r x)

/-! ### Symmetries and units -/

/-- `u.model.res.sym`, §5.2, §7.2, §7.6, §12.4, and the units of §5.1, §7.3: the map
`y ↦ z + S O y`, with `S > 0` and a linear isometry `O`, carries the resolvent of the drift
`(Sη, Oᵗb(z + S O ·))` at the length `r/S` to that of `(η, b)` at the length `r`. The cases are
shifts (`S = 1`, `O = 1`), the symmetries of (P3), and the change of units. For a drift use
`Drift.ofField_ae_eq` and `greenDensity_congr`. Proof: change of variables in the two series. -/
def Resolvent.Affine.Stmt : Prop :=
  ∀ (η r S : ℝ) (b b' : Plane → Plane) (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane), 0 < r → 0 < S →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → b' = (fun y => O.symm (b (z + S • O y))) →
    (∀ (θ : ℝ) (x y : Plane), 0 < θ →
      greenDensity η b θ (z + S • O x) (z + S • O y) = greenDensity (S * η) b' (S ^ 2 * θ) x y) ∧
    ∀ x, resolventLaw η b r (z + S • O x) =
      (resolventLaw (S * η) b' (r / S) x).map fun y => z + S • O y

end PlanarDrift
