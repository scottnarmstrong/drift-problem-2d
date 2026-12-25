module

public import PlanarDrift.Statements.Model.Killed

/-! The gauge for one drift: the density `ρ_r`, the residual `𝐞_r` and the stream function `k_r`
(`x.model.density`, `x.model.gauge`, `u.model.res.sym`, `u.model.cov.decay`; §3.1, §5.1,
§5.2, §6.1).

The paper needs for each realization that `ρ_r`, `1/ρ_r` and `k_r` are bounded, at every length. It
holds with constants which depend on a bound `A` of `ηr` only. No
estimate of the proof of Theorems A and B may use these constants, except at lengths of order `1/η`.

The identities (3.3) and (3.4) belong to part Elliptic (Lemma 3.1); that a product of a
function in `H¹_loc` with `ρ_r^{±1}` is in `H¹_loc` is `Good.GaugeProduct`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- `x.model.density`, §3.1: `∫ ρ_r f = ∫ P_r f`, for all measurable `f ≥ 0`, and for all integrable
`f`, which is the extension by truncation of §5.2. For a field apply it to the components. Proof:
`ρ_r(y) = r⁻² ∫ G(x,y) dx` by definition, and it is finite (`Resolvent.Kernel`); Tonelli and Fubini.
-/
def Gauge.Duality.Stmt : Prop :=
  ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    (∀ f : Plane → ℝ≥0∞, Measurable f →
      ∫⁻ x, ∫⁻ y, f y ∂(resolventLaw η b r x) = ∫⁻ y, ENNReal.ofReal (density η b r y) * f y) ∧
    ∀ f : Plane → ℝ, Integrable f →
      (∀ᵐ x, Integrable f (resolventLaw η b r x)) ∧ Integrable (resolventMean η b r f) ∧
      ∫ x, resolventMean η b r f x = ∫ y, density η b r y * f y

/-- `x.model.density`, §3.1, §6.1: the density is continuous, it lies between positive
constants, it is in `H¹_loc`, and it is a weak solution of `(1+r²𝓛*)ρ = 1`, written as
`(r⁻²+𝓛*)ρ = r⁻²`. By `Resolvent.Unique` it is the only bounded solution.

Proof. Upper bound: integrate `Resolvent.Kernel` over `x`. Lower bound: the kernel is at least its
first term, the kernel of `(θ+m+𝓛)⁻¹` at the base length, and by `Resolvent.Born` its integral over
`x` is at least `(θ+m)⁻¹(1 - ∑_{n≥1}(π/8)ⁿ) > (3(θ+m))⁻¹`. The equation is `Gauge.Duality` for
`f = φ + r²𝓛φ` with `Resolvent.Poly`; first in the sense of distributions, and since `ρ` is bounded,
in `H¹_loc` by an energy estimate for `ρ = 1 + r²∇·(G_r * (ηρb))`, `Bg.YukawaConv`. -/
def Gauge.Density.Stmt : Prop :=
  ∀ A : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    Continuous (density η b r) ∧ (∀ y, C⁻¹ ≤ density η b r y ∧ density η b r y ≤ C) ∧
    ∃ p, IsH1Loc univ (density η b r) p ∧
      IsWeakAdjointSol univ η b (r ^ 2)⁻¹ (fun _ => (r ^ 2)⁻¹) (density η b r) p

/-- `x.model.gauge`, §3.1, §5.1, §6.1: for each drift `𝐞_r` is of class `C¹`, so the formula
for `k_r` has a meaning (rule J), `𝐞_r`, `∇𝐞_r` and `k_r` are bounded, and `k_r ∈ H¹_loc`. Proof:
`𝐞_r` is the convolution of the bounded field `ηρb` with the integrable kernel `G_r`, whose gradient
is integrable (`Bg.YukawaConv` for the components, in units of `r`). For `H¹_loc`: `k_r` is a weak
solution of `(1-r²Δ)k = r² curl(ηρb)`, so the energy estimate of `Gauge.Density` applies; `W^{1,4}`
is not needed. -/
def Gauge.Residual.Stmt : Prop :=
  ∀ A : ℝ, ∃ C : ℝ, ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ContDiff ℝ 1 (residual η b r) ∧
    (∀ x, ‖residual η b r x‖ ≤ C * η ∧ ‖fderiv ℝ (residual η b r) x‖ ≤ C * η / r) ∧
    Continuous (stream η b r) ∧ (∀ x, |stream η b r x| ≤ C * (η * r)) ∧
    ∃ p, IsH1Loc univ (stream η b r) p

/-- `u.model.res.sym` for the gauge, §5.1, §6.1, §12.4: the map `y ↦ z + S O y` as
in `Resolvent.Affine`. For `O = 1` and `z = 0` this says that the gauge in units of `S` is
`ρ_r(S·)`, `k_r(S·)`, `S𝐞_r(S·)`. The number `σ` is the determinant of `O`: one for rotations, minus
one for reflections, where `k_r` changes its sign. Proof: `Resolvent.Affine` and change of
variables. -/
def Gauge.Affine.Stmt : Prop :=
  ∀ (η r S σ : ℝ) (b b' : Plane → Plane) (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane), 0 ≤ η → 0 < r →
    0 < S → Measurable b → (∀ x, ‖b x‖ ≤ 1) → b' = (fun y => O.symm (b (z + S • O y))) →
    (∀ p, rot (O p) = σ • O (rot p)) → ∀ y,
      density (S * η) b' (r / S) y = density η b r (z + S • O y) ∧
      residual (S * η) b' (r / S) y = S • O.symm (residual η b r (z + S • O y)) ∧
      stream (S * η) b' (r / S) y = σ * stream η b r (z + S • O y)

/-- `u.model.cov.decay`, §5.2, §7.8: at the point `x` the fields depend on the drift outside
`B_m(x)` only through a term of order `e^{-cm/r}`. This takes the place of the localized field
`𝐝_m`: a functional of `b` is compared with its value at `b 1_{B_m(x)}`, which is determined by the
drift in the disk. The constants depend on a bound of `ηr`; at larger lengths Proposition 4.5 is the
useful bound.

Proof. For `P_r`: both laws are at least the killed law of the disk, `Killed.Local`, `Killed.Order`,
and `Killed.Decay`; for the gradient use the equation of the difference in `B_{r∧m}(x)`. For `P_r b`
split `b' - b`, which vanishes in the disk, and use `Resolvent.Law`. For `ρ_r`: the difference `v`
of the densities satisfies `(r⁻²+𝓛*)v = η∇·((b-b')ρ')`, so `v(y) = -η∫ ∇_x G(x,y)·(b-b')ρ' dx`, and
`∇_x G(x,y)` is integrable with a weight `e^{c|x-y|/r}` away from `y`, by the inequality of
Caccioppoli and `Resolvent.Kernel`. Then `𝐞_r` and `k_r` by the decay of `G_r` and `∇G_r`. -/
def Gauge.Local.Stmt : Prop :=
  ∀ A : ℝ, ∃ C c : ℝ, 0 < c ∧ ∀ (η r : ℝ) (b b' : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → Measurable b' → (∀ x, ‖b' x‖ ≤ 1) →
    ∀ (x : Plane) (m : ℝ), 0 ≤ m → (∀ᵐ y ∂volume.restrict (Metric.ball x m), b y = b' y) →
    (∀ (f : Plane → ℝ) (B : ℝ), AEStronglyMeasurable f volume → (∀ᵐ y, |f y| ≤ B) →
      |resolventMean η b r f x - resolventMean η b' r f x| ≤
        C * B * Real.exp (-(c * m / r)) ∧
      ‖∇ (resolventMean η b r f) x - ∇ (resolventMean η b' r f) x‖ ≤
        C / r * B * Real.exp (-(c * m / r))) ∧
    ‖resolventMean η b r b x - resolventMean η b' r b' x‖ ≤ C * Real.exp (-(c * m / r)) ∧
    |density η b r x - density η b' r x| ≤ C * Real.exp (-(c * m / r)) ∧
    ‖residual η b r x - residual η b' r x‖ ≤ C * η * Real.exp (-(c * m / r)) ∧
    |stream η b r x - stream η b' r x| ≤ C * (η * r) * Real.exp (-(c * m / r))

end PlanarDrift
