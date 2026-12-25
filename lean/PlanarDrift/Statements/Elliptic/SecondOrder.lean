module

public import PlanarDrift.Defs.Running

/-! Section 7, Step 4 of the proof of Proposition 4.4, §7.9: the diffusivity at small lengths, to
the
second order in the drift. The first order is `BC.Diffusivity.Stmt` (Lemma 5.1 (ii)). -/

@[expose] public section

open MeasureTheory Set
open scoped Gradient

namespace PlanarDrift

/-- The matrix `S(z)` of §7.9: the average over a cell of `𝔼[b(y) ⊗ b(y+z)]`. -/
noncomputable def driftCorrelation (μ : Measure Drift) (i j : Fin 2) (z : Plane) : ℝ :=
  ∫ y in unitCell, ∫ b : Drift, b y i * b (y + z) j ∂μ

/-- The number `∑_{ij} ∫ ∂_i G(-z) z_j S_ij(rz) dz` of §7.9, where `G = yukawa 1` is the kernel of
`(1-Δ)⁻¹`. -/
noncomputable def dipole (μ : Measure Drift) (r : ℝ) : ℝ :=
  ∑ i, ∑ j, ∫ z, (∇ (yukawa 1) (-z)) i * z j * driftCorrelation μ i j (r • z)

/-- §7.9: for `ηr ≤ c`, `ā_r = 1 + (ηr)² dipole / 2` up to `C (ηr)³`.

Proof, in units of `r`, with `β = ηr b(r·)`, as for `BC.Diffusivity.Stmt`: `ā_r - 1` is half the
average over `x` of `𝔼[(𝖯h)(x)]` with `h = β·∇(G*f)`, `f(y) = β(y)·(y-x)`, and `|h(y)| ≤ C(ηr)²
(1+|y-x|)`. In the same way `|𝖯h(x) - (G*h)(x)| ≤ C(ηr)³`. In `(G*h)(x)` the function `h` is
evaluated at `x+w` and `f` at `x+w+z`, so that `f` contains the factor `w+z`; the part with `w`
vanishes, since `G` is even, and the integral of `G` is one. The integrand is periodic in `x` after
taking the expectation, by (P1). -/
def BC.SecondOrder.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ),
    IsDriftLaw μ Q → 0 < η → 0 < r → η * r ≤ c →
    |runningDiffusivity μ η r - 1 - (η * r) ^ 2 / 2 * dipole μ r| ≤ C * (η * r) ^ 3

/-- §7.9: `|dipole| ≤ C r⁻²`.

Proof: `S` is the average of the covariances plus the average of `m(y) ⊗ m(y+z)`, `m = 𝔼[b]`. The
first part vanishes for `r|z| > 1` (`Drift.Mean.Stmt`), and `|z||∇G(z)| ≤ C`. The second part is
bounded and periodic with mean zero, since `m` is periodic with mean zero. So it is `Δ²N` with a
bounded periodic function `N` (`Bg.PeriodicPoisson.Stmt`, twice), and four integrations by parts
give the bound. The paper uses a Fourier series (difference V23). -/
def BC.Dipole.Stmt : Prop :=
  ∃ C : ℝ, ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q r : ℝ), IsDriftLaw μ Q → 0 < r →
    |dipole μ r| ≤ C * (r ^ 2)⁻¹

/-- §7.9: `|ā_r - 1| ≤ C (η² + (ηr)³)` for `ηr ≤ c`. Proof: `BC.SecondOrder.Stmt` and
`BC.Dipole.Stmt`. -/
def BC.SmallLengths.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η r : ℝ),
    IsDriftLaw μ Q → 0 < η → 0 < r → η * r ≤ c →
    |runningDiffusivity μ η r - 1| ≤ C * (η ^ 2 + (η * r) ^ 3)

end PlanarDrift
