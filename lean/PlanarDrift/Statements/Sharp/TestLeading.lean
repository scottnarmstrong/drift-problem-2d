module

public import PlanarDrift.Statements.Sharp.Test
public import PlanarDrift.Statements.Sharp.Hoeffding

/-! Section 13, Lemma 13.1, Step 3, §13.1: the integral of `φ 𝐞·p` is `S_r(φ) + o(g^{1/2})`.
The chain is `∫φ 𝐞·p → h∫ẽ·𝓑(φ(h·)p) → ∫f̂·φp → ∫f̂·φp - 𝔼[…] → S_r(φ)`, one statement for each
arrow, and the four are independent. `∫f̂·ψ` is `Scales.leading ω b ψ`. The null sets depend on
`φ`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- §13.1: the change to units of `r₀` and the operator `𝓑`. The residual `ẽ` is at most `δ`
in the part of the plane which matters. The number `C` depends on `φ` and `K` only.

Proof: `x = h y`, where `r 𝐞_{r₀}(r h y) = h⁻¹ ẽ(y)`; `𝓑ψ - ψ` contains two derivatives of `φ(h
·)`, so it is at most `C h²`, and vanishes for `|h y| > K`; the area is at most `C h⁻²`. -/
def Sharp.Test.TestOperator.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (K : ℝ), IsTest (Metric.ball 0 K) φ → ∃ C : ℝ, 0 < C ∧
    ∀ (S : Scales) (b : Drift) (δ : ℝ), 0 ≤ δ → 0 < S.η → 0 < S.r → 0 < S.r₀ →
      S.σ ∈ Icc (1 / 2 : ℝ) 2 → (∀ y, ‖S.h • y‖ < K → ‖S.trueField b y‖ ≤ δ) →
      |(∫ x, φ x * ⟪rescale 0 S.r (S.r • residual S.η b S.r₀) x, unitX⟫) -
          S.h * S.trueInt (fun y => φ (S.h • y) • unitX) b| ≤ C * (S.h * δ)

/-- §13.1: almost surely the true residual may be replaced by the local ones, up to
`o(g^{1/2})`.

Proof: `φ(h·)p = ∑_z ω_z φ(h·) p`, a sum of at most `C h⁻²` terms with a norm at most `C` in `C²`;
by `Residual.Local`, for all `r ≥ η^{-2/5}` (`R = r` in `Standing`), the difference is at most `C
h⁻¹ g^{P/5}` in `L²(μ)`; Chebyshev's inequality at the level `g`, `P ≥ 101`, `Sharp.PowerSum`,
Borel and Cantelli. The lemmas on the decomposition are in `Proofs/Residual/LeadingB` (`cellFun`,
`near`, `sum_cellFun`, `leading_eq_sum`), there for functions supported in a disk of radius `2t ≤
2`. -/
def Sharp.Test.TrueLeading.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S => ∀ φ : Plane → ℝ, IsTest univ φ →
      ∀ᵐ b ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        |(S (2 ^ n)).h * (S (2 ^ n)).trueInt (fun y => φ ((S (2 ^ n)).h • y) • unitX) b -
            (S (2 ^ n)).leading ω b (fun x => φ x • unitX)| ≤ ε * √(S (2 ^ n)).g

/-- §13.1, from §11.4: the expectation of `∫f̂·φp` is at most `C(hδ + g)`. This is sharper
than `Residual.Mean`, which gives `g^{1/2} t/2` only; `C` may depend on `η`, `φ` and all constants.

Proof: that of `Residual.Mean`, `Proofs/Residual/LeadingB/MeanMain.lean`, up to its last step
(`arith_mean`): the error of `Residual.Local` is at most `C h⁻¹ g^{P/5} ≤ g`, and the main term is
`h ∫𝔼[ẽ]·𝓑(φ(h·)p)`, at most `C h (C_* g_{r₀})^{1/2} ≤ C h δ` by `abs_integral_periodic_le`. The
support of `φ` is any disk, instead of radius `2t ≤ 2`. -/
def Sharp.Test.LeadingMean.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S => ∀ φ : Plane → ℝ, IsTest univ φ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        |∫ b, (S (2 ^ n)).leading ω b (fun x => φ x • unitX) ∂μ| ≤
          C * ((S (2 ^ n)).h * (S (2 ^ n)).δ + (S (2 ^ n)).g)

/-- §13.1: in the centered sum `φ(h·)` may be replaced by `φ(hz)` on the support of `ω_z`.

Proof: `Sharp.LocalSums` with `X_z = h ∫ê_z·𝓑(ω_z (φ(h·) - φ(hz)) p)`, which is at most `C h² δ`
by `Residual.LocalField`, for the `C h⁻²` points `z` near the support of `φ(h ·)`,
`Sharp.Test.Numbers`; both sums are finite. -/
def Sharp.Test.Frozen.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ A : ℝ, 100 ≤ A →
    AtAllLengths μ Q A fun S => ∀ φ : Plane → ℝ, IsTest univ φ →
      ∀ᵐ b ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        |(S (2 ^ n)).leading ω b (fun x => φ x • unitX) -
            (∫ d, (S (2 ^ n)).leading ω d (fun x => φ x • unitX) ∂μ) -
            (S (2 ^ n)).testSum ω φ b| ≤ ε * √(S (2 ^ n)).g

end PlanarDrift
