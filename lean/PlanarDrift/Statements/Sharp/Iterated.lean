module

public import PlanarDrift.Defs.SharpBlocks
public import PlanarDrift.Statements.Residual.Params
public import PlanarDrift.Statements.Sharp.Main

/-! Section 13, the steps of the law of the iterated logarithm Lemma 13.2, §13.2, and the
two-sided form of the covariance sums, §11.4. `Sharp.Iterated` itself is in
`Statements/Sharp/Main.lean`.

**Limits.** `n` is the exponent of the length `r = 2ⁿ`; everything after `AtAllLengths` is for fixed
`A`, `C_*`, `P`, `η`, so "for large `n`" may depend on them. The two statements on the sums of
covariances are uniform, for one length, in the setting `Standing` of Section 11.

**Support.** `ρ` is a radius with `supp φ ⊆ B_ρ`; it is a parameter of the finite sum `mainSum`.

**Measurability.** The `ξ_z` are bounded and determined by the drift in the halo
(`Residual.LocalField`), so all variances below are those of bounded measurable variables. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace PlanarDrift

/-! ### The parameters for large lengths -/

/-- The sizes of the parameters for large powers of two, §13.1: `g → 0`, `N` is smaller than every
power of `g⁻¹`, and `δ` than `g^{1/2-a}` for every `a > 0`. The rest is `Residual.IsRegular`, here
for every `ε` with one `η`.

Proof: `Residual.Params` for one `ε`, with `R = r = 2ⁿ ≥ η^{-2/5}`. The clauses which contain `ε`
(`g`, `g⁻¹`, `r₀`, `δ`) follow for every other `ε` and large `n` from `g_r⁻¹ = g₀⁻¹ + log r → ∞`. -/
def Sharp.Numbers.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 100 ≤ A → AtAllLengths μ Q A fun S =>
      ∀ ε K a : ℝ, 0 < ε → 0 < a → ∀ᶠ n : ℕ in atTop,
        Residual.IsRegular (S (2 ^ n)) C ε ∧ K ≤ (S (2 ^ n)).g ^ (-a) ∧
          K * (S (2 ^ n)).N ≤ (S (2 ^ n)).g ^ (-a) ∧
          K * (S (2 ^ n)).δ ≤ (S (2 ^ n)).g ^ (1 / 2 - a)

/-! ### The variance, Step 1 -/

/-- Step 3 of the proof of Lemma 11.8, §11.4, with the bound `g²` of the paper;
`Residual.CovTail` has only `g`. The proof is the same (`Proofs/Residual/CovTail`): in `tail_sum`
the sum is at most `K exp(2g⁻¹ - K⁻¹g⁻³)`. -/
def Sharp.CovTail.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S _ => ∀ p : Plane, ‖p‖ = 1 →
      ∑' z, {z | S.g ^ (-3 : ℝ) < ‖latticePoint z‖}.indicator
        (fun z => |cov[S.trueCell ω p 0, S.trueCell ω p z; S.μ]|) z ≤ S.g ^ 2

/-- (11.10), §11.4, on both sides, with Steps 2 and 3 of the same proof, as it is used
at §13.2: the sum of the covariances of the `ξ̂_z` is `η² Q_{r₀}` up to `g^{3/2}`. (The paper has `C
g²`.)

Proof: `Proofs/Residual/LeadingA/VarLocal.lean` without the sum over the block; `sum_box_le` in
`Block.lean` is one side, the other one is the same. `9 g⁻⁶ C g^{P/5}` is at most `g²`. Inputs:
`Residual.LocalField`, `Residual.Local`, `Residual.SumCov` (the value of the other sum), (P2), and
`Sharp.CovTail` as a hypothesis. -/
def Sharp.CovSum.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → Standing μ Q A fun S _ => ∀ p : Plane, ‖p‖ = 1 →
      |S.covSum ω p - S.η ^ 2 * runningStrength S.μ S.η S.r₀| ≤ S.g ^ (3 / 2 : ℝ)

/-- `η² Q_{r₀} = 4π ā_{r₀}² ĝ_{r₀} = (4π ā² + o(1)) g`, §13.2.

Proof: `r₀ → ∞`, so `ā_{r₀} → ā`; `|1/ĝ_{r₀} - 1/g_{r₀}| ≤ C g_{r₀}^{-9/10}` by `Flow.Running`, and
`1/g - 1/g_{r₀} = log(1/h) ≤ C log g⁻¹`. Close: `standing_strength` in
`Proofs/Residual/SumCov/Main.lean`. -/
def Sharp.Strength.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S =>
      ∀ ahom : ℝ, Tendsto (runningDiffusivity μ (S 1).η) atTop (𝓝 ahom) →
        Tendsto (fun n : ℕ => (S (2 ^ n)).η ^ 2 * runningStrength μ (S (2 ^ n)).η (S (2 ^ n)).r₀ /
          (S (2 ^ n)).g) atTop (𝓝 (4 * Real.pi * ahom ^ 2))

/-- §13.2: the variance of `S_r(φ)` is `h² ∑ φ(hy)²` times the sum of the covariances, up to
`O(h N³ δ²) = o(g)`.

Proof: the covariance of `ξ_y` and `ξ_{y+z}` does not depend on `y`, vanishes for `|z|_∞ > N`
(`cov_localCell_shift`, `cov_localCell_eq_zero` in `Proofs/Residual/LeadingA/Cells.lean`) and is at
most `C δ²`; `|φ(h(y+z)) - φ(hy)| ≤ C h N`; at most `C h⁻²` points `y` matter. -/
def Sharp.VarianceSum.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S =>
      ∀ φ : Plane → ℝ, IsTest univ φ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        |Var[(S (2 ^ n)).testSum ω φ; μ] -
          ((S (2 ^ n)).h ^ 2 * ∑ᶠ z : Fin 2 → ℤ, φ ((S (2 ^ n)).h • latticePoint z) ^ 2) *
            (S (2 ^ n)).covSum ω (EuclideanSpace.single 0 1)| ≤ ε * (S (2 ^ n)).g

/-- (13.5), §13.2: `g⁻¹ var[S_r(φ)] → 4π ā² ∫ φ²`.

Assembly from `Sharp.VarianceSum`, `Sharp.CovSum`, `Sharp.Strength`, `Bg.RiemannSum`,
`Sharp.Numbers`. -/
def Sharp.Variance.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S =>
      ∀ ahom : ℝ, Tendsto (runningDiffusivity μ (S 1).η) atTop (𝓝 ahom) →
      ∀ φ : Plane → ℝ, IsTest univ φ →
        Tendsto (fun n : ℕ => Var[(S (2 ^ n)).testSum ω φ; μ] / (S (2 ^ n)).g) atTop
          (𝓝 (4 * Real.pi * ahom ^ 2 * ∫ x, φ x ^ 2))

/-! ### The division into independent parts, Step 2 -/

/-- §13.2: the points near the boundaries of the blocks contribute `o(g^{1/2})` almost surely,
and `o(g)` to the variance; the two sums are in `L²`, being bounded and measurable.

Proof: at most `C h⁻² N/n` points `z` in the support are omitted, with terms of size at most `C h
δ`; so `N² ∑ b_z² ≤ C N³ δ² / n ≤ g^{1.005}`. The first assertion is `Sharp.LocalSums` (a
hypothesis). For the second one, the covariances vanish for `|z - z'|_∞ > N`. -/
def Sharp.Omitted.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S =>
      ∀ (φ : Plane → ℝ) (ρ : ℝ), IsTest univ φ → tsupport φ ⊆ Metric.ball 0 ρ →
        (∀ᵐ b ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          |(S (2 ^ n)).testSum ω φ b - (S (2 ^ n)).mainSum ω φ ρ b| ≤ ε * √(S (2 ^ n)).g) ∧
        (∀ᶠ n : ℕ in atTop, MemLp ((S (2 ^ n)).testSum ω φ) 2 μ ∧
          MemLp ((S (2 ^ n)).mainSum ω φ ρ) 2 μ) ∧
        Tendsto (fun n : ℕ => Var[fun b => (S (2 ^ n)).testSum ω φ b -
          (S (2 ^ n)).mainSum ω φ ρ b; μ] / (S (2 ^ n)).g) atTop (𝓝 0)

/-- §13.2: for large lengths the parts of `S_r'` in the blocks are independent, centered and at
most `C h n² δ ≤ g^{.55}`. After the division by the square root of the variance, which is at least
`c g^{1/2}`, the bound is `β ≤ g^{.04}`; the paper has `g^{.06}`, any positive power is enough.

Proof: `Residual.LocalField`; the halos of two inner blocks have a distance of at least `r₀ ≥ 1`,
and `Bg.SeparatedIndep`. Close: `iIndepFun_blocks` in `Proofs/Residual/LeadingB/Blocks.lean`; here
no classes are needed, because of the corridors. -/
def Sharp.Blocks.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S =>
      ∀ φ : Plane → ℝ, IsTest univ φ → ∀ᶠ n : ℕ in atTop,
        (∀ k, Measurable ((S (2 ^ n)).blockPart ω φ k)) ∧
        (∀ k b, |(S (2 ^ n)).blockPart ω φ k b| ≤ (S (2 ^ n)).g ^ (11 / 20 : ℝ)) ∧
        (∀ k, ∫ b, (S (2 ^ n)).blockPart ω φ k b ∂μ = 0) ∧
        iIndepFun (fun k => (S (2 ^ n)).blockPart ω φ k) μ

/-- `g⁻¹ var[S_r'] → 4π ā² ∫ φ²`, §13.2.

Assembly from `Sharp.Variance` and `Sharp.Omitted`, since the square root of the variance is a
seminorm. -/
def Sharp.MainVariance.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S =>
      ∀ ahom : ℝ, Tendsto (runningDiffusivity μ (S 1).η) atTop (𝓝 ahom) →
      ∀ (φ : Plane → ℝ) (ρ : ℝ), IsTest univ φ → tsupport φ ⊆ Metric.ball 0 ρ →
        Tendsto (fun n : ℕ => Var[(S (2 ^ n)).mainSum ω φ ρ; μ] / (S (2 ^ n)).g) atTop
          (𝓝 (4 * Real.pi * ahom ^ 2 * ∫ x, φ x ^ 2))

/-- (13.6) and (13.7), §13.2, for `λ = α (2 log g⁻¹)^{1/2}`, `0 < α < 2`, so that
`e^{-λ²/2} = g^{α²}`. The inequalities are multiplied by the square root of the variance.

Assembly from `Bg.TiltedTails`, `Sharp.Blocks`, `Sharp.MainVariance` and `Sharp.Numbers`: `β ≤ C
g^{1/20}`, and `β (1+λ)³ → 0`. The limit `ā` is at least `1/2`. -/
def Sharp.Tails.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S =>
      ∀ ahom : ℝ, Tendsto (runningDiffusivity μ (S 1).η) atTop (𝓝 ahom) →
      ∀ (φ : Plane → ℝ) (ρ : ℝ), IsTest univ φ → tsupport φ ⊆ Metric.ball 0 ρ →
        0 < ∫ x, φ x ^ 2 → ∀ α ∈ Ioo (0 : ℝ) 2, ∀ᶠ n : ℕ in atTop,
          μ {b | α * √(2 * Real.log (S (2 ^ n)).g⁻¹) * √Var[(S (2 ^ n)).mainSum ω φ ρ; μ] ≤
              |(S (2 ^ n)).mainSum ω φ ρ b|} ≤
            ENNReal.ofReal (6 * (S (2 ^ n)).g ^ (α ^ 2)) ∧
          ENNReal.ofReal ((S (2 ^ n)).g ^ (α ^ 2) *
              Real.exp (-(2 * (α * √(2 * Real.log (S (2 ^ n)).g⁻¹)))) / 6) ≤
            μ {b | (α * √(2 * Real.log (S (2 ^ n)).g⁻¹) - 2) *
              √Var[(S (2 ^ n)).mainSum ω φ ρ; μ] ≤ (S (2 ^ n)).mainSum ω φ ρ b}

/-! ### The conclusion, Step 3 -/

/-- §13.2: if `φ` vanishes near the origin, then the sums `S_r'` for the powers of a large power
of two are independent, apart from finitely many.

Proof: if `φ = 0` in `B_c`, then `S_r'` is determined by the drift in the annulus `cr/2 < |x| <
2ρr`, because the halos have the side `N h r`, and `N h → 0`. For `2^m > 8ρ/c` the annuli of two of
the lengths `2^{m(j+k)}` have a distance of at least one if `j` is large. `Bg.SeparatedIndep`. -/
def Sharp.FarScales.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S =>
      ∀ (φ : Plane → ℝ) (ρ c : ℝ), IsTest univ φ → tsupport φ ⊆ Metric.ball 0 ρ → 0 < c →
        (∀ x ∈ Metric.ball (0 : Plane) c, φ x = 0) → ∃ m j : ℕ, 1 ≤ m ∧
          (∀ k, Measurable ((S (2 ^ (m * (j + k)))).mainSum ω φ ρ)) ∧
          iIndepFun (fun k : ℕ => (S (2 ^ (m * (j + k)))).mainSum ω φ ρ) μ

/-- The upper bound in Lemma 13.2, §13.2, for every `φ`.

Assembly from `Sharp.Tails`, `Sharp.PowerSum`, `Sharp.MainVariance`, `Sharp.Omitted` and the lemma
of Borel and Cantelli. If `∫ φ² = 0`, then `S_r(φ) = 0`. -/
def Sharp.IteratedUpper.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S =>
      ∀ ahom : ℝ, Tendsto (runningDiffusivity μ (S 1).η) atTop (𝓝 ahom) →
      ∀ φ : Plane → ℝ, IsTest univ φ → ∀ᵐ b ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        |(S (2 ^ n)).testSum ω φ b| ≤
          (√(8 * Real.pi) * ahom * √(∫ x, φ x ^ 2) + ε) * (S (2 ^ n)).D

/-- The lower bound in Lemma 13.2, §13.2, for `φ` which vanish near the origin.

Assembly from `Sharp.Tails`, `Sharp.FarScales`, `Sharp.MainVariance`, `Sharp.Omitted` and the second
lemma of Borel and Cantelli (`measure_limsup_eq_one`): for `α < 1` the probabilities are at least `c
k^{-a}` with `a < 1` for the lengths `2^{m(j+k)}`. -/
def Sharp.IteratedLower.Stmt : Prop :=
  ∀ ω : Plane → ℝ, IsLatticeProfile ω →
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → AtAllLengths μ Q A fun S =>
      ∀ ahom : ℝ, Tendsto (runningDiffusivity μ (S 1).η) atTop (𝓝 ahom) →
      ∀ (φ : Plane → ℝ) (c : ℝ), IsTest univ φ → 0 < c →
        (∀ x ∈ Metric.ball (0 : Plane) c, φ x = 0) →
        ∀ᵐ b ∂μ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
          (√(8 * Real.pi) * ahom * √(∫ x, φ x ^ 2) - ε) * (S (2 ^ n)).D ≤
            |(S (2 ^ n)).testSum ω φ b|

end PlanarDrift
