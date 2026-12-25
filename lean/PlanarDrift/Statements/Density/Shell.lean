module

public import PlanarDrift.Defs.Shell

/-! Subsection 9.3, one shell (§9.3): Lemma 9.6, the event `𝒢` and the variables `Y`,
`Z̄` of the proof of Proposition 9.7, the proposition, and the independence of the shells.

`g = shellCoupling η Q j`, `r = shellRadius η Q j`, `r' = shellRadius η Q (j+1)`; the other lengths
are in `Defs/Shell.lean`. "`g_{r_j}⁻⁵ r_{j+1} ≤ R`" is a hypothesis of the proposition and of each
fact which uses `𝒮(R)`. Constants depend on the law only, unless the statement says more. -/

@[expose] public section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal

namespace PlanarDrift

/-! ### Lengths and weights -/

/-- `x.s910.shells`, §9.3: arithmetic of the lengths of a shell, if the
coupling `g_1` is small. (i) `r_j` is a power of two, `r_j ≥ g^{-10}/2`,
`r_{j+1}/r_j ∈ [g^{-10}, 2g^{-10})`. (ii) `r_j = 2^i h`, and `16 h` divides `r_j`;
`g⁴ r_j/2 < h ≤ g⁴ r_j`. (iii) All lengths between `g⁵ r_j`, which is at least `g^{-5}/2`, and
`g^{-5} r'` have couplings in `[g/2, 2g]`. (iv) The number of octaves is at most `C log g⁻¹`. (v)
The scales `s_i`, `ℓ_i`, `i < m`, are an octave for every `R ≥ g^{-5} r'`, and `s_i`, `d`, `S` are
at most `g^{-5} r'`, `g⁻¹ r' ≤ s_m < 2 g⁻¹ r'`. (vi) The disks in Lemma 9.1 lie in `B_d`.
(vii) The lengths tend to infinity. Proof: `Density.Coupling.Stmt` and
`Density.CouplingLength.Stmt` (`t g_t^{10}` is increasing). -/
def Density.ShellLengths.Stmt : Prop :=
  ∃ C γ : ℝ, 0 < γ ∧ ∀ η Q : ℝ, 0 < η → 0 < Q → coupling η Q 1 ≤ γ →
    Filter.Tendsto (shellRadius η Q) Filter.atTop Filter.atTop ∧
    (∀ j i : ℕ, j + 2 ≤ i → ∀ x ∈ shell η Q j, ∀ y ∈ shell η Q i, 1 ≤ dist x y) ∧
    ∀ (j : ℕ) (g r r' h d S : ℝ) (m : ℕ), g = shellCoupling η Q j → r = shellRadius η Q j →
      r' = shellRadius η Q (j + 1) → h = shellTile η Q j → d = shellOuter η Q j →
      S = shellLength η Q j → m = shellOctaves η Q j →
      (∃ i : ℕ, r = 2 ^ i) ∧ g ^ (-10 : ℝ) / 2 ≤ r ∧ g ^ (-10 : ℝ) * r ≤ r' ∧
        r' < 2 * g ^ (-10 : ℝ) * r ∧
      (∃ i : ℕ, 4 ≤ i ∧ r = 2 ^ i * h) ∧ g ^ 4 * r / 2 < h ∧ h ≤ g ^ 4 * r ∧
      (∀ t ∈ Icc (g ^ 5 * r) (g ^ (-5 : ℝ) * r'),
        g / 2 ≤ coupling η Q t ∧ coupling η Q t ≤ 2 * g) ∧
      (m : ℝ) ≤ C * Real.log g⁻¹ ∧ g⁻¹ * r' ≤ shellOctave η Q j m ∧
      shellOctave η Q j m < 2 * g⁻¹ * r' ∧ d ≤ S ∧ S ≤ g ^ (-5 : ℝ) * r' ∧
      ∀ R : ℝ, g ^ (-5 : ℝ) * r' ≤ R → ∀ i < m, ∃ K : ℝ,
        IsOctave η Q R (shellGauge η Q j i) K (shellOctave η Q j i) ∧
          ∀ a : Plane, ‖a‖ ≤ 11 / 10 * r' → ball a (64 * coupling η Q (shellGauge η Q j i) ^
            (-(1 / 6) : ℝ) * shellOctave η Q j i) ⊆ ball 0 d

/-- `u.s910.nu`, §9.3: the densities `ν_t`, if `t/16` is a multiple of `h`. (i) `ν_t` is a
continuous probability density with support in `{9t/20 < |a| < 21t/20}`, at most `C t⁻²`; (ii)
`M̄_t(w)` is the integral of `ν_t(a) M_h(a; w)`; (iii) (9.16): the integral of a bounded
`ℤ²`-periodic function against `ν_t` is its mean up to `C t⁻¹ sup`. Proof: §9.3, from
`Density.Ring.Stmt`; a square of side `t/16` is, up to a null set, the union of the squares of side
`h`. For (iii), compare `ν_t` in each unit cell with its mean there. -/
def Density.ShellWeight.Stmt : Prop :=
  ∃ C : ℝ, ∀ (t h : ℝ) (n : ℕ), 0 < h → 1 ≤ n → t = 16 * n * h →
    Continuous (ringAverage t h) ∧ (∀ a, 0 ≤ ringAverage t h a) ∧ ∫ a, ringAverage t h a = 1 ∧
    (∀ a, ringAverage t h a ≤ C * (t ^ 2)⁻¹) ∧
    (∀ a, ringAverage t h a ≠ 0 → 9 / 20 * t < ‖a‖ ∧ ‖a‖ < 21 / 20 * t) ∧
    (∀ w : Plane → ℝ, ContinuousOn w {x | 2 / 5 * t ≤ ‖x‖ ∧ ‖x‖ ≤ 11 / 10 * t} →
      (∀ x, 2 / 5 * t ≤ ‖x‖ → ‖x‖ ≤ 11 / 10 * t → 0 < w x) →
      ringLogMean t 0 w = ∫ a, ringAverage t h a * logMean h a w) ∧
    ∀ (φ : Plane → ℝ) (M : ℝ), Measurable φ → (∀ a, |φ a| ≤ M) →
      (∀ (a : Plane) (z : Fin 2 → ℤ), φ (a + latticePoint z) = φ a) → 1 ≤ t →
      |(∫ a, ringAverage t h a * φ a) - ∫ a in unitCell, φ a| ≤ C * t⁻¹ * M

/-- `x.s910.shells`, §9.3, facts about the suprema `Ξ_j^±`, `σ = ±1`. (i) Upper bound for
every positive solution with zero flux in `V_j`. (ii) At most the supremum of Lemma 9.4 (i) with
`s = r_j`, `t = r_{j+1}`, since that annulus is contained in `V_j`. (iii) Determined by the drift in
`V_j`. (iv) By independence in annuli with distances at least one, the variables `Ξ_j^σ` with even
`j` are independent, and so are those with odd `j`. From `Density.SupMeasurable.Stmt`,
`Density.ShellLengths.Stmt` and `Drift.Independent.Stmt`. -/
def Density.ShellSup.Stmt : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ η Q : ℝ, 0 < η → 0 < Q → coupling η Q 1 ≤ γ → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    (∀ (b : Drift) (j : ℕ),
      (∀ w ∈ fluxSols η b (shell η Q j), σ * (ringLogMean (shellRadius η Q j) 0 w -
        ringLogMean (shellRadius η Q (j + 1)) 0 w) ≤ shellSup η b Q j σ) ∧
      shellSup η b Q j σ ≤ sSup ((fun w => |ringLogMean (shellRadius η Q j) 0 w -
        ringLogMean (shellRadius η Q (j + 1)) 0 w|) ''
          posSols η b (annulus 0 (shellRadius η Q j / 6) (5 / 4 * shellRadius η Q (j + 1))))) ∧
    (∀ j : ℕ, Measurable[Drift.sigma (shell η Q j)] fun b : Drift => shellSup η b Q j σ) ∧
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ], IsDriftLaw μ Q → ∀ e : ℕ,
      iIndepFun (fun (i : ℕ) (b : Drift) => shellSup η b Q (2 * i + e) σ) μ

/-! ### The density as a solution -/

/-- Lemma 9.6, Lemma "A solution close to the density", §9.3: with probability at least
`1 - g_s^{P-1}` there is a positive solution `ŵ` in `B_s(y)` with `|log(ρ_S/ŵ)| ≤ C g_s` there, for
`S = g_s^{-1/2} s ≤ R`. The paper fixes `ŵ` by its boundary values `ρ_S`; no later step uses them.

Proof: §9.3. Inputs: `Density.GoodScale.Stmt`, Corollary 8.10, `Good.QuotientComparison.Stmt`
(Lemma 8.6), Proposition 8.8 (i), `Killed.Data.Stmt` for `ŵ`. -/
def Density.LogDensity.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, UnderInduction μ Q P₀ fun _ P η R => ∀ (s S : ℝ) (y : Plane), 1 ≤ s →
      S = coupling η Q s ^ (-(1 / 2) : ℝ) * s → S ≤ R →
        μ {b : Drift | ¬∃ w ∈ posSols η b (ball y s), ∀ x ∈ ball y s,
            |Real.log (density η b S x / w x)| ≤ C * coupling η Q s} ≤
          ENNReal.ofReal (coupling η Q s ^ (P - 1))

/-! ### The proof for one shell -/

/-- `u.s910.event`, (9.18), Step 2, §9.3: the event `𝒢` fails with probability at
most `g^n`, if `P` is large depending on `n`. The constant `C` in the event depends on the law only,
and not on `n` or the number `δ₀` in (iv).

Proof: §9.3. Inputs: Proposition 8.13 (i) and (ii), `Density.LogDensity.Stmt`, Corollary 8.10,
(3.5), `Density.LogOctave.Stmt`, `Density.GoodScale.Stmt`, `Density.TileAverage.Stmt`
with `Density.Neighbors.Stmt`, `Density.ShellWeight.Stmt`, `Density.ShellLengths.Stmt`. The
assertions for all `a` follow from those for a net of `C g^{-28}` points. -/
def Density.ShellEvent.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C : ℝ, ∀ δ₀ ∈ Ioc (0 : ℝ) 1, ∀ n : ℕ, ∃ P₀ : ℝ, UnderInduction μ Q P₀ fun _ _ η R => ∀ j : ℕ,
      shellCoupling η Q j ^ (-5 : ℝ) * shellRadius η Q (j + 1) ≤ R →
        μ {b | ¬IsTypicalShell μ η Q C δ₀ j b} ≤ ENNReal.ofReal (shellCoupling η Q j ^ n)

/-- `u.s910.mean`, (9.17), Step 1, §9.3: `|𝔼[Y]| ≤ C g⁸` and `𝔼[Y²] ≤ C g⁻²`.

Proof: §9.3. The mean of `f̃(a) - Γ_a^F` is `ℤ²`-periodic in `a` (`Gauge.Affine.Stmt`,
`Density.LocalTerm.Stmt`), then (9.16) and `1 + log h ≤ C g⁻¹`; for `Γ_a^F` use
`Density.TileMoment.Stmt` with `Density.Neighbors.Stmt`. -/
def Density.ShellMean.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, UnderInduction μ Q P₀ fun _ _ η R => ∀ j : ℕ,
      shellCoupling η Q j ^ (-5 : ℝ) * shellRadius η Q (j + 1) ≤ R →
        Measurable (fun b : Drift => shellModel η b Q j) ∧
        |∫ b : Drift, shellModel η b Q j ∂μ| ≤ C * shellCoupling η Q j ^ 8 ∧
        ∫⁻ b : Drift, ENNReal.ofReal (shellModel η b Q j ^ 2) ∂μ ≤
          ENNReal.ofReal (C * shellCoupling η Q j ^ (-2 : ℝ))

/-- `u.s910.agree`, (9.19), Step 3, §9.3: on the event `𝒢`, `Ξ_j^± ≤ ± Y + C' g`. It
holds for each realization. Inputs: `Density.ShellWeight.Stmt` (ii), (9.12) in
`Density.LocalTerm.Stmt`, `Density.SolutionRules.Stmt` (vii), `Density.ShellLengths.Stmt`. -/
def Density.ShellAgree.Stmt : Prop :=
  ∀ C : ℝ, ∃ C' γ : ℝ, 0 < γ ∧ ∀ (μ : Measure Drift) (η Q δ₀ : ℝ) (j : ℕ) (b : Drift), 0 < η →
    0 < Q → coupling η Q 1 ≤ γ → IsTypicalShell μ η Q C δ₀ j b → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      shellSup η b Q j σ ≤ σ * shellModel η b Q j + C' * shellCoupling η Q j

/-- `u.s910.second`, (9.20), Step 4, §9.3: `𝔼[Z̄²] ≤ C g log g⁻¹`.

Proof: §9.3. `Density.OctaveVariance.Stmt`, `Density.OctaveLocal.Stmt`,
`Drift.Independent.Stmt` for four classes of octaves, (9.16). The variance of an average
over `a` is at most the largest variance, by Minkowski's inequality. -/
def Density.ShellSecond.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, UnderInduction μ Q P₀ fun _ _ η R => ∀ j : ℕ,
      shellCoupling η Q j ^ (-5 : ℝ) * shellRadius η Q (j + 1) ≤ R →
        Measurable (shellLinear μ η Q j) ∧
        ∫⁻ b, ENNReal.ofReal (shellLinear μ η Q j b ^ 2) ∂μ ≤
          ENNReal.ofReal (C * shellCoupling η Q j * Real.log (shellCoupling η Q j)⁻¹)

/-- `u.s910.octaves`, (9.21), Step 4, §9.3: on the event `𝒢` with `δ₀`
small, `|Y - Z̄| ≤ C' g^{1/2}`, and `|Z̄| ≤ C' g^{2/5} log g⁻¹` (§9.3). It holds for each
realization. Inputs: `Density.ShellLengths.Stmt`, `Density.ShellWeight.Stmt`, Theorem 8.9 for
`f_m`, `Density.SmallAverage.Stmt`. -/
def Density.ShellOctaves.Stmt : Prop :=
  ∃ δ₀ ∈ Ioc (0 : ℝ) 1, ∀ C : ℝ, ∃ C' γ : ℝ, 0 < γ ∧ ∀ (μ : Measure Drift) (η Q : ℝ) (j : ℕ)
    (b : Drift), 0 < η → 0 < Q → coupling η Q 1 ≤ γ → IsTypicalShell μ η Q C δ₀ j b →
      |shellModel η b Q j - shellLinear μ η Q j b| ≤ C' * shellCoupling η Q j ^ (1 / 2 : ℝ) ∧
      |shellLinear μ η Q j b| ≤
        C' * shellCoupling η Q j ^ (2 / 5 : ℝ) * Real.log (shellCoupling η Q j)⁻¹

/-- Proposition 9.7, Proposition "One shell", §9.3, proof §9.3: under `𝒮(R)`, for every
`β₀ < ∞`, if `P` is large depending on `β₀` and `g_{r_j}⁻⁵ r_{j+1} ≤ R`, then for `1 ≤ β ≤ β₀` and
both signs `𝔼[exp(β Ξ_j^±)] ≤ exp(C β² g_{r_j} log g_{r_j}⁻¹)`, with `C` depending on the law only.

Proof: `Proofs/Density/AssemblyShell.lean`, Step 5, §9.3, from the facts above,
`Density.RadialAnnulus.Stmt` and `Density.Neighbors.Stmt`. -/
def Density.Shell.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C : ℝ, ∀ β₀ : ℝ, 1 ≤ β₀ → ∃ P₀ : ℝ, UnderInduction μ Q P₀ fun _ _ η R => ∀ j : ℕ,
      shellCoupling η Q j ^ (-5 : ℝ) * shellRadius η Q (j + 1) ≤ R →
        ∀ β ∈ Icc 1 β₀, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
          ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (β * shellSup η b Q j σ)) ∂μ ≤
            ENNReal.ofReal (Real.exp (C * β ^ 2 * shellCoupling η Q j *
              Real.log (shellCoupling η Q j)⁻¹))

/-! ### The sum over the shells -/

/-- `u.s910.center`, (9.22), §9.3: for both signs, `1 ≤ p ≤ p₀`, `η⁻¹ < r ≤ g_R⁵ R`,
the power of two `s` with `r/4 < s ≤ r/2` and a lattice point `z`, the supremum of
`±(log w(z) - M̄_s(z; w))` over the positive solutions in `B_r(z)` has the exponential moment of
order `p` at most `C g_r^{-Cp²}`. The paper takes `z = 0`, by (P1).

Proof: §9.3. `Density.Shell.Stmt`, `Density.RadialAnnulus.Stmt`, `Density.RadialCenter.Stmt`,
`Density.Neighbors.Stmt`, `Density.ShellSup.Stmt` for the shells of one parity, `Bg.ExpHolder.Stmt`
with four factors, `Density.ShellLengths.Stmt` for the sum of `g log g⁻¹`. -/
def Density.Center.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C : ℝ, ∀ p₀ : ℝ, 1 ≤ p₀ → ∃ P₀ : ℝ, UnderInduction μ Q P₀ fun _ _ η R =>
      ∀ p ∈ Icc 1 p₀, ∀ (r s : ℝ) (k : ℕ) (z : Fin 2 → ℤ) (σ : ℝ), η⁻¹ < r →
        r ≤ coupling η Q R ^ 5 * R → s = 2 ^ k → r / 4 < s → s ≤ r / 2 → σ = 1 ∨ σ = -1 →
          ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (p *
              sSup ((fun w => σ * (Real.log (w (latticePoint z)) -
                ringLogMean s (latticePoint z) w)) '' posSols η b (ball (latticePoint z) r)))) ∂μ ≤
            ENNReal.ofReal (C * coupling η Q r ^ (-(C * p ^ 2)))

end PlanarDrift
