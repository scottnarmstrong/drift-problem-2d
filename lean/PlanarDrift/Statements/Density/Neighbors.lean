module

public import PlanarDrift.Defs.Shell

/-! Subsection 9.2, neighboring squares (§9.2): Proposition 9.3, and the lemmas
Lemma 9.4 and Lemma 9.5 which prepare it and which the next subsection also uses.

`NeighborBound μ η C₀ α t` is (9.10) up to the length `t`; it is a hypothesis of the two
lemmas, and their constants may depend on `C₀`. The induction statement `𝒮(R)` is used only for the
event `𝒢` and in the proposition. The suprema are finite and measurable by
`Density.SupMeasurable.Stmt`, applied in the annulus or in the disk of the statement. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift

/-! ### Two annuli and local terms -/

/-- Lemma 9.4 (i), Lemma "Two annuli", §9.2: if (9.10) holds up to `t = 2^m s`,
then the supremum of `|M̄_s(y; w) - M̄_t(y; w)|` over the positive solutions in
`V = {s/6 < |x - y| < 5t/4}` has the exponential moments `e^{Cβm}`, `1 ≤ β ≤ cα`. The solutions need
not have zero flux.

Proof: §9.2. `Density.NeighborSup.Stmt`, `Density.SolutionRules.Stmt` (restriction),
`Drift.Independent.Stmt` for the annuli of every fifth octave, `Bg.ColoredExp.Stmt`,
`Bg.ExpJensen.Stmt`. -/
def Density.RadialAnnulus.Stmt : Prop :=
  ∀ C₀ : ℝ, ∃ C c : ℝ, 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ),
    IsDriftLaw μ Q → ∀ (η α s : ℝ) (m : ℕ) (y : Plane), 0 ≤ η → 1 ≤ α → 1 ≤ s →
      NeighborBound μ η C₀ α (2 ^ m * s) → ∀ β : ℝ, 1 ≤ β → β ≤ c * α →
        ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (β *
            sSup ((fun w => |ringLogMean s y w - ringLogMean (2 ^ m * s) y w|) ''
              posSols η b (annulus y (s / 6) (5 / 4 * (2 ^ m * s)))))) ∂μ ≤
          ENNReal.ofReal (Real.exp (C * β * m))

/-- Lemma 9.4 (ii), §9.2, proof §9.2: for `1 ≤ s ≤ 2`, `t = 2^m s` and `d ≥ max(5, 5t/4)`
the same for `|log w(y) - M̄_t(y; w)|` and the positive solutions in `B_d(y)`, with the bound
`e^{Cβ(m+1)}`. Here `η ≤ 1`, which the paper has since `η₀` is small. From (i) and
`Density.SmallHarnack.Stmt`. -/
def Density.RadialCenter.Stmt : Prop :=
  ∀ C₀ : ℝ, ∃ C c : ℝ, 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ),
    IsDriftLaw μ Q → ∀ (η α s d : ℝ) (m : ℕ) (y : Plane), 0 ≤ η → η ≤ 1 → 1 ≤ α → 1 ≤ s → s ≤ 2 →
      5 ≤ d → 5 / 4 * (2 ^ m * s) ≤ d → NeighborBound μ η C₀ α (2 ^ m * s) →
        ∀ β : ℝ, 1 ≤ β → β ≤ c * α →
          ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (β *
              sSup ((fun w => |Real.log (w y) - ringLogMean (2 ^ m * s) y w|) ''
                posSols η b (ball y d)))) ∂μ ≤
            ENNReal.ofReal (Real.exp (C * β * (m + 1)))

/-- Lemma 9.4, addition, §9.2 and §9.3 ("an average of sums of boundedly many variables
`D_{s/16}`"): for two centres `y`, `y'` with distance at most `8s` there is one random variable `L`
which bounds `|M̄_s(y; w) - M̄_s(y'; w)|` for every positive solution `w` in a convex open set which
contains the disks of radius `2s` around both, and `L` has the exponential moments `e^{Cβ}`,
`1 ≤ β ≤ cα`.

Proof: with 128 steps `v = 16 (y' - y)/(128 s)`, `|v|_∞ ≤ 1`, take
`L = ∫ ψ_s(x) ∑_i D_{s/16}(y + x + i (s/16) v, v) dx`; `Density.NeighborSup.Stmt` and
`Bg.ExpJensen.Stmt`. -/
def Density.RingShift.Stmt : Prop :=
  ∀ C₀ : ℝ, ∃ C c : ℝ, 0 < c ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (η α s : ℝ),
    0 ≤ η → 1 ≤ α → 0 < s → NeighborBound μ η C₀ α s → ∀ y y' : Plane, dist y y' ≤ 8 * s →
      ∃ L : Drift → ℝ, Measurable L ∧
        (∀ (b : Drift) (V : Set Plane), IsOpen V → Convex ℝ V → ball y (2 * s) ⊆ V →
          ball y' (2 * s) ⊆ V → ∀ w ∈ posSols η b V,
            |ringLogMean s y w - ringLogMean s y' w| ≤ L b) ∧
        ∀ β : ℝ, 1 ≤ β → β ≤ c * α →
          ∫⁻ b, ENNReal.ofReal (Real.exp (β * L b)) ∂μ ≤ ENNReal.ofReal (Real.exp (C * β))

/-- Lemma 9.5, first part, Lemma "Local terms", §9.2: if (9.10) holds up to `h ≥ 1`
with `α ≥ α₀`, then the moments of order `2p` of `Γ_a^F` are at most `C(p) (1 + log h)^{2p}`.

Proof: §9.2 with `Density.RadialCenter.Stmt` at the point `x`, `Density.LocalTerm.Stmt` (ii),
`Bg.ExpJensen.Stmt`, and Jensen's inequality for a concave function of `exp |Γ_a^F|`. -/
def Density.TileMoment.Stmt : Prop :=
  ∀ C₀ : ℝ, ∃ α₀ : ℝ, 1 ≤ α₀ ∧ ∀ p : ℕ, ∃ C : ℝ, ∀ (μ : Measure Drift) [IsProbabilityMeasure μ]
    (Q : ℝ), IsDriftLaw μ Q → ∀ (η F h : ℝ) (a : Plane), 0 < η → η ≤ 1 → 8 ≤ F → 1 ≤ h →
      NeighborBound μ η C₀ α₀ h →
        ∫⁻ b : Drift, ENNReal.ofReal (localTerm η b F h a ^ (2 * p)) ∂μ ≤
          ENNReal.ofReal (C * (1 + Real.log h) ^ (2 * p))

/-- Lemma 9.5, second part, §9.2: the moments of the average of the centered local terms
over a probability measure `ν`, where `m` bounds the mass of a closed square of side `4Fh + 1`. The
side is `4Fh + 1` and not `2Fh + 1`, since here `Γ_a^F` is determined by the drift in `B_{2Fh}(a)`
(difference V7, see `localSol`).

Proof: §9.2. `Density.LocalTerm.Stmt` (iv), `Drift.Independent.Stmt` for four classes of
squares of side `4Fh + 1`, `Bg.ColoredMoments.Stmt` with `q = 2p`, `Density.TileMoment.Stmt`. -/
def Density.TileAverage.Stmt : Prop :=
  ∀ C₀ : ℝ, ∃ α₀ : ℝ, 1 ≤ α₀ ∧ ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, ∀ (μ : Measure Drift)
    [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ η F h : ℝ, 0 < η → η ≤ 1 → 8 ≤ F → 1 ≤ h →
      NeighborBound μ η C₀ α₀ h → ∀ (ν : Measure Plane) [IsProbabilityMeasure ν] (m : ℝ),
        (∃ D : ℝ, ν (ball 0 D)ᶜ = 0) → 0 ≤ m →
        (∀ z : Plane, ν {x | ∀ i, |x i - z i| ≤ (4 * F * h + 1) / 2} ≤ ENNReal.ofReal m) →
          ∫⁻ b : Drift, ENNReal.ofReal ((∫ a, (localTerm η b F h a -
              ∫ b' : Drift, localTerm η b' F h a ∂μ) ∂ν) ^ (2 * p)) ∂μ ≤
            ENNReal.ofReal (C * ((1 + Real.log h) ^ 2 * m) ^ p)

/-! ### The induction over the length -/

/-- `u.s910.recursion`, (9.13), Step 2, §9.2, with `n = 300`: if the exponential
moments of order `α` of `D_{r/300}(y, v)` are at most `K` for all `y` and `v`, then those of order
`2α` of `D_r(y, v)` are at most `K^{600}`. No smallness is needed; `r ≥ 300` makes the distances
between the disks at least one.

Proof: §9.2. `Density.NeighborSup.Stmt`, `Bg.ExpJensen.Stmt` and `Drift.Independent.Stmt` for
144 classes of squares. -/
def Density.Recursion.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η α r K : ℝ), IsDriftLaw μ Q → 0 ≤ η → 1 ≤ α →
    300 ≤ r →
    (∀ y v : Plane, (∀ i, |v i| ≤ 1) →
      ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (α * neighborSup η b (r / 300) y v)) ∂μ ≤
        ENNReal.ofReal K) →
    ∀ y v : Plane, (∀ i, |v i| ≤ 1) →
      ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (2 * α * neighborSup η b r y v)) ∂μ ≤
        ENNReal.ofReal (K ^ 600)

/-- `u.s910.typical.det` with `u.s910.pairs`, the first part of (9.14), Step 4, §9.2:
on the event `𝒢`, `D_r(y, v) ≤ C` with a universal constant `C`, in particular independent of `C₀`
in (9.10). The square is divided into `N²` tiles; `N ≥ 300` is any number with
`h = r/N ≥ 1`. The lattice vector `u` is within `1/2` of `r v`. The number `δ` of (i) is small in
comparison with the inverse of the number of octaves.

Proof: §9.2 (9.15) and §9.2. Inputs: Proposition 8.12 with the parameter 8,
Theorem 8.9, `Density.SmallAverage.Stmt`, `Density.SmallHarnack.Stmt`, `Density.LocalTerm.Stmt`
(i)–(iii); the means of `Γ_a^8` and `Γ_{a+u}^8` are equal by (P1). -/
def Density.TypicalBound.Stmt : Prop :=
  ∃ δ₀ C : ℝ, δ₀ ∈ Ioc 0 1 ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ),
    IsDriftLaw μ Q → ∀ (η r δ : ℝ) (y v u : Plane) (N : ℕ) (b : Drift), 0 < η → η ≤ 1 →
      300 ≤ N → (N : ℝ) ≤ r →
      (∀ i, |v i| ≤ 1) → u ∈ range latticePoint → (∀ i, |u i - r * v i| ≤ 1 / 2) →
      0 ≤ δ → δ * (1 + Real.log N) ≤ δ₀ → IsTypical μ η δ₀ δ r y u N b →
        neighborSup η b r y v ≤ C

/-- `u.s910.typical.prob`, the second part of (9.14), Step 5, §9.2: for
`N = ⌈min(ηr, g_r⁻²)⌉` and `300/η < r ≤ R` the event `𝒢` has probability at least `1 - g_r`, if
(9.10) holds up to `r/300`, with `α₀` depending on `C₀`. The number `δ` is a small power of
`g_r`. `P₀` is a number of order six: there are `C g_r^{-4} log g_r⁻¹` conditions.

Inputs: `Density.GoodScale.Stmt`, `Density.TileAverage.Stmt` with `p = 1` and the uniform measures
on the centres, `Density.Coupling.Stmt` (`log h ≤ g_r⁻¹`). -/
def Density.TypicalProb.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ C₀ : ℝ, ∃ α₀ : ℝ, 1 ≤ α₀ ∧ ∀ δ₀ ∈ Ioc (0 : ℝ) 1,
      UnderInduction μ Q P₀ fun _ _ η R => ∀ (r : ℝ) (N : ℕ), 300 / η < r → r ≤ R →
        N = ⌈min (η * r) (coupling η Q r ^ (-2 : ℝ))⌉₊ → NeighborBound μ η C₀ α₀ (r / 300) →
          300 ≤ N ∧ (N : ℝ) ≤ r ∧ ∃ δ : ℝ, 0 ≤ δ ∧ δ * (1 + Real.log N) ≤ δ₀ ∧
            ∀ y u : Plane, μ {b | ¬IsTypical μ η δ₀ δ r y u N b} ≤
              ENNReal.ofReal (coupling η Q r)

/-- Proposition 9.3, Proposition "Neighboring squares", §9.2, proof §9.2: under `𝒮(R)`,
for every `α ≥ 1`, `𝔼[exp(α D_r(y, v))] ≤ e^{C₀ α}` for `0 < r ≤ R` and `|v|_∞ ≤ 1`, with `C₀`
depending on the law only. The paper omits the condition `P ≥ P₀` in the statement; its proof uses
that `P` is large (§9.2), and it is a general assumption of the section.

Proof: `Proofs/Density/AssemblyNeighbors.lean`, induction over the length from `Density.Recursion`,
`Density.TypicalBound`, `Density.TypicalProb` and `Density.NeighborSup`. -/
def Density.Neighbors.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C₀ P₀ : ℝ, 0 < C₀ ∧ ∀ α : ℝ, 1 ≤ α →
      UnderInduction μ Q P₀ fun _ _ η R => NeighborBound μ η C₀ α R

end PlanarDrift
