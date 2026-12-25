module

public import PlanarDrift.Defs.ExcessTiles

/-! Subsection 12.5: Lemma 12.5 with its steps (§§12.4–12.5), and the facts about the local flux
defects which the proof of Proposition 4.11 uses (§12.5, §12.6).

**Constants** (`docs/constants.md`). `C` and `P₀` depend on the law; then `C_*`, `P`; then `η₀`;
then `η`, `R`, `r`, `x`. In particular `C` depends neither on `P` nor on `C_*`; the powers of `P log
g⁻¹` are absorbed by `ε =
g^{.499}`, for small `η`. The range is that of Proposition 4.11: `𝒮(R)` with `R ≥
η^{-2/5}` and `R ≤ r ≤ 2R`, although some statements hold for `R ≥ 1`.

**Probabilities** are outer measures of the exceptional sets. Each of the three exceptional events
of Step 1 has probability at most `g^{P+3}`, so that the sum is at most `g^{P+2}`.

**Completions** (`docs/design.md`, D9). Step 2 is a deterministic statement on a square with a
completion. "Locally good" enters only in the assembly `Excess.Tiles.proof_of`, where one null set
for the countably many cells is added to the event (`Residual.CompletionExists`). -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `u.s12.flowtile`, §12.5 with (12.29), §12.5: the coupling and the diffusivity hardly
change between the length of a tile and `r`; and if there are tiles of side at most one, then `η`
and `|ā_r - 1|` are at most of the order `g^{1/2}`. `C` depends on `Q`, since `4π g₀ = η²Q`.

Inputs: `Flow.Running`, with `2R ≤ g_R^{-1/4} R`; the definition of the coupling. -/
def Excess.TileFlow.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, 0 < C ∧ 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R),
          (∀ s ∈ Icc 1 (2 * R), runningDiffusivity μ η s ∈ Icc (3 / 4 : ℝ) (4 / 3)) ∧
          (∀ s ∈ Icc 1 r, coupling η Q r ^ (P / 8) * r ≤ s →
            coupling η Q r ≤ coupling η Q s ∧ coupling η Q s ≤ 2 * coupling η Q r ∧
              |runningDiffusivity μ η s - runningDiffusivity μ η r| ≤ √(coupling η Q r)) ∧
          (coupling η Q r ^ (P / 8) * r ≤ 1 → η ≤ C * √(coupling η Q r) ∧
            |runningDiffusivity μ η r - 1| ≤ √(coupling η Q r))

/-- Lemma 12.5 (i), §12.5, proof §12.5. Inputs: `Density.Squares` (Corollary 10.5) in `3□` with
the order `p = 2 n₀` and `ε = 1/96`, Markov's inequality, `P` large compared with the exponent `B`.
-/
def Excess.TileCrudeProb.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ x : Plane,
          μ {b | ¬TileCrude (coupling η Q r) P η r x b} ≤
            ENNReal.ofReal (coupling η Q r ^ (P + 3))

/-- `u.s12.increment`, §12.5, with (12.30). `C` is universal.

Inputs: `Residual.NextScale` (Proposition 4.10) with `T g^{1/2} = ε` and `Residual.Increments`
(Proposition 11.11) in the nine squares `cell x (3r) 1 K`, whose closures cover `3□` (the residual
is
continuous); a segment is divided at the boundaries. For the averages `Bg.DivergenceMean` with `a =
𝐞_r(y)` and `IsLocalGauge.divergence_eq`, `curl_eq`; only averages over squares occur, no norm of
`∇·𝐞_r`. -/
def Excess.TileResidualProb.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ x : Plane,
          μ {b | ¬TileResidual C (coupling η Q r) P η r x b} ≤
            ENNReal.ofReal (coupling η Q r ^ (P + 3))

/-- Lemma 12.5 (ii), §12.5, proof §12.5, for all generations at once. `C` is universal.

Inputs: `Residual.GoodCount` (Lemma 11.4 (ii)) with `m = 1`, `N = 3`, `δ = ε`, for each of the at
most `C P log g⁻¹` generations; the centres of the cells lie in a translate of `(s/4) ℤ²`, and there
are at most `g^{-P/4}` cells; `Excess.TileFlow` for `g_s ≤ 2g`, and `s ≤ max(1, g r) ≤ R`. -/
def Excess.FewTiles.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ x : Plane,
          μ {b | ∃ j : ℕ, IsTileGen (coupling η Q r) P r j ∧ 1 < r / 3 ^ j ∧
              C < ({K : Fin 2 → Fin (3 ^ j) | ¬IsLocallyGood μ Q η P 3 (tileEps (coupling η Q r))
                (r / 3 ^ j) (subCentre x r (3 ^ j) K) b}.ncard : ℝ)} ≤
            ENNReal.ofReal (coupling η Q r ^ (P + 3))

/-- `u.s12.completion`, Step 2, §§12.5–12.6: a square `I` of side `s > 1` with a completion `d` of
`b`. The defect and the corrected flux defect of `𝐚_r(b)` in `I` are at most `C ε`, and the latter
is equal to that of `𝐚_s(d)`, relative to `ā_s`, up to `C g^{1/2}`. Deterministic. `C₁` is the
constant of `TileResidual`, and `C` depends on `C₁` only.

Inputs: `Excess.Transfer` with `K = ⌈5P⌉`, `σ = ā_r`, for the gauges of `b` at `r` and of `d` at
`s`, which are local gauges for the same `β` in `3I` (`Excess.LocalGauge`, `IsCompletion.agree`);
`TK.SquaresCover` for `ℰ(3I)`; `Excess.ChangeSigma` and `Excess.TileFlow` for `ā_s` in place of
`ā_r`; Hölder's inequality for `ρ_r/ρ_s`. -/
def Excess.TileCompletion.Stmt : Prop :=
  ∀ C₁ : ℝ, 0 < C₁ → ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ (x : Plane) (b : Drift),
        TileCrude (coupling η Q r) P η r x b → TileResidual C₁ (coupling η Q r) P η r x b →
        ∀ (y : Plane) (s : ℝ), 1 < s → coupling η Q r ^ (P / 8) * r ≤ s → s ≤ r →
          openSquare y (3 * s) ⊆ openSquare x (3 * r) →
        ∀ d : Drift, IsCompletion μ Q η P 3 (tileEps (coupling η Q r)) s y b d →
          defect (openSquare y s) (density η b r) (stream η b r) (runningDiffusivity μ η r) ≤
              ENNReal.ofReal (C * tileEps (coupling η Q r)) ∧
            OpNormLE (correctedFluxDefect (openSquare y s) (density η b r) (stream η b r)
              (runningDiffusivity μ η r)) (C * tileEps (coupling η Q r)) ∧
            OpNormLE (correctedFluxDefect (openSquare y s) (density η b r) (stream η b r)
                (runningDiffusivity μ η r) -
              correctedFluxDefect (openSquare y s) (density η d s) (stream η d s)
                (runningDiffusivity μ η s)) (C * √(coupling η Q r))

/-- `u.s12.smalltile`, Step 3, §§12.5–12.6: a square of side `s ≤ 1` with `s ≥ g^{P/8} r`.
Deterministic.

Inputs: `Excess.Transfer` for the gauges of `b` at `r` and at `s`; `BC.Series`, `BC.ExcessBound`
(Lemma 5.1) at the length `s`, with `ā_r ∈ [3/4, 4/3]`; `Excess.TileFlow`;
`Excess.FluxDefectPair`. -/
def Excess.SmallTile.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ C₁ : ℝ, 0 < C₁ →
    ∃ C P₀ : ℝ, 0 < C ∧ 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ (x : Plane) (b : Drift),
        TileCrude (coupling η Q r) P η r x b → TileResidual C₁ (coupling η Q r) P η r x b →
        ∀ (y : Plane) (s : ℝ), 0 < s → s ≤ 1 → coupling η Q r ^ (P / 8) * r ≤ s →
          openSquare y (3 * s) ⊆ openSquare x (3 * r) →
          defect (openSquare y s) (density η b r) (stream η b r) (runningDiffusivity μ η r) ≤
              ENNReal.ofReal (C * tileEps (coupling η Q r)) ∧
            OpNormLE (correctedFluxDefect (openSquare y s) (density η b r) (stream η b r)
              (runningDiffusivity μ η r)) (C * √(coupling η Q r))

/-- **Lemma 12.5**, §12.5; proof §§12.5–12.6.

Assembly: `Excess.Tiles.proof_of`, from the statements above, `Residual.CompletionExists`,
`Residual.CompletionAverage` and `Residual.GoodMeasurable`. -/
def Excess.Tiles.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, 0 < C ∧ 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ x : Plane,
          μ {b | ¬TileBounds μ C Q η P r x b} ≤ ENNReal.ofReal (coupling η Q r ^ (P + 2))

/-! ### The local flux defects -/

/-- §12.5 and §12.6: `|𝖥_I°| ≤ C ε` for every drift and every square of side `s ∈ [1, 2R]`,
where `ε ≤ 1` is the threshold in `𝒢(I)`. `C` is universal.

Inputs: on `𝒢(I)` the excess of `I` (the central one of the nine squares) and `s𝐞_s` are at most
`ε`; `Excess.FluxDefectPair`; `Bg.DivergenceMean` for the averages of `ρ_s - 1`, `k_s`;
`Residual.LocalMean` (iii); `ā_s ∈ [1/2, 2]`. -/
def Excess.LocalFluxBound.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η P ε s : ℝ) (y : Plane),
    0 < η → 1 ≤ s → runningDiffusivity μ η s ∈ Icc (1 / 2 : ℝ) 2 → ε ∈ Ioc (0 : ℝ) 1 →
    ∀ (b : Drift) (i j : Fin 2), |localFluxDefect μ Q η P ε s y b i j| ≤ C * ε

/-- `u.s12.localmean`, §12.6: `|𝔼[𝖥_I°]| ≤ C g^{1/2}`, by entries, for squares of side
`s ∈ [g^{P/8} r, r]` which are longer than `g^{-P/40}`. In the proof of Proposition 4.11
`s ≥ g^{1-P/20}/3`,
which is larger if `P` is large.

Inputs: `Residual.LocalMean` (iv), so that `𝔼[𝖥_I°] = 𝔼[1_𝒢 𝖥̃(I; 𝐚_s, ā_s)]`; `Excess.Mean`
(Lemma 12.4) with `𝒢 = 𝒢(I)`; `Residual.GoodProb` (Lemma 11.4 (i)); `Density.Moments` for the order
`8`; `Residual.GoodMeasurable`; `Excess.TileFlow`. -/
def Excess.LocalFluxMean.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ C P₀ : ℝ, 0 < C ∧ 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ (y : Plane) (s : ℝ),
        coupling η Q r ^ (-(P / 40)) ≤ s → coupling η Q r ^ (P / 8) * r ≤ s → s ≤ R →
        ∀ i j : Fin 2,
          |∫ b, localFluxDefect μ Q η P (tileEps (coupling η Q r)) s y b i j ∂μ| ≤
            C * √(coupling η Q r)

/-- `u.s12.concentration`, §12.6: the average of the centred matrices over the `9^i` cells of a
square of side `S`, if the cells have the side `s ≥ 1` and `9^i g ≥ 1`. The probability is smaller
than any power of `g`.

Inputs: `Residual.LocalMean` (i), (P2) through `Drift.Independent` for the halos `3I` of the cells
of one of the sixteen classes, whose distance is at least `s`; `Excess.LocalFluxBound`;
`Bg.ColoredHoeffding`: the exponent is `-c 9^i g/ε² ≤ -c ε⁻²`. -/
def Excess.Concentration.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ (z : Plane) (S : ℝ) (i : ℕ),
        1 < S / 3 ^ i → S / 3 ^ i ≤ R → 1 ≤ 9 ^ i * coupling η Q r → ∀ a a' : Fin 2,
          μ {b | √(coupling η Q r) < |(9 ^ i : ℝ)⁻¹ * ∑ K : Fin 2 → Fin (3 ^ i),
              (localFluxDefect μ Q η P (tileEps (coupling η Q r)) (S / 3 ^ i)
                  (subCentre z S (3 ^ i) K) b a a' -
                ∫ d, localFluxDefect μ Q η P (tileEps (coupling η Q r)) (S / 3 ^ i)
                  (subCentre z S (3 ^ i) K) d a a' ∂μ)|} ≤
            ENNReal.ofReal (coupling η Q r ^ (P + 4))

end PlanarDrift
