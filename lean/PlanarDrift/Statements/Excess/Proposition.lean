module

public import PlanarDrift.Defs.ExcessTiles

/-! Subsection 12.6, the steps of the proof of Proposition 4.11 (§12.6). The proposition itself,
`Excess.NextScale`, and (12.1), `Excess.Goal`, are in `Statements/Excess/Main.lean`.

All cells are those of the square `□` with centre `x` and side `r`; the cell `U = cell x r j K` has
the relative side `h = 3^{-j}`; `g = g_r`, `ε = g^{.499}`; the defects and flux defects are those of
`𝐚_r` relative to `ā_r`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- (12.31), Step 1, §12.6 (`u.s12.preliminary`): the defects of all cells, from
the bounds for the tiles. Deterministic; `C₁` is the constant of Lemma 12.5, and `C` depends on `C₁`
only, not on `Q` or `P`.

Proof: for `h < g^{P/16}` the crude bound, with `ℰ₀(U)² ≤ 4 |𝐀(U)|`. For `h ≥ g^{P/16}` cut `U` into
the smallest tiles; at most `C` of them are not locally good, and their area is very small. (The
paper cuts into the largest tiles first.) The exponents are those of the paper: `P/1536 > P/n₀`. -/
def Excess.Preliminary.Stmt : Prop :=
  ∀ C₁ : ℝ, 0 < C₁ → ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 0 < Q → ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (r : ℝ),
      1 ≤ r → runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2 → ∀ (x : Plane) (b : Drift),
      TileBounds μ C₁ Q η P r x b → ∀ (j : ℕ) (K : Fin 2 → Fin (3 ^ j)),
        (coupling η Q r ^ (P / 16) ≤ ((3 : ℝ) ^ j)⁻¹ →
          defect (cell x r j K) (density η b r) (stream η b r) (runningDiffusivity μ η r) ≤
            ENNReal.ofReal (C * tileEps (coupling η Q r))) ∧
        (((3 : ℝ) ^ j)⁻¹ < coupling η Q r ^ (P / 16) →
          ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℝ) / 96)) *
            defect (cell x r j K) (density η b r) (stream η b r) (runningDiffusivity μ η r) ≤
              ENNReal.ofReal (coupling η Q r))

/-- The first display of Step 2, §12.6: the flux defect of `U` is the average of the corrected
flux defects of its cells of generation `i`, up to the averages of `ρ_r - 1` and `k_r` over `U`,
which are bounded by the residual, and up to the squares of the defects. Deterministic. `C` is
universal, and `Y` is any upper bound of the norm of the residual in (12.1).

Inputs: `Excess.FluxDefectSum` (Lemma 12.1 (iv)); the averages of `ρ_r - 1`, `k_r` over the
cells add up to those over `U`; `Bg.DivergenceMean` with `|r𝐞_r(y) - r𝐞_r(y')| ≤ 2 Y
(|y-y'|/r)^{99/100}`. -/
def Excess.FluxSplit.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (η r σ E Y : ℝ) (b : Drift) (x : Plane) (j i : ℕ) (K : Fin 2 → Fin (3 ^ j)),
    0 < η → 1 ≤ r → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E → 0 ≤ Y →
    residualNorm η r x b ≤ ENNReal.ofReal Y →
    (∀ K', defect (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K') (density η b r)
      (stream η b r) σ ≤ ENNReal.ofReal E) →
    OpNormLE (fluxDefect (cell x r j K) (density η b r) (stream η b r) σ -
        (9 ^ i : ℝ)⁻¹ • ∑ K', correctedFluxDefect
          (cell (subCentre x r (3 ^ j) K) (r / 3 ^ j) i K') (density η b r) (stream η b r) σ)
      (C * (E ^ 2 + Y * (3 : ℝ) ^ ((j : ℝ) / 100)))

/-- (12.32), Step 2, §12.6 (`u.s12.fluxes`): outside an event of probability at most
`g^{P+2}`, if the bounds of Lemma 12.5 hold, then the flux defect of every cell `U` of relative side
`h ≥ g^{1/2}` is at most `C (g^{1/2} + Y h^{-1/100})`, for every upper bound `Y` of the norm of the
residual. `C₁` is the constant of l.MX.tiles.

Inputs: `Excess.FluxSplit` and `Excess.Preliminary` with tiles of side `s`. If `r ≤ g^{-P/20}`, then
`s = 3^{-i} r` is the largest number at most `min(1, h r)`, and `TileBounds.close` with `𝖥_I° = 0`
bounds each term. If `r > g^{-P/20}`, then `s` is the largest number `3^{-i} r ≤ g r`: replace
`𝖥̃(I)` by `𝖥_I°` (`TileBounds.close`, `TileBounds.few`, `TileBounds.average`,
`Excess.FluxDefectPair`, `Excess.LocalFluxBound`), then `Excess.LocalFluxMean` and
`Excess.Concentration`, for the at most `C g⁻¹` cells `U` and four entries. `Excess.TileFlow` for
`ā_r ∈ [3/4, 4/3]`. -/
def Excess.Fluxes.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ C₁ : ℝ, 0 < C₁ →
    ∃ C P₀ : ℝ, 0 < C ∧ 1 ≤ P₀ ∧ ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R →
        Induction μ Q η Cst P R → ∀ r ∈ Icc R (2 * R), ∀ x : Plane,
          μ {b | TileBounds μ C₁ Q η P r x b ∧
              ¬∀ (j : ℕ) (K : Fin 2 → Fin (3 ^ j)), √(coupling η Q r) ≤ ((3 : ℝ) ^ j)⁻¹ →
                ∀ Y : ℝ, 0 ≤ Y → residualNorm η r x b ≤ ENNReal.ofReal Y →
                  OpNormLE (fluxDefect (cell x r j K) (density η b r) (stream η b r)
                      (runningDiffusivity μ η r))
                    (C * (√(coupling η Q r) + Y * (3 : ℝ) ^ ((j : ℝ) / 100)))} ≤
            ENNReal.ofReal (coupling η Q r ^ (P + 2))

end PlanarDrift
