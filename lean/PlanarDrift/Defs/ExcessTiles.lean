module

public import PlanarDrift.Defs.Completion
public import PlanarDrift.Defs.Excess

/-! Subsection 12.5: tiles, the local flux defect `𝖥_I°`, and the bounds which hold outside a rare
event (§§12.4–12.5).

Fix a law `μ`, `η`, a length `r` and the square `□` with centre `x` and side `r`; `g = g_r`,
`ε = g^{.499}`, and all defects are relative to `ā_r`. The cells of `□` of generation `j` are
`cell x r j K = openSquare (subCentre x r (3^j) K) (r / 3^j)`. A tile is a cell whose side satisfies
`IsTileGen`. The bounds are predicates of one drift `b`; so all geometric steps are deterministic,
and probability enters only in `Statements/Excess/Tiles.lean`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- `ε = g^{.499}`, §12.5 (`x.s12.tile`). -/
noncomputable def tileEps (g : ℝ) : ℝ := g ^ (499 / 1000 : ℝ)

/-- The number `n₀ > 16 · 96 = 1536` of §12.5; any larger number would do. -/
def tileOrder : ℕ := 1600

/-- The cells of generation `j` of a square of side `r` are tiles, §12.5:
`g^{P/8} r ≤ 3^{-j} r ≤ max(1, g r)`. -/
def IsTileGen (g P r : ℝ) (j : ℕ) : Prop :=
  g ^ (P / 8) * r ≤ r / 3 ^ j ∧ r / 3 ^ j ≤ max 1 (g * r)

/-- The local flux defect `𝖥_I°`, §12.5 (`x.s12.localflux`), for the square `I` with centre `y`
and side `s`: `𝔼[1_𝒢(I) 𝖥̃(I; 𝐚_s, ā_s) | 𝐛|_{3I}]` with `N = 3` and the threshold `δ` in `𝒢(I)`, by
its entries, and zero for `s ≤ 1`. It is an integral against the one kernel `Drift.condLaw μ (3I)`,
and it is a function of the drift in `3I`, by definition. -/
noncomputable def localFluxDefect (μ : Measure Drift) [IsFiniteMeasure μ] (Q η P δ s : ℝ)
    (y : Plane) (b : Drift) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  if s ≤ 1 then 0 else
    Drift.localMean μ (halo 3 s y) (goodHalo μ Q η P 3 δ s y) (fun d => correctedFluxDefect
      (openSquare y s) (density η d s) (stream η d s) (runningDiffusivity μ η s) i j) b

/-- Lemma 12.5 (i), §12.5: the crude bound `h^{-1/96} g^{-P/n₀}` for `𝐀(V; 𝐚_r)`, through its
quadratic form, and for `‖ρ_r‖` in the normalized norm of `L⁴(V)`, in every square `V ⊆ 3□` of side
`h r`. -/
def TileCrude (g P η r : ℝ) (x : Plane) (b : Drift) : Prop :=
  ∀ (y : Plane) (h : ℝ), 0 < h → openSquare y (h * r) ⊆ openSquare x (3 * r) →
    (∀ q q' : Plane, coarseForm (openSquare y (h * r)) (density η b r) (stream η b r) q q' ≤
      h ^ (-(1 / 96) : ℝ) * g ^ (-(P / tileOrder)) * (‖q‖ ^ 2 + ‖q'‖ ^ 2)) ∧
    avgNorm 4 y (h * r) (density η b r) ≤
      ENNReal.ofReal (h ^ (-(1 / 96) : ℝ) * g ^ (-(P / tileOrder)))

/-- The residual at the length `r` in `3□` and in squares `I` of side `s ∈ [g^{P/8} r, r]`,
(12.30), §12.5 (`u.s12.increment`): `|r𝐞_r| ≤ ε` in `3□`; the oscillation of
`(r²/s) 𝐞_r` in `3I`, in the norm of `C^{9/10}`, is at most `C ε`, as (12.10) asks; and so are
the averages of `ρ_r - 1` and `k_r` over `I`. -/
structure TileResidual (C g P η r : ℝ) (x : Plane) (b : Drift) : Prop where
  small : ∀ y ∈ openSquare x (3 * r), r * ‖residual η b r y‖ ≤ tileEps g
  increment : ∀ (y : Plane) (s : ℝ), 0 < s → g ^ (P / 8) * r ≤ s → s ≤ r →
    openSquare y (3 * s) ⊆ openSquare x (3 * r) →
    holderNorm (9 / 10) y (3 * s) (fun z => (r ^ 2 / s) • (residual η b r z - residual η b r y)) ≤
      ENNReal.ofReal (C * tileEps g)
  average : ∀ (y : Plane) (s : ℝ), 0 < s → g ^ (P / 8) * r ≤ s → s ≤ r →
    openSquare y (3 * s) ⊆ openSquare x (3 * r) →
    |⨍ z in openSquare y s, (density η b r z - 1)| + |⨍ z in openSquare y s, stream η b r z| ≤
      C * tileEps g

/-- The conclusion of Lemma 12.5 for one drift `b`, §12.5: (i), (ii), and the three bounds of
(iii). `𝖥̃` is the corrected flux defect of `𝐚_r` relative to `ā_r`. -/
structure TileBounds (μ : Measure Drift) [IsFiniteMeasure μ] (C Q η P r : ℝ) (x : Plane)
    (b : Drift) : Prop where
  crude : TileCrude (coupling η Q r) P η r x b
  few : ∀ j : ℕ, IsTileGen (coupling η Q r) P r j → 1 < r / 3 ^ j →
    ({K : Fin 2 → Fin (3 ^ j) | ¬IsLocallyGood μ Q η P 3 (tileEps (coupling η Q r)) (r / 3 ^ j)
      (subCentre x r (3 ^ j) K) b}.ncard : ℝ) ≤ C
  average : ∀ j : ℕ, IsTileGen (coupling η Q r) P r j → ∀ K,
    |⨍ z in cell x r j K, (density η b r z - 1)| + |⨍ z in cell x r j K, stream η b r z| ≤
      C * tileEps (coupling η Q r)
  defect_le : ∀ j : ℕ, IsTileGen (coupling η Q r) P r j → ∀ K, r / 3 ^ j ≤ 1 ∨
      IsLocallyGood μ Q η P 3 (tileEps (coupling η Q r)) (r / 3 ^ j) (subCentre x r (3 ^ j) K) b →
    defect (cell x r j K) (density η b r) (stream η b r) (runningDiffusivity μ η r) ≤
      ENNReal.ofReal (C * tileEps (coupling η Q r))
  close : ∀ j : ℕ, IsTileGen (coupling η Q r) P r j → ∀ K, r / 3 ^ j ≤ 1 ∨
      IsLocallyGood μ Q η P 3 (tileEps (coupling η Q r)) (r / 3 ^ j) (subCentre x r (3 ^ j) K) b →
    OpNormLE (correctedFluxDefect (cell x r j K) (density η b r) (stream η b r)
        (runningDiffusivity μ η r) -
      localFluxDefect μ Q η P (tileEps (coupling η Q r)) (r / 3 ^ j) (subCentre x r (3 ^ j) K) b)
      (C * √(coupling η Q r))

end PlanarDrift
