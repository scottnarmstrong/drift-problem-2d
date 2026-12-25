module

public import PlanarDrift.Statements.Sharp.TestSplit
public import PlanarDrift.Statements.Sharp.Hoeffding

/-! Section 13, Lemma 13.1, Step 2, §13.1: the flux defects of the tiles average out.

The first four statements are deterministic, in units of `r`. Then the flux defect of `□_z` for the
gauge at the length `r₀`, in the original units, is compared with its conditional expectation
`𝖬_z`, which is `Scales.localFlux`; the sum of the `𝖬_z` is `o(g^{1/2})`. Matrices are treated by
entries where probability occurs.

**A different route for §13.1.** The paper replaces `𝖥` by `𝖥̃` with a summation by parts over
the edges of the tiles. Here (3.3) is integrated by parts in `□` against `∂φ`, and in each
tile only the difference of `∂φ` and its average is left, which is at most `C h`. No edges occur. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-! ### Deterministic estimates in the tiles -/

/-- §13.1: the energies of `w - u_I` in the tiles, where `(u_I, w_I)` is the pair of `I` and
`p`. By `Bg.OddTiles` the sum of the terms with `w` is that over `□`.

Proof: `Excess.PairEnergy` with `v = w` in each tile; the term with `Dφ_I` vanishes, since `w` is
`𝐚`-harmonic (`Bg.WeakSolH10`); the hypotheses `mean` and `energy` on `w`, which are proved in
`Sharp.Test.AffineSolution`, cancel the other terms, `Z(w)² - p·⨍(𝐚+σ)∇w + σ = 0`; `Z_I(w_I) ≤ C
δ` by `Excess.FluxDefectPair`, where the defect of a tile is at most its excess. -/
def Sharp.Test.TileEnergy.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (h δ σ : ℝ) (m : ℕ) (ρ k : Plane → ℝ), 0 < h → δ ∈ Icc (0 : ℝ) 1 →
    σ ∈ Icc (1 / 2 : ℝ) 2 → IsCoeff (openSquare 0 ((2 * m + 1) * h)) ρ k →
    (∀ z ∈ tileBox m, excess (h • latticePoint z) h ρ k σ ≤ ENNReal.ofReal δ) →
    ∀ (w : Plane → ℝ) (q : Plane → Plane), IsH1 (openSquare 0 ((2 * m + 1) * h)) w q →
      IsWeakSol (openSquare 0 ((2 * m + 1) * h)) ρ k 0 0 q →
      ⨍ x in openSquare 0 ((2 * m + 1) * h), q x = unitX →
      avgEnergy (openSquare 0 ((2 * m + 1) * h)) ρ q ^ 2 =
        ⟪unitX, ⨍ x in openSquare 0 ((2 * m + 1) * h), flux ρ k q x⟫ →
      ∀ (u v ψ : (Fin 2 → ℤ) → Plane → ℝ) (Du Dv Dψ : (Fin 2 → ℤ) → Plane → Plane),
        (∀ z ∈ tileBox m, IsPair (openSquare (h • latticePoint z) h) ρ k σ unitX (u z) (v z) (ψ z)
          (Du z) (Dv z) (Dψ z)) →
        ∑ z ∈ tileBox m, h ^ 2 *
            avgEnergy (openSquare (h • latticePoint z) h) ρ (fun x => q x - Du z x) ^ 2 ≤
          C * δ ^ 2 * ((2 * m + 1) * h) ^ 2

/-- §13.1 in one tile `I`, with centre `z` and side `h`: for an `𝐚`-harmonic function in `I`
with the gradient `q`, a field `Φ` of class `C¹` (it is `∇φ`) and the pair of `I` and `p`, the
average of `Φ·(𝐚-σ)q` is that of `Φ`, times `𝖥(I)p`. The excess of `I` is at most `E`.

Proof: `h` times the norm of `Φ - ⨍Φ` of order `1/10` is at most `C h² B` (`TK.PosOfDecay`), paired
with `TK.WeakNorm`; then `TK.FluxGradient` for the harmonic function `w - u_I`, and `𝖥(I)p =
⨍(𝐚-σ)∇u_I` by `Excess.FluxDefectPair`. -/
def Sharp.Test.TileOne.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (h σ E B : ℝ) (ρ k : Plane → ℝ) (Φ : Plane → Plane), 0 < h →
    σ ∈ Icc (1 / 2 : ℝ) 2 → E ∈ Icc (0 : ℝ) 1 → IsCoeff (openSquare z h) ρ k →
    excess z h ρ k σ ≤ ENNReal.ofReal E →
    ContDiff ℝ 1 Φ → (∀ x, ‖Φ x‖ ≤ B ∧ ‖fderiv ℝ Φ x‖ ≤ B) →
    ∀ (w : Plane → ℝ) (q : Plane → Plane), IsH1 (openSquare z h) w q →
      IsWeakSol (openSquare z h) ρ k 0 0 q →
      ∀ (u v ψ : Plane → ℝ) (Du Dv Dψ : Plane → Plane),
        IsPair (openSquare z h) ρ k σ unitX u v ψ Du Dv Dψ →
        |(⨍ x in openSquare z h, ⟪Φ x, flux ρ k q x - σ • q x⟫) -
            ⟪⨍ x in openSquare z h, Φ x, matVec (fluxDefect (openSquare z h) ρ k σ) unitX⟫| ≤
          C * B * E * (h * avgEnergy (openSquare z h) ρ q +
            avgEnergy (openSquare z h) ρ (fun x => q x - Du x))

/-- §13.1: `∫∇φ·(𝐚-σ)∇w = ∑_I |I| q_I·𝖥(I)p + O(hδ + δ²)`, where `q_I` is the average of `∇φ`
over `I`. The number `C` depends on `φ`, `L₀`, `C₁`.

Assembly: `Sharp.Test.TileFlux.proof_of`, from `Sharp.Test.AffineSolution` in `□`, `TK.PairExists`
in each tile, `Sharp.Test.TileOne`, `Sharp.Test.TileEnergy`, `Bg.OddTiles`, and the Cauchy–Schwarz
inequality for the sums `∑ h² Z_I`. -/
def Sharp.Test.TileFlux.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (L₀ C₁ : ℝ), 0 < L₀ → 0 < C₁ → IsTest (openSquare 0 L₀) φ → ∃ C : ℝ, 0 < C ∧
    ∀ (δ σ h : ℝ) (m : ℕ) (β e : Plane → Plane) (ρ k : Plane → ℝ),
      IsTiledGauge C₁ δ σ h m β ρ k e → C₁ * δ ≤ 1 → (2 * m + 1) * h ∈ Icc L₀ (3 * L₀) →
      ∀ (w : Plane → ℝ) (q : Plane → Plane), IsH1 (openSquare 0 ((2 * m + 1) * h)) w q →
        IsWeakSol (openSquare 0 ((2 * m + 1) * h)) ρ k 0 0 q →
        IsH10 (openSquare 0 ((2 * m + 1) * h)) (fun x => w x - x 0) (fun x => q x - unitX) →
        |(∫ x in openSquare 0 ((2 * m + 1) * h), ⟪∇ φ x, flux ρ k q x - σ • q x⟫) -
            ∑ z ∈ tileBox m, h ^ 2 * ⟪⨍ x in openSquare (h • latticePoint z) h, ∇ φ x,
              matVec (fluxDefect (openSquare (h • latticePoint z) h) ρ k σ) unitX⟫| ≤
          C * (h * δ + δ ^ 2)

/-- §13.1: the flux defects may be replaced by the corrected ones, up to `C h δ`.

Proof (not that of the paper): with `ψ = σ ∂₁φ` the difference is a sum of `-∑ h² ⨍_I(ρ-1) ⨍_I ψ`
and the similar term with `k` and `J`. It is `-∫(ρ-1)ψ + ∑ ∫_I (ρ-1)(ψ - ⨍_Iψ)`, and `ρ - 1 =
h²∇·𝐞`, `k = h² curl 𝐞`. The integral of `∇·(ψ𝐞)` over `□` is
zero, since `ψ𝐞` vanishes on the boundary. So the difference is a sum of the numbers
`h² ∫_I ∇·((ψ - ⨍_Iψ) 𝐞)`, each at most `C h² · h δ` by `Bg.DivergenceMean`, since the field is at
most `C h δ/h` on the boundary of the tile. Inputs: `Bg.OddTiles`, `Bg.DivergenceMean`. -/
def Sharp.Test.CorrectedSum.Stmt : Prop :=
  ∀ (φ : Plane → ℝ) (L₀ C₁ : ℝ), 0 < L₀ → 0 < C₁ → IsTest (openSquare 0 L₀) φ → ∃ C : ℝ, 0 < C ∧
    ∀ (δ σ h : ℝ) (m : ℕ) (β e : Plane → Plane) (ρ k : Plane → ℝ),
      IsTiledGauge C₁ δ σ h m β ρ k e → (2 * m + 1) * h ∈ Icc L₀ (3 * L₀) →
      |∑ z ∈ tileBox m, h ^ 2 * ⟪⨍ x in openSquare (h • latticePoint z) h, ∇ φ x,
          matVec (correctedFluxDefect (openSquare (h • latticePoint z) h) ρ k σ -
            fluxDefect (openSquare (h • latticePoint z) h) ρ k σ) unitX⟫| ≤ C * (h * δ)

/-- Steps 1 and 2 for one realization: (13.3) with the corrected flux defects of the tiles.
The number `C` depends on `V`, `φ`, `L₀`, `C₁`; `d` bounds `𝐞` in `C^{1/8}(□)` and `u - x₁`.

Assembly: `Sharp.Test.Deterministic.proof_of`, from `Sharp.Test.Split`, `Sharp.Test.TileFlux`,
`Sharp.Test.CorrectedSum`; `w` exists by `Bg.Dirichlet`. -/
def Sharp.Test.Deterministic.Stmt : Prop :=
  ∀ (V : Set Plane) (φ : Plane → ℝ) (L₀ C₁ : ℝ), IsOpen V → 0 < L₀ → V ⊆ openSquare 0 L₀ →
    0 < C₁ → IsTest V φ → ∃ C : ℝ, 0 < C ∧
    ∀ (δ σ h d : ℝ) (m : ℕ) (β e : Plane → Plane) (ρ k : Plane → ℝ),
      IsTiledGauge C₁ δ σ h m β ρ k e → (2 * m + 1) * h ∈ Icc L₀ (3 * L₀) →
      C₁ * δ / h ^ 2 ≤ d → d ≤ 1 →
      ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH1 V u p →
        IsWeakSol V ρ k 0 (fun x => -⟪e x, p x⟫) p →
        eLpNorm (fun x => u x - x 0) 2 (volume.restrict V) ≤ ENNReal.ofReal d →
        |σ * (∫ x in V, (u x - x 0) * Δ φ x) - (∫ x, φ x * ⟪e x, unitX⟫) -
            ∑ z ∈ tileBox m, h ^ 2 * ⟪⨍ x in openSquare (h • latticePoint z) h, ∇ φ x,
              matVec (correctedFluxDefect (openSquare (h • latticePoint z) h) ρ k σ) unitX⟫| ≤
          C * (d ^ 2 + h * δ)

/-! ### Local flux defects -/

namespace Scales

variable (S : Scales)

/-- The matrix `𝖥̃(□_z; 𝐚_{r₀}, σ)`, §13.1, for the drift `b`. -/
noncomputable def fluxCell (z : Fin 2 → ℤ) (b : Drift) : Matrix (Fin 2) (Fin 2) ℝ :=
  correctedFluxDefect (openSquare (S.r₀ • latticePoint z) S.r₀) (density S.η b S.r₀)
    (stream S.η b S.r₀) S.σ

/-- The matrix `𝖬_z = 𝔼[1_{𝒢(□_z)} 𝖥̃(□_z; 𝐚_{r₀}, σ) | 𝐛|_{N□_z}]`, §13.1, by its entries: an
integral against the one kernel of the halo, as for `Scales.localField`. -/
noncomputable def localFlux (z : Fin 2 → ℤ) (b : Drift) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  Drift.localMean S.μ (S.haloAt z) (S.good z) (fun d => S.fluxCell z d i j) b

end Scales

/-- The corrected flux defect does not depend on the unit of length: with `S = r` and `a = 0` the
matrix of the tile `openSquare (h z) h` in units of `r` is `S.fluxCell z b`. From `CG.Affine` for
the quadratic form, and a change of variables in the two averages. -/
def Sharp.Test.FluxUnits.Stmt : Prop :=
  ∀ (a z : Plane) (S l σ : ℝ) (ρ k : Plane → ℝ), 0 < S → 0 < l →
    correctedFluxDefect (openSquare z l) (rescale a S ρ) (rescale a S k) σ =
      correctedFluxDefect (openSquare (a + S • z) (S * l)) ρ k σ

/-- §13.1: the corrected flux defects at the length `s` of two drifts which are equal in the
halo `N□`, if `𝒢(□)` holds for both, are equal up to `C δ²`, and at most `C δ`. Deterministic; `C`
is universal, and `ε₀` depends on `P`.

Proof: `Excess.Transfer` with `r = s`, `ε = C δ` and `K = ⌈5P⌉ + 1`. The gauges are local gauges
of one drift in `3□ ⊆ N□` (`Excess.LocalGauge`). The excess of `3□` is at most `C δ` by
`TK.SquaresCover` for the nine central ones of the `N²` squares, and `s 𝐞` and `s(𝐞 - 𝐞(x))` are
at most `2δ` in `C^{9/10}(3□)`. The norm of the quotient of the densities in `L²(3□)` is at most
`N g^{-2P}`, which is at most `(Cδ)^{-K}` because `C δ ≤ g^{2/5}` and `C δ N ≤ 1`. Closest proof:
`Excess.TileCompletion` (`Proofs/Excess/TilesA`), where `N = 3` and the lengths are different;
here `σ = ā_s` does not change, and the hypotheses `TileCrude`, `TileResidual` are replaced by
`𝒢(□)` for `b`. -/
def Sharp.Test.FluxCompletion.Stmt : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ P : ℝ, 0 ≤ P → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (μ : Measure Drift) (Q η δ s : ℝ) (N : ℕ) (x : Plane) (b d : Drift), 0 < η → 0 < s → Odd N →
      3 ≤ N → 0 < δ → N * δ ≤ ε₀ → runningDiffusivity μ η s ∈ Icc (1 / 2 : ℝ) 2 →
      0 < coupling η Q s → coupling η Q s ≤ 1 → C * δ ≤ coupling η Q s ^ (2 / 5 : ℝ) →
      IsGoodHalo μ Q η P N δ s x b → IsCompletion μ Q η P N δ s x b d →
      OpNormLE (correctedFluxDefect (openSquare x s) (density η b s) (stream η b s)
          (runningDiffusivity μ η s)) (C * δ) ∧
        OpNormLE (correctedFluxDefect (openSquare x s) (density η b s) (stream η b s)
            (runningDiffusivity μ η s) -
          correctedFluxDefect (openSquare x s) (density η d s) (stream η d s)
            (runningDiffusivity μ η s)) (C * δ ^ 2)

/-- The matrices `𝖬_z`, §13.1: `𝖥̃(□_z)` is a measurable function of the drift, at most `C δ`
on `𝒢(□_z)`; `𝖬_z` is determined by the drift in the halo, at most `C δ` for every drift, and its
expectation does not depend on `z`, by (P1), since `r₀` is an integer. `C` is universal.

Inputs: `Gauge.NormsMeasurable`, `Residual.GoodMeasurable`; `Excess.FluxDefectPair` and
`Bg.DivergenceMean` for the bound, as in `Excess.LocalFluxBound`; `Residual.LocalMean` (i), (iii),
(iv); for the expectation, `𝔼[𝖬_z] = 𝔼[1_{𝒢(□_z)} 𝖥̃(□_z)]`, and the gauge is equivariant under
shifts, as in `Residual.LocalShift` (`Proofs/Residual/LeadingA/Shift.lean`). -/
def Sharp.Test.LocalFlux.Stmt : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ S : Scales, IsDriftLaw S.μ S.Q → 0 < S.η → 1 ≤ S.r₀ → Odd S.N → 3 ≤ S.N →
    S.δ ∈ Icc (0 : ℝ) 1 → S.σ ∈ Icc (1 / 2 : ℝ) 2 → ∀ (z : Fin 2 → ℤ) (i j : Fin 2),
      Measurable (fun b => S.fluxCell z b i j) ∧
      (∀ b ∈ S.good z, |S.fluxCell z b i j| ≤ C * S.δ) ∧
      Measurable[Drift.sigma (S.haloAt z)] (fun b => S.localFlux z b i j) ∧
      (∀ b, |S.localFlux z b i j| ≤ C * S.δ) ∧
      ∫ b, S.localFlux z b i j ∂S.μ = ∫ b, S.localFlux 0 b i j ∂S.μ

/-- §13.1: `|𝖥̃(I_z) - 𝖬_z| ≤ C δ²` for all tiles, almost surely, if `𝒢(□_z)` holds and `□_z`
is locally good. The null set depends neither on `z` nor on the entries.

Assembly: `Sharp.Test.FluxLocal.proof_of`, from `Sharp.Test.FluxCompletion`, `Sharp.Test.LocalFlux`,
`Residual.GoodMeasurable`, `Residual.CompletionExists` (i) and `Residual.CompletionAverage` (in the
form `average_compare` of `Proofs/Residual/Large/Cell.lean`, with `v = g_{r₀}²`). -/
def Sharp.Test.FluxLocal.Stmt : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ P : ℝ, 0 ≤ P → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : Scales, S.P = P →
    IsDriftLaw S.μ S.Q → 0 < S.η → 1 ≤ S.r₀ → Odd S.N → 3 ≤ S.N → 0 < S.δ → S.δ ≤ 1 →
    S.N * S.δ ≤ ε₀ → S.σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < coupling S.η S.Q S.r₀ →
    coupling S.η S.Q S.r₀ < 1 → C * S.δ ≤ coupling S.η S.Q S.r₀ ^ (2 / 5 : ℝ) →
    coupling S.η S.Q S.r₀ ^ 2 ≤ S.δ →
    ∀ᵐ b ∂S.μ, ∀ z, b ∈ S.good z →
      IsLocallyGood S.μ S.Q S.η S.P S.N S.δ S.r₀ (S.r₀ • latticePoint z) b →
      ∀ i j, |S.fluxCell z b i j - S.localFlux z b i j| ≤ C * S.δ ^ 2

/-- §13.1: almost surely the sum of `|I_z| q_z·𝖬_z p` over the tiles in `□` is `o(g^{1/2})`;
`q_z` is the average of `∇φ` over the tile.

Assembly: `Sharp.LocalSums` with `X_z = h² q_z·𝖬_z p` and `B_z = C h² δ`: `(N+1)² ∑ B_z² ≤ C N² h²
δ² ≤ C g^{1.19}` by `Sharp.Test.Numbers`; the sum of the expectations is `∑ h² q_z · 𝔼[𝖬_0] p =
0`, because `∫∇φ = 0` and `□ ⊇ openSquare 0 L₀`; `Sharp.Test.LocalFlux`, `Bg.OddTiles`. -/
def Sharp.Test.FluxSum.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ A : ℝ, 100 ≤ A →
    AtAllLengths μ Q A fun S => ∀ (φ : Plane → ℝ) (L₀ : ℝ), 0 < L₀ → IsTest (openSquare 0 L₀) φ →
      ∀ᵐ b ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        |∑ z ∈ tileBox ((S (2 ^ n)).halfTiles L₀), (S (2 ^ n)).h ^ 2 *
            ⟪⨍ x in openSquare ((S (2 ^ n)).h • latticePoint z) (S (2 ^ n)).h, ∇ φ x,
              matVec ((S (2 ^ n)).localFlux z b) unitX⟫| ≤ ε * √(S (2 ^ n)).g

end PlanarDrift
