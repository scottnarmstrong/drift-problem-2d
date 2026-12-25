module

public import PlanarDrift.Defs.Excess

/-! Subsection 12.2: Lemma 12.2 with its three steps (§12.2). Deterministic, in a square
of any side `l`; the constants are universal. A bound of the excess is a hypothesis
`excess z l ρ k σ ≤ ENNReal.ofReal E`.

The paper works in a square of side one and normalizes `Z_U(v) = 1`, `⨍v = 0`. Here the side is `l`,
and the norms are those of `Defs/Norms.lean`, in units of `l`: `v` is of order `l` and `∇v` of
order one. With `h = 3^{-m}` and `t = h^{1/10}` as in the paper, the cutoff function `ϑ` vanishes at
distance less than `t l` from the boundary. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- The cutoff functions `ϑ` of §12.2, for the square with centre `z` and side `l`: `0 ≤ ϑ ≤ 1`,
`ϑ = 0` at distance less than `t l` from the boundary, and `|∇ⁱϑ| ≤ A (t l)^{-i}` for `i = 1, 2`.
`Bg.Cutoff` with the sides `(1 - 4t)l` and `(1 - 2t)l` gives such a function with a universal `A`
which is one at distance more than `2 t l`, if `t < 1/4`. -/
structure IsCellCutoff (z : Plane) (l t A : ℝ) (θ : Plane → ℝ) : Prop where
  isTest : IsTest (openSquare z l) θ
  mem_Icc : ∀ x, θ x ∈ Icc (0 : ℝ) 1
  support : ∀ x, θ x ≠ 0 → x ∈ openSquare z ((1 - 2 * t) * l)
  bound_one : ∀ x, ‖iteratedFDeriv ℝ 1 θ x‖ ≤ A / (t * l)
  bound_two : ∀ x, ‖iteratedFDeriv ℝ 2 θ x‖ ≤ A / (t * l) ^ 2

/-- Step 1 of the proof of Lemma 12.2, §12.2 (`u.s12.energies`), with (12.7).
Let `v` be `𝐚`-harmonic in `U` with mean zero and `Z_U(v) ≤ 1`, let `H` be the harmonic function
with the boundary values of `v`, and let `ℰ(U) ≤ E ≤ 1` (in the paper `E = h³`). Then `v - H` is at
most `C E` in `H^{9/10}(U)`, `∇v - ∇H` is at most `C E` in `H^{-1/10}(U)` (this is the second term
of `funNorm`), and the localized energies of `v` and `H` differ by at most `C E t⁻²`.

Inputs: Proposition 6.4, Lemma 6.3 (i), (ii), `Bg.WeakSolH10`, and that multiplication by `∇ϑ` is
bounded
on the fields with finite `P_{1/10}`. -/
def Excess.HarmonicReplacement.Stmt : Prop :=
  ∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ E : ℝ),
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → E ∈ Icc (0 : ℝ) 1 →
    excess z l ρ k σ ≤ ENNReal.ofReal E →
    ∀ (v H : Plane → ℝ) (Dv DH : Plane → Plane), IsH1 (openSquare z l) v Dv →
      IsWeakSol (openSquare z l) ρ k 0 0 Dv → ⨍ x in openSquare z l, v x = 0 →
      avgEnergy (openSquare z l) ρ Dv ≤ 1 → IsH1 (openSquare z l) H DH →
      IsWeakSol (openSquare z l) (fun _ => 1) 0 0 0 DH →
      IsH10 (openSquare z l) (fun x => v x - H x) (fun x => Dv x - DH x) →
      funNorm (1 / 10) z l (fun x => v x - H x) (fun x => Dv x - DH x) ≤
          ENNReal.ofReal (C * E * l) ∧
        avgNorm 2 z l H ≤ ENNReal.ofReal (C * l) ∧
        ∀ (t : ℝ) (θ : Plane → ℝ), t ∈ Ioc (0 : ℝ) 1 → IsCellCutoff z l t A θ →
          |(⨍ x in openSquare z l, θ x * (ρ x * ‖Dv x‖ ^ 2)) -
            σ * ⨍ x in openSquare z l, θ x * ‖DH x‖ ^ 2| ≤ C * E / t ^ 2

/-- Step 2, (12.8), §12.2 (`u.s12.close`). Let `ℰ(U) ≤ h³` with `h = 3^{-m}`, let `v` be
`𝐚`-harmonic in `U` with `Z_U(v) ≤ 1`, and for each cell `V` of generation `m` let `u_V` be the
first function of the pair of `V` and `p_V = ⨍_V ∇v`. Then
`∑_V |V|/|U| ϑ(x_V) Z_V(v - u_V)² ≤ C h^{1/2}`.

The paper needs `√2 h ≤ t/2`, that is, `m ≥ 2`. For `m ≤ 1` the statement holds because each term is
at most `C Z_V(v)²`.

Inputs: `Excess.PairEnergy`, `Excess.FluxDefectPair`, (3.11), the bound `|p_V| ≤ C Z_V(v)`
(§12.1 with `Excess.FluxDefectPair`), `Excess.HarmonicReplacement` for `v - ⨍v`, the solution
`H` from `Bg.Dirichlet`, interior derivatives of `H` from `Bg.InteriorDerivatives`, and that the
average over `V` is a pairing with a field of finite `P_{1/10}`. -/
def Excess.CellPairs.Stmt : Prop :=
  ∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ : ℝ) (m : ℕ),
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 →
    excess z l ρ k σ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(3 * m : ℝ))) →
    ∀ (v : Plane → ℝ) (Dv : Plane → Plane), IsH1 (openSquare z l) v Dv →
      IsWeakSol (openSquare z l) ρ k 0 0 Dv → avgEnergy (openSquare z l) ρ Dv ≤ 1 →
      ∀ θ : Plane → ℝ, IsCellCutoff z l ((3 : ℝ) ^ (-(m : ℝ) / 10)) A θ →
      ∀ (u w φ : (Fin 2 → Fin (3 ^ m)) → Plane → ℝ)
        (Du Dw Dφ : (Fin 2 → Fin (3 ^ m)) → Plane → Plane),
        (∀ K, IsPair (cell z l m K) ρ k σ (⨍ x in cell z l m K, Dv x)
          (u K) (w K) (φ K) (Du K) (Dw K) (Dφ K)) →
        (9 ^ m : ℝ)⁻¹ * ∑ K, θ (subCentre z l (3 ^ m) K) *
          avgEnergy (cell z l m K) ρ (fun x => Dv x - Du K x) ^ 2 ≤ C * (3 : ℝ) ^ (-(m : ℝ) / 2)

/-- Step 3, (12.6), §12.2 (`u.s12.block`): the descent of `m` generations.
`C` does not depend on `m`. `E` and `M` are upper bounds of the defects and of the flux defects of
the cells of generation `m`.

Inputs: `Excess.CellPairs` with the cutoff of `Bg.Cutoff`, `Excess.FluxDefectPair`,
(3.11), Lemma 6.2 (i) (the defect is the least constant, for `𝐚` and `𝐚ᵗ`),
`Excess.FluxDefectTranspose`, `Coarse.excess_neg`. For small `m`, for which the cutoff vanishes,
Lemma 6.2 (ii). -/
def Excess.Block.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ : ℝ) (m : ℕ),
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 →
    excess z l ρ k σ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(3 * m : ℝ))) →
    ∀ E M : ℝ, 0 ≤ E → 0 ≤ M →
      (∀ K, defect (cell z l m K) ρ k σ ≤ ENNReal.ofReal E) →
      (∀ K, OpNormLE (fluxDefect (cell z l m K) ρ k σ) M) →
      defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(m : ℝ) / 20) * E + C * M)

/-- **Lemma 12.2**, §12.2, proof §12.2 and §12.2. `m`, `δ`, `C` are universal.
`E` is an upper bound of the defects of the cells of generation `n`.

Proof from `Excess.Block`: iterate over the generations `0, m, 2m, …, n`; the excess of a cell of
generation `j` is at most `3^{j/96}` times that of the square, by definition. -/
def Excess.Contraction.Stmt : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l →
    ∀ (ρ k : Plane → ℝ) (σ : ℝ), IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 →
    ∀ (n : ℕ) (E M : ℝ), m ∣ n → 0 ≤ E → 0 ≤ M →
      ENNReal.ofReal ((3 : ℝ) ^ ((n : ℝ) / 96)) * excess z l ρ k σ ≤ ENNReal.ofReal δ →
      (∀ j ≤ n, ∀ K, OpNormLE (fluxDefect (cell z l j K) ρ k σ) ((3 : ℝ) ^ ((j : ℝ) / 96) * M)) →
      (∀ K, defect (cell z l n K) ρ k σ ≤ ENNReal.ofReal E) →
      defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) / 30) * E + C * M)

end PlanarDrift
