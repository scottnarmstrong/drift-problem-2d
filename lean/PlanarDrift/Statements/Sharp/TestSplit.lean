module

public import PlanarDrift.Statements.Sharp.Test

/-! Section 13, Lemma 13.1, Step 1, §13.1: the residual is separated from the flux,
(13.3). All statements are deterministic, for any field `𝐚 = (ρ, k)` with a small excess and
any field `𝐞`, in squares of any side. The constants depend neither on the bounds of `ρ`, `ρ⁻¹`,
`k` in `IsCoeff` nor on the length. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-- (13.4) and §13.1: the `𝐚`-harmonic function `w` in a square with the boundary values
`x₁` is close to `x₁`, and its flux to `σ p`, in weak norms, with an error linear in the excess. `q`
is the gradient of `w`. The two identities are used for the energies of the tiles, §13.1.

Proof: `w - x₁ ∈ H¹₀`, so `⨍ q = p` (`Bg.H10MeanGrad`) and `Z(w)² = p·⨍𝐚∇w` (`Bg.WeakSolH10`);
`TK.FluxGradient` gives `Z² ≤ σ + 2 E Z`. Then `TK.WeakNorm`; `TK.NormsDual` with `α = 0` for `w -
x₁`, whose equation is `-σ Δ(w - x₁) = ∇·((𝐚-σ)∇w)`. -/
def Sharp.Test.AffineSolution.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ E : ℝ) (ρ k : Plane → ℝ), 0 < l →
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → E ∈ Icc (0 : ℝ) 1 →
    excess z l ρ k σ ≤ ENNReal.ofReal E →
    ∀ (w : Plane → ℝ) (q : Plane → Plane), IsH1 (openSquare z l) w q →
      IsWeakSol (openSquare z l) ρ k 0 0 q →
      IsH10 (openSquare z l) (fun x => w x - x 0) (fun x => q x - unitX) →
      ⨍ x in openSquare z l, q x = unitX ∧
      avgEnergy (openSquare z l) ρ q ^ 2 = ⟪unitX, ⨍ x in openSquare z l, flux ρ k q x⟫ ∧
      avgEnergy (openSquare z l) ρ q ≤ C ∧
      avgNorm 2 z l (fun x => w x - x 0) ≤ ENNReal.ofReal (C * E * l) ∧
      negNorm (1 / 10) z l (fun x => q x - unitX) ≤ ENNReal.ofReal (C * E) ∧
      negNorm (1 / 10) z l (fun x => flux ρ k q x - σ • q x) ≤ ENNReal.ofReal (C * E)

/-- §13.1, in one square: a solution `u` of `-∇·(𝐚∇u) + 𝐞·∇u = 0` and an `𝐚`-harmonic function
`w` in the square `9B`, where `B` has the centre `y` and the side `l`. If `‖u‖ ≤ M` and `‖u - w‖ ≤ d
M`, and if `l 𝐞` is at most `d` in `C^{1/8}` and the excess at most `E ≤ 1`, then `∇(u-w)` is of
order `d M`, and `(𝐚-σ)∇(u-w)` of order `E d M`, in the norm of order `-1/10` in `2B`.

Proof: `TK.Interior` in `9B` (`L = 3l`, `c₂ = -1`, `g = 0`) bounds `∇u` in `6B`; `TK.Product` and
`TK.SourceBounds` with `s' = 1/10` bound the norm of `𝐞·∇u` in `H^{-9/10}(3B)` by `C d M`, after
`TK.GridChange` from `6B` to `3B`; `TK.SourceField` (with `c = 0`) writes it as `∇·g`; `TK.Interior`
in `3B` for `u - w`. -/
def Sharp.Test.InteriorCompare.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (y : Plane) (l σ E d M : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane), 0 < l →
    IsCoeff (openSquare y (9 * l)) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → E ∈ Icc (0 : ℝ) 1 →
    d ∈ Icc (0 : ℝ) 1 → 0 ≤ M → excess y (9 * l) ρ k σ ≤ ENNReal.ofReal E →
    ENNReal.ofReal l * holderNorm (1 / 8) y (9 * l) e ≤ ENNReal.ofReal d →
    ∀ (u w : Plane → ℝ) (p q : Plane → Plane), IsH1 (openSquare y (9 * l)) u p →
      IsH1 (openSquare y (9 * l)) w q →
      IsWeakSol (openSquare y (9 * l)) ρ k 0 (fun x => -⟪e x, p x⟫) p →
      IsWeakSol (openSquare y (9 * l)) ρ k 0 0 q →
      avgNorm 2 y (9 * l) u ≤ ENNReal.ofReal M →
      avgNorm 2 y (9 * l) (fun x => u x - w x) ≤ ENNReal.ofReal (d * M) →
      ENNReal.ofReal l * negNorm (1 / 10) y (2 * l) (fun x => p x - q x) ≤
          ENNReal.ofReal (C * d * M) ∧
        ENNReal.ofReal l * negNorm (1 / 10) y (2 * l)
            (fun x => flux ρ k p x - flux ρ k q x - σ • (p x - q x)) ≤
          ENNReal.ofReal (C * E * d * M)

/-- **(13.3)**, §13.1, with the error `C d²`. The square `□` has the centre `0` and the
side `L ∈ [L₀, 3L₀]`, and it contains `V`; `d ≤ 1` bounds the norm of `𝐞` in `C^{1/8}(□)`, the
excess of `□` and the norm of `u - x₁` in `L²(V)`. The number `C` depends on `V`, `φ`, `L₀`.

Proof, for small `d` (for the others a bound linear in `d` is enough), from
`Sharp.Test.AffineSolution` in `□` and `Sharp.Test.InteriorCompare`: as `x₁` is harmonic, the left
side is `∫φ 𝐞·∇u + ∫∇φ·(𝐚-σ)∇u`. Cover the support of `φ` by finitely many squares `B` with `9B ⊆ V`
(a choice which depends on `V`, `φ` only) with a smooth partition of unity. In `9B` the excess is at
most `C d` by `TK.SquaresCover` with the one square `□`. The norms of `φ_i 𝐞` and `∇φ_i` of order
`1/10` are at most `C d` and `C` (`TK.PosOfDecay`, `TK.Product`), and `Bg.FracDuality` pairs them
with the differences, `∇u - p = ∇(u-w) + (∇w-p)`, where the last one is estimated in `□`. -/
def Sharp.Test.Split.Stmt : Prop :=
  ∀ (V : Set Plane) (φ : Plane → ℝ) (L₀ : ℝ), IsOpen V → 0 < L₀ → V ⊆ openSquare 0 L₀ →
    IsTest V φ → ∃ C : ℝ, 0 < C ∧
    ∀ (L σ d : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane), L ∈ Icc L₀ (3 * L₀) →
      IsCoeff (openSquare 0 L) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → d ∈ Icc (0 : ℝ) 1 →
      ContinuousOn e (openSquare 0 L) → excess 0 L ρ k σ ≤ ENNReal.ofReal d →
      holderNorm (1 / 8) 0 L e ≤ ENNReal.ofReal d →
      ∀ (u w : Plane → ℝ) (p q : Plane → Plane), IsH1 V u p →
        IsWeakSol V ρ k 0 (fun x => -⟪e x, p x⟫) p →
        eLpNorm (fun x => u x - x 0) 2 (volume.restrict V) ≤ ENNReal.ofReal d →
        IsH1 (openSquare 0 L) w q → IsWeakSol (openSquare 0 L) ρ k 0 0 q →
        IsH10 (openSquare 0 L) (fun x => w x - x 0) (fun x => q x - unitX) →
        |σ * (∫ x in V, (u x - x 0) * Δ φ x) - (∫ x, φ x * ⟪e x, unitX⟫) -
            ∫ x in openSquare 0 L, ⟪∇ φ x, flux ρ k q x - σ • q x⟫| ≤ C * d ^ 2

end PlanarDrift
