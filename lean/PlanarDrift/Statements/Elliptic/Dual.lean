module

public import PlanarDrift.Defs.Coarse

/-! Proposition 6.4, gradients and fluxes in dual norms, §6.3.

`𝐚 = (ρ, k)` is arbitrary, so the statements hold for `𝐚` and `𝐚ᵗ`. They hold for squares of every
side `l`, in units of `l`: a gradient or a flux has the factor `l`, the energy
`Z = energyNorm □ ρ p` and `Y = divNorm (1/10) z l (𝐚∇v)`, §6.3, have none. The number `E` is
any bound of the excess, not necessarily at most one. The constants are universal. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- `u.TK.onescale`, Step 2 of Proposition 6.4, (6.18) and (6.19), §6.3: the
averages of flux and gradient over a square, for a solution of `-∇·(𝐚∇v) = ∇·g`. The norm on the
right is the seminorm, since the average of `g` can be subtracted. The factor `E` of the last term
is the crux: the function `φ` of the pair is small.

Inputs: `TK.PairExists`, `TK.PairIdentities` for `(ρ, k)` and `(ρ, -k)`; `TK.WeakNorm` for `u` and
`w`; `TK.NormsDual` with `α = 0` for `φ`; `Bg.WeakSolH10` to test with `φ`; `Bg.FracDuality`. -/
def TK.OneScale.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ E : ℝ) (ρ k : Plane → ℝ), 0 < l →
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E →
    excess z l ρ k σ ≤ ENNReal.ofReal E →
    ∀ (v : Plane → ℝ) (p g : Plane → Plane), IsH1 (openSquare z l) v p →
      MemLp g 2 (volume.restrict (openSquare z l)) → IsWeakSol (openSquare z l) ρ k g 0 p →
      ENNReal.ofReal (l * ‖⨍ x in openSquare z l, (flux ρ k p x - σ • p x)‖) ≤
          ENNReal.ofReal (C * E * energyNorm (openSquare z l) ρ p) +
            ENNReal.ofReal (C * E * (1 + E) * l) * fracSemi (1 / 10) z l g ∧
        ENNReal.ofReal (l * ‖⨍ x in openSquare z l, p x‖) ≤
          ENNReal.ofReal (C * (1 + E) * energyNorm (openSquare z l) ρ p) +
            ENNReal.ofReal (C * E * (1 + E) * l) * fracSemi (1 / 10) z l g

/-- Step 3 of Proposition 6.4, §6.3, for a right side `∇·g` with a field `g` of order `1/10`. From
`TK.OneScale` in all cells, whose excess is at most `3^{i/96} E`, with `TK.Averages`,
`TK.CellMeanNorm` and `TK.CellSum`. The two series are `∑ ℓ^{1/10-1/96}` and `∑ ℓ^{1/5-2/96}`,
`ℓ = 3^{-i}`. -/
def TK.DualField.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ E : ℝ) (ρ k : Plane → ℝ), 0 < l →
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E →
    excess z l ρ k σ ≤ ENNReal.ofReal E →
    ∀ (v : Plane → ℝ) (p g : Plane → Plane) (Y : ℝ), IsH1 (openSquare z l) v p → 0 ≤ Y →
      MemLp g 2 (volume.restrict (openSquare z l)) → IsWeakSol (openSquare z l) ρ k g 0 p →
      ENNReal.ofReal l * fracSemi (1 / 10) z l g ≤ ENNReal.ofReal Y →
      ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => flux ρ k p x - σ • p x) ≤
          ENNReal.ofReal (C * E * (energyNorm (openSquare z l) ρ p + (1 + E) * Y)) ∧
        ENNReal.ofReal l * negNorm (1 / 10) z l p ≤
          ENNReal.ofReal (C * (1 + E) * (energyNorm (openSquare z l) ρ p + E * Y))

/-- Proposition 6.4 (i), the first two estimates, §6.3: the flux of `v` is close to `σ∇v` if the
excess is small, and `v - ⨍ v`, its gradient and its flux are bounded, all in weak norms. The
hypothesis that `∇·(𝐚∇v)` is in `H^{-9/10}` is the bound `Y` of its norm; for `v ∈ H¹` and bounded
coefficients it holds for some `Y`. A user bounds `Y` directly, or by `TK.SourceBounds`. -/
def TK.Dual.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ E Y : ℝ) (ρ k : Plane → ℝ), 0 < l →
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E → 0 ≤ Y →
    excess z l ρ k σ ≤ ENNReal.ofReal E →
    ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z l) v p →
      divNorm (1 / 10) z l (flux ρ k p) ≤ ENNReal.ofReal Y →
      ENNReal.ofReal l * negNorm (1 / 10) z l (fun x => flux ρ k p x - σ • p x) ≤
          ENNReal.ofReal (C * E * (energyNorm (openSquare z l) ρ p + (1 + E) * Y)) ∧
        funNorm (1 / 10) z l (fun x => v x - ⨍ y in openSquare z l, v y) p +
            ENNReal.ofReal l * negNorm (1 / 10) z l (flux ρ k p) ≤
          ENNReal.ofReal (C * (1 + E) * (energyNorm (openSquare z l) ρ p + E * Y))

/-- Proposition 6.4 (ii), the two estimates for `v ∈ H¹₀(□)`, §6.3, proof §§6.3–6.4. -/
def TK.DualZero.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ E Y : ℝ) (ρ k : Plane → ℝ), 0 < l →
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E → 0 ≤ Y →
    excess z l ρ k σ ≤ ENNReal.ofReal E →
    ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH10 (openSquare z l) v p →
      divNorm (1 / 10) z l (flux ρ k p) ≤ ENNReal.ofReal Y →
      energyNorm (openSquare z l) ρ p ≤ C * (1 + E) * Y ∧
        funNorm (1 / 10) z l v p ≤ ENNReal.ofReal (C * (1 + E) ^ 2 * Y)

end PlanarDrift
