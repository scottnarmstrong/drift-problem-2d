module

public import PlanarDrift.Defs.Coarse
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! Proposition 6.9, harmonic approximation, with its steps: §§6.4–6.5. Units as in
`Statements/Elliptic/Interior.lean`: the square `□` has any centre `z` and any side `L > 0`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-- `u.TK.harmonic.weak`, Step 1, (6.26), §6.5: the function `h` (`f̄` in the
paper) in the square `W = (7/3)□`, with the boundary values of `f`; the estimates in the weak norms,
and the bound of the functional `-∇·(𝐚∇f) - c₃ h` in `H^{-9/10}(W)`, §6.5. `A` and `B` bound
`‖f‖` and `g`.

Proof: `h` exists by `Bg.Dirichlet`, since `-c₃ ≥ 0`, and is smooth in `W` by
`Bg.InteriorDerivatives`; `TK.InteriorEnergy` with `K = 1` bounds `f` in `W`; then `TK.NormsDual`
with `α = -c₃` for `f - h`, `TK.Product`, `TK.SourceBounds`. -/
def TK.HarmonicWeak.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (L σ δ : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane), 0 < L →
    0 ≤ δ → δ ≤ 1 → IsCoeff (openSquare z (3 * L)) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 →
    excess z (3 * L) ρ k σ ≤ ENNReal.ofReal δ →
    ENNReal.ofReal L * holderNorm (1 / 8) z (3 * L) e ≤ ENNReal.ofReal δ →
    ∀ c₁ c₂ c₃ : ℝ, |c₁| ≤ 10 → |c₂| ≤ 10 → c₃ ≤ 0 → |c₃| * L ^ 2 ≤ 10 →
    ∀ (g : Plane → Plane) (f : Plane → ℝ) (p : Plane → Plane) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      IsH1Loc (openSquare z (3 * L)) f p →
      IsPerturbedSol (openSquare z (3 * L)) ρ k e c₁ c₂ c₃ g f p →
      avgNorm 2 z (3 * L) f ≤ ENNReal.ofReal A →
      ENNReal.ofReal L * posNorm (1 / 10) z (3 * L) g ≤ ENNReal.ofReal B →
      ∃ h : Plane → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) h (openSquare z (7 / 3 * L)) ∧
        (∀ x ∈ openSquare z (7 / 3 * L), -(σ * Δ h x) = c₃ * h x) ∧
        IsH1 (openSquare z (7 / 3 * L)) h (∇ h) ∧
        IsH10 (openSquare z (7 / 3 * L)) (fun x => f x - h x) (fun x => p x - ∇ h x) ∧
        funNorm (1 / 10) z (7 / 3 * L) (fun x => f x - h x) (fun x => p x - ∇ h x) +
            ENNReal.ofReal L * negNorm (1 / 10) z (7 / 3 * L)
              (fun x => flux ρ k p x - σ • ∇ h x) ≤ ENNReal.ofReal (C * (δ * A + B)) ∧
        sourceNorm (1 / 10) z (7 / 3 * L) (fun φ r => ∫ x in openSquare z (7 / 3 * L),
          (⟪flux ρ k p x, r x⟫ - c₃ * h x * φ x)) ≤ ENNReal.ofReal (C * (δ * A + B))

/-- Step 2 of Proposition 6.9, §6.5: the bound of `f - h` at the points whose concentric square
of side `κ l` is contained in the square of side `l` (in the paper `(7/3)□` and `1/6`). Here `h` is
any solution of `-σ Δh = c₃ h`, and `f` is any function which satisfies the equation of `h` up to a
functional of norm `ν` and is `ν`-close to `h`; `M` bounds `h`, and `δ M ≤ ν ≤ M` as at §6.5. The
excess of `(7/3)□` is at most `K δ` if that of `3□` is at most `δ` (`TK.SquaresCover`).

Proof: `TK.Telescope`, whose hypothesis is verified as in the paper, (6.27), with
`TK.NormsSource`, `TK.Scaling`, `TK.SquaresCover`, `TK.NormsDual` for `v_V - h`, `TK.Dual` for
`v_V`; the derivatives of `h` are bounded by `Bg.InteriorDerivatives`. -/
def TK.HarmonicSup.Stmt : Prop :=
  ∀ K κ : ℝ, 0 < κ → ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ δ c₃ M ν : ℝ) (ρ k : Plane → ℝ), 0 < l →
    0 ≤ δ → δ ≤ 1 → IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 →
    excess z l ρ k σ ≤ ENNReal.ofReal (K * δ) → |c₃| * l ^ 2 ≤ 90 → 0 ≤ M → δ * M ≤ ν → ν ≤ M →
    ∀ (f h : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z l) f p →
      ContinuousOn f (openSquare z l) → ContDiffOn ℝ (⊤ : ℕ∞) h (openSquare z l) →
      (∀ x ∈ openSquare z l, -(σ * Δ h x) = c₃ * h x) → IsH1 (openSquare z l) h (∇ h) →
      avgNorm 2 z l h ≤ ENNReal.ofReal M →
      funNorm (1 / 10) z l (fun x => f x - h x) (fun x => p x - ∇ h x) ≤ ENNReal.ofReal ν →
      sourceNorm (1 / 10) z l (fun φ r => ∫ x in openSquare z l,
        (⟪flux ρ k p x, r x⟫ - c₃ * h x * φ x)) ≤ ENNReal.ofReal ν →
      ∀ x : Plane, openSquare x (κ * l) ⊆ openSquare z l → |f x - h x| ≤ C * ν

/-- **Proposition 6.9**, Harmonic approximation, §6.5. The excess and the residual are at most
`δ ≤ 1`, the bounds `A` of `‖f‖_{L²(3□)}` and `B` of `g` are separate, and the error is linear in
`δ A + B`. The function `h` (`f̄` in the paper) solves `-σ Δh = c₃ h` in the open square `2□`, in
the classical sense, and is smooth there; no bound of `h` near the boundary of `2□` is claimed, but
`f - h` is bounded up to the boundary, and `h` is in `H¹(2□)`. For `c₃ = 0` it is harmonic. -/
def TK.Harmonic.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (L σ δ : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane), 0 < L →
    0 ≤ δ → δ ≤ 1 → IsCoeff (openSquare z (3 * L)) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 →
    excess z (3 * L) ρ k σ ≤ ENNReal.ofReal δ →
    ENNReal.ofReal L * holderNorm (1 / 8) z (3 * L) e ≤ ENNReal.ofReal δ →
    ∀ c₁ c₂ c₃ : ℝ, |c₁| ≤ 10 → |c₂| ≤ 10 → c₃ ≤ 0 → |c₃| * L ^ 2 ≤ 10 →
    ∀ (g : Plane → Plane) (f : Plane → ℝ) (p : Plane → Plane) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      IsH1Loc (openSquare z (3 * L)) f p →
      IsPerturbedSol (openSquare z (3 * L)) ρ k e c₁ c₂ c₃ g f p →
      avgNorm 2 z (3 * L) f ≤ ENNReal.ofReal A →
      ENNReal.ofReal L * posNorm (1 / 10) z (3 * L) g ≤ ENNReal.ofReal B →
      ∃ h : Plane → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) h (openSquare z (2 * L)) ∧
        (∀ x ∈ openSquare z (2 * L), -(σ * Δ h x) = c₃ * h x) ∧
        IsH1 (openSquare z (2 * L)) h (∇ h) ∧
        avgNorm ∞ z (2 * L) (fun x => f x - h x) +
            funNorm (1 / 10) z (2 * L) (fun x => f x - h x) (fun x => p x - ∇ h x) +
            ENNReal.ofReal L * negNorm (1 / 10) z (2 * L) (fun x => flux ρ k p x - σ • ∇ h x) ≤
          ENNReal.ofReal (C * (δ * A + B))

end PlanarDrift
