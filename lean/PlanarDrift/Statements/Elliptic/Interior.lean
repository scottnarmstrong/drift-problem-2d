module

public import PlanarDrift.Defs.Coarse

/-! Proposition 6.7, the interior estimate, with its steps: §6.4.

**Units.** The statement of the paper is for a square `□` with side one. Here the side is `L > 0`,
the square has any centre `z`, and all norms are in units of the squares. So no change of units is
needed when the proposition is applied: in the equation (6.5) at the length `L`,
`-∇·(𝐚∇f) = c₁ ∇·(f 𝐞) + c₂ 𝐞·∇f + c₃ f + ∇·g`, the numbers `L 𝐞`, `L² c₃` and `L g` are those of
the paper, and `f` and `(ρ, k)` have no dimension. `3□`, `2□` are `openSquare z (3 * L)`,
`openSquare z (2 * L)`. For `L = 1` this is the statement of the paper.

`f ∈ H¹` of the squares inside `3□` (`IsH1Loc`) suffices, and `‖f‖_{L²(3□)}` is finite by
hypothesis. The bounds for `ρ`, `ρ⁻¹`, `k` enter no constant. All statements hold for `𝐚ᵗ`, the pair
`(ρ, -k)`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- `u.TK.absorbed`, Step 1, (6.23) and (6.24), §6.4: the function, its flux
and the right side of its equation are bounded by the energy, in one square `W` of side `l`. In the
paper `W` has a side between `2` and `3`, with `|c₃| ≤ 10`. The number `C` depends on `K` only.

Proof: `TK.SourceBounds` and `TK.Product` bound `divNorm` by the norm of order `8/9` of `f` and `M`;
then `TK.Dual`, `TK.NormsGradient` and `TK.Interpolation`, where the norm of order `9/10` is
absorbed; it is finite because `f ∈ H¹(W)` (`Norms.funNorm_ne_top`). -/
def TK.Absorbed.Stmt : Prop :=
  ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane), 0 < l →
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → excess z l ρ k σ ≤ ENNReal.ofReal K →
    ENNReal.ofReal l * holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K →
    ∀ c₁ c₂ c₃ : ℝ, |c₁| ≤ 10 → |c₂| ≤ 10 → |c₃| * l ^ 2 ≤ 90 →
    ∀ (g : Plane → Plane) (f : Plane → ℝ) (p : Plane → Plane) (M : ℝ), 0 ≤ M →
      IsH1 (openSquare z l) f p → IsPerturbedSol (openSquare z l) ρ k e c₁ c₂ c₃ g f p →
      avgNorm 2 z l f + ENNReal.ofReal l * posNorm (1 / 10) z l g ≤ ENNReal.ofReal M →
      funNorm (1 / 10) z l f p + ENNReal.ofReal l * negNorm (1 / 10) z l (flux ρ k p) ≤
          ENNReal.ofReal (C * (energyNorm (openSquare z l) ρ p + M)) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          divNorm (1 / 10) z l (flux ρ k p) + posNorm (1 / 10) z l f ≤
            ENNReal.ofReal (ε * energyNorm (openSquare z l) ρ p + C * ε ^ (-C) * M)

/-- `u.TK.caccioppoli`, the inequality of Step 2, §6.4: the energies in two concentric squares
of sides `s L < t L` between `2L` and `3L`. The iteration `Bg.Iteration` then bounds the energy.

Proof: test the equation with `ζ² f`, where `ζ` is the cutoff function of `Bg.Cutoff`; the products
with `ζ²` and `∇(ζ²)` are bounded by `TK.Product`, and `TK.Absorbed` holds in the larger square,
with `TK.GridChange` and `TK.SquaresCover` for the restriction of the norms to it. The function
`ζ² f` is in `H¹₀` by `Bg.H1Cutoff`. -/
def TK.CaccioppoliStep.Stmt : Prop :=
  ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (L σ : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane), 0 < L →
    IsCoeff (openSquare z (3 * L)) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 →
    excess z (3 * L) ρ k σ ≤ ENNReal.ofReal K →
    ENNReal.ofReal L * holderNorm (1 / 8) z (3 * L) e ≤ ENNReal.ofReal K →
    ∀ c₁ c₂ c₃ : ℝ, |c₁| ≤ 10 → |c₂| ≤ 10 → |c₃| * L ^ 2 ≤ 10 →
    ∀ (g : Plane → Plane) (f : Plane → ℝ) (p : Plane → Plane) (M : ℝ), 0 ≤ M →
      IsH1Loc (openSquare z (3 * L)) f p →
      IsPerturbedSol (openSquare z (3 * L)) ρ k e c₁ c₂ c₃ g f p →
      avgNorm 2 z (3 * L) f + ENNReal.ofReal L * posNorm (1 / 10) z (3 * L) g ≤ ENNReal.ofReal M →
      ∀ s t : ℝ, 2 ≤ s → s < t → t < 3 →
        energyNorm (openSquare z (s * L)) ρ p ^ 2 ≤
          1 / 2 * energyNorm (openSquare z (t * L)) ρ p ^ 2 + C * (t - s) ^ (-C) * M ^ 2

/-- `u.TK.caccioppoli`, (6.25), §6.4: all bounds in the square `(7/3)□`, except that
for the supremum. The second one is linear in the excess. From `TK.CaccioppoliStep`, `Bg.Iteration`,
`TK.Absorbed` and `TK.Dual`. -/
def TK.InteriorEnergy.Stmt : Prop :=
  ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (L σ E : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane), 0 < L →
    IsCoeff (openSquare z (3 * L)) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E → E ≤ K →
    excess z (3 * L) ρ k σ ≤ ENNReal.ofReal E →
    ENNReal.ofReal L * holderNorm (1 / 8) z (3 * L) e ≤ ENNReal.ofReal K →
    ∀ c₁ c₂ c₃ : ℝ, |c₁| ≤ 10 → |c₂| ≤ 10 → |c₃| * L ^ 2 ≤ 10 →
    ∀ (g : Plane → Plane) (f : Plane → ℝ) (p : Plane → Plane) (M : ℝ), 0 ≤ M →
      IsH1Loc (openSquare z (3 * L)) f p →
      IsPerturbedSol (openSquare z (3 * L)) ρ k e c₁ c₂ c₃ g f p →
      avgNorm 2 z (3 * L) f + ENNReal.ofReal L * posNorm (1 / 10) z (3 * L) g ≤ ENNReal.ofReal M →
      funNorm (1 / 10) z (7 / 3 * L) f p + divNorm (1 / 10) z (7 / 3 * L) (flux ρ k p) +
          ENNReal.ofReal (energyNorm (openSquare z (7 / 3 * L)) ρ p) ≤ ENNReal.ofReal (C * M) ∧
        ENNReal.ofReal L * negNorm (1 / 10) z (7 / 3 * L) (fun x => flux ρ k p x - σ • p x) ≤
          ENNReal.ofReal (C * E * M)

/-- Lemma 6.6, Concentric squares, §6.4, proof §6.4, for a square `V₀` with
centre `x` and any side `l₀` (the paper has `1/6`). For every `V ⊆ V₀` with centre `x` and side `ℓ`
the solution `v_V` of the equation of `f` with the boundary values of `h` is given by the three
hypotheses on `(v, q)`; it exists by `Bg.Dirichlet` and is unique, so "every solution" is "the
solution". The equation of `f` occurs only through the functional `φ ↦ ∫ 𝐚∇f · ∇φ`, so nothing else
is assumed about it: `v_V - f` solves the homogeneous equation. `f` is continuous, as in the paper,
where this follows from the form of the right side (`TK.ContinuousVersion`).

Proof: `TK.LineSquare` with `κ = 1/3`, `κ' = 2/3`; the solutions `v_j` are continuous inside their
squares because `v_j - f` is (`Bg.InteriorHolder` with `g = 0`, `q = 0`); `Bg.BoundaryMaximum` for
`v_j - v_{j+1}` and for `f - v_j`. -/
def TK.Telescope.Stmt : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ C : ℝ, 0 < C ∧ ∀ (x : Plane) (l₀ ν : ℝ) (ρ k : Plane → ℝ), 0 < l₀ → 0 ≤ ν →
    IsCoeff (openSquare x l₀) ρ k → ∀ (f h : Plane → ℝ) (p ph : Plane → Plane),
    IsH1 (openSquare x l₀) f p → IsH1 (openSquare x l₀) h ph →
    ContinuousOn f (openSquare x l₀) → ContinuousOn h (openSquare x l₀) →
    funNorm (1 / 10) x l₀ (fun y => f y - h y) (fun y => p y - ph y) ≤ ENNReal.ofReal ν →
    (∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ (v : Plane → ℝ) (q : Plane → Plane), IsH1 (openSquare x l) v q →
      IsH10 (openSquare x l) (fun y => v y - h y) (fun y => q y - ph y) →
      (∀ φ, IsTest (openSquare x l) φ → ∫ y in openSquare x l, ⟪flux ρ k q y, ∇ φ y⟫ =
        ∫ y in openSquare x l, ⟪flux ρ k p y, ∇ φ y⟫) →
      funNorm (1 / 10) x l (fun y => v y - h y) (fun y => q y - ph y) ≤
        ENNReal.ofReal (ν * (l / l₀) ^ γ)) →
    |f x - h x| ≤ C * ν

/-- Step 3 of Proposition 6.7, §6.4: the bound at the points whose concentric square of side
`κ l` is contained in the square of side `l`. In the paper the large square is `(7/3)□`, and
`κ l = 1/6`.

Proof: `TK.Telescope` with `h = 0`; `TK.NormsSource` for the right side, `TK.Scaling`,
`TK.SquaresCover` for one square, and `TK.DualZero` in `V`. The exponent is `1/10 - 2/96 > 0`. -/
def TK.SupBound.Stmt : Prop :=
  ∀ K κ : ℝ, 0 < κ → ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ M : ℝ) (ρ k : Plane → ℝ), 0 < l →
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → excess z l ρ k σ ≤ ENNReal.ofReal K →
    0 ≤ M → ∀ (f : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z l) f p →
    ContinuousOn f (openSquare z l) → funNorm (1 / 10) z l f p ≤ ENNReal.ofReal M →
    divNorm (1 / 10) z l (flux ρ k p) ≤ ENNReal.ofReal M →
    ∀ x : Plane, openSquare x (κ * l) ⊆ openSquare z l → |f x| ≤ C * M

/-- §6.4, "the functions are continuous in the interior of their squares by Theorem 8.24": a
solution of (6.5) in a square, with `𝐞` Hölder continuous and `g` of order `1/10`, has a
continuous version. From `Bg.InteriorHolder`, `Bg.FracLp` (`g ∈ L^P` for some `P > 2`) and
`Bg.H1Lp`. -/
def TK.ContinuousVersion.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane) (c₁ c₂ c₃ : ℝ) (g : Plane → Plane)
    (f : Plane → ℝ) (p : Plane → Plane), 0 < l → IsCoeff (openSquare z l) ρ k →
    holderNorm (1 / 8) z l e ≠ ∞ → posNorm (1 / 10) z l g ≠ ∞ → IsH1Loc (openSquare z l) f p →
    IsPerturbedSol (openSquare z l) ρ k e c₁ c₂ c₃ g f p →
    ∃ f' : Plane → ℝ, ContinuousOn f' (openSquare z l) ∧ f' =ᵐ[volume.restrict (openSquare z l)] f

/-- **Proposition 6.7**, Interior estimate, §6.4. `E` is a bound of the excess and `K` a bound
of `E` and of the residual; `C` depends on `K` only. The supremum is the essential one; for a
continuous `f` it is the supremum (`Norms.abs_le_of_avgNorm_top`). The first inequality contains the
bound of `∇f` in `H^{-1/10}`, which is a part of `funNorm`; that of the flux follows from the second
one. -/
def TK.Interior.Stmt : Prop :=
  ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (L σ E : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane), 0 < L →
    IsCoeff (openSquare z (3 * L)) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E → E ≤ K →
    excess z (3 * L) ρ k σ ≤ ENNReal.ofReal E →
    ENNReal.ofReal L * holderNorm (1 / 8) z (3 * L) e ≤ ENNReal.ofReal K →
    ∀ c₁ c₂ c₃ : ℝ, |c₁| ≤ 10 → |c₂| ≤ 10 → |c₃| * L ^ 2 ≤ 10 →
    ∀ (g : Plane → Plane) (f : Plane → ℝ) (p : Plane → Plane) (M : ℝ), 0 ≤ M →
      IsH1Loc (openSquare z (3 * L)) f p →
      IsPerturbedSol (openSquare z (3 * L)) ρ k e c₁ c₂ c₃ g f p →
      avgNorm 2 z (3 * L) f + ENNReal.ofReal L * posNorm (1 / 10) z (3 * L) g ≤ ENNReal.ofReal M →
      avgNorm ∞ z (2 * L) f + funNorm (1 / 10) z (2 * L) f p +
          ENNReal.ofReal (energyNorm (openSquare z (2 * L)) ρ p) ≤ ENNReal.ofReal (C * M) ∧
        ENNReal.ofReal L * negNorm (1 / 10) z (2 * L) (fun x => flux ρ k p x - σ • p x) ≤
          ENNReal.ofReal (C * E * M)

end PlanarDrift
