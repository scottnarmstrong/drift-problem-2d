module

public import PlanarDrift.Defs.Coarse
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Fractional norms on squares, second part: products (6.12), interpolation
(6.13) and Lemma 6.3 on gradients, the Laplacian and the divergence,
§§6.2–6.3.

For `f ∈ H¹(□)` with the gradient `p` the norm of `H^{1-s}(□)` is `funNorm s z l f p`, that is,
`‖f‖ + l N_s(∇f)`; the exponents `9/10`, `8/9`, `3/4` of the paper are `s = 1/10`, `1/9`, `1/4`. All
statements hold for squares of every side `l`, in units of `l`. Proofs by hand:
. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### Products and interpolation -/

/-- (6.12), §6.3: the multiplication by a Hölder continuous function with an exponent
`α > s` is bounded for `P_s`, and by duality for `N_s`. The paper has `α = 1/8`, and `s = 1/10`,
`1/9`. The function `A` has values in the linear maps from `E` to `F`, so that one statement covers
all products: `f 𝐞` with `A x t = t 𝐞(x)`, `𝐞 · G` with `A x = ⟨𝐞(x), ·⟩` (`innerSL`), the rotation
and the multiplication by a scalar function. In these cases the Hölder norm of `A` is that of `𝐞`.

Proof: on a cell of generation `i` the distance of `AΨ` from its average is at most
`2 sup|A| ‖Ψ - Ψ_i‖ + C 3^{-αi} [A] ‖Ψ‖`. The part for `N_s` uses the adjoint of `A x`; it needs no
hypothesis on `G`, because `⟨A G, Ψ⟩ = ⟨G, Aᵗ Ψ⟩` at each point. -/
def TK.Product.Stmt : Prop :=
  ∀ s α : ℝ, 0 < s → s < 1 / 2 → s < α → α ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
      (z : Plane) (l K : ℝ), 0 < l → ∀ A : Plane → E →L[ℝ] F,
      holderNorm α z l A ≤ ENNReal.ofReal K → ∀ Ψ : Plane → E,
      posNorm s z l (fun x => A x (Ψ x)) ≤ ENNReal.ofReal (C * K) * posNorm s z l Ψ ∧
      negNorm s z l (fun x => A x (Ψ x)) ≤ ENNReal.ofReal (C * K) * negNorm s z l Ψ

/-- (6.13), §6.3, for the exponents `s < s'` in place of `1/10 < 1/9`: the norm
of `H^{1-s'}` is of lower order than that of `H^{1-s}`. As both contain `‖f‖`, the inequality is
stated for the gradients.

Proof: for a field `Ψ` with `P_{s'}(Ψ) ≤ 1` one has `P_s(Ψ - Ψ_i) ≤ C 3^{-(s'-s)i}`. The field `Ψ_i`
is replaced by the test field `Φ` of `TK.StepCutoff`, with `P_s(Ψ_i - Φ) ≤ C_i t^{1/2-s}`, and
`⨍ ∇f · Φ = -⨍ f ∇·Φ`. Choose `i`, then `t`, as powers of `ε`. -/
def TK.Interpolation.Stmt : Prop :=
  ∀ s s' : ℝ, 0 < s → s < s' → s' < 1 / 2 → ∃ C : ℝ, 0 < C ∧
    ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (f : Plane → ℝ) (p : Plane → Plane),
      IsH1 (openSquare z l) f p → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ENNReal.ofReal l * negNorm s' z l p ≤
        ENNReal.ofReal ε * (ENNReal.ofReal l * negNorm s z l p) +
        ENNReal.ofReal (C * ε ^ (-C)) * avgNorm 2 z l f

/-! ### Gradients: Lemma 6.3 (i) -/

/-- Lemma 6.3 (i), §6.3, the first inequality of (6.14), with the rate of
approximation by the averages over cells. For `i = 0` the left side is `‖v - ⨍ v‖`; the second part
is this case. For `v ∈ H¹₀` the mean is not needed. The second inequality of (6.14)
is contained in the definition of `funNorm`.

Proof: `Bg.MultiscalePoincare`, with `‖p_j‖ ≤ C 3^{sj} N_s(p)` from `Bg.FracDuality`. -/
def TK.NormsGradient.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l →
    ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z l) v p →
    (∀ i : ℕ, avgNorm 2 z l (fun x => v x - cellMean z l i v x) ≤
      ENNReal.ofReal (C * l * 3 ^ (-((1 - s) * i))) * negNorm s z l p) ∧
    avgNorm 2 z l (fun x => v x - ⨍ y in openSquare z l, v y) ≤
      ENNReal.ofReal (C * l) * negNorm s z l p ∧
    (IsH10 (openSquare z l) v p → avgNorm 2 z l v ≤ ENNReal.ofReal (C * l) * negNorm s z l p)

/-- The norm of `H^{s'}`, `s' < 1 - s`, of a function in `H^{1-s}`, for example `H^{1/10}` and
`H^{1/9}` against `H^{9/10}`. The second part is the interpolation with `L²` in (6.24), §6.4.
The last part is the elementary bound of `P_s` for functions in `H¹`. Used without comment in
Section 6 (`x.HS.norms` defines the two kinds of norms separately).

Proof: `TK.NormsGradient` gives `‖v - v_i‖ ≤ C 3^{-(1-s)i}`; sum over `i`, for `i ≤ m` with
`‖v - v_i‖ ≤ ‖v‖`. The last part: Poincaré's inequality in the cells. -/
def TK.FunToPos.Stmt : Prop :=
  ∀ s s' : ℝ, 0 < s → s < 1 / 2 → 0 < s' → s' < 1 - s → ∃ C : ℝ, 0 < C ∧
    ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (v : Plane → ℝ) (p : Plane → Plane),
    IsH1 (openSquare z l) v p →
    posNorm s' z l v ≤ ENNReal.ofReal C * funNorm s z l v p ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → posNorm s' z l v ≤ ENNReal.ofReal ε * funNorm s z l v p +
      ENNReal.ofReal (C * ε ^ (-C)) * avgNorm 2 z l v) ∧
    posNorm s' z l v ≤ ENNReal.ofReal C * (avgNorm 2 z l v + ENNReal.ofReal l * avgNorm 2 z l p)

/-! ### The Dirichlet problem and the divergence: Lemma 6.3 (ii), (iii) -/

/-- Lemma 6.3 (ii), (6.15), §6.3: the Dirichlet problem for
`-σ Δy + α y = ∇·G + q` in dual norms, with a constant which does not depend on `α ≥ 0`. In units of
the side, `G` has the factor `l` and `q` the factor `l²`.

Proof: by duality it suffices that `Ψ ↦ ∇z`, where `-σ Δz + α z = -∇·Ψ` and `z ∈ H¹₀`, is bounded
for `P_s`. It is bounded in `L²`, and `‖∇²z‖ ≤ C ‖∇Ψ‖` for `Ψ ∈ H¹` by `Bg.SquareH2` (test the
equation with `-Δz`), both uniformly in `α`. For the steps `D_j` of `Ψ` use `TK.StepCutoff`, then
Schur's test. Inputs: `Bg.Dirichlet`, `Bg.CellMean`. -/
def TK.NormsDual.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ α : ℝ), 0 < l →
    σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ α → ∀ (G : Plane → Plane) (q y : Plane → ℝ) (p : Plane → Plane),
      MemLp G 2 (volume.restrict (openSquare z l)) → MemLp q 2 (volume.restrict (openSquare z l)) →
      IsH10 (openSquare z l) y p →
      IsWeakSol (openSquare z l) (fun _ => σ) 0 G (fun x => q x - α * y x) p →
      funNorm s z l y p ≤ ENNReal.ofReal (C * l) * negNorm s z l G +
        ENNReal.ofReal (C * l ^ 2) * negNorm s z l q

/-- Lemma 6.3 (iii), §6.3: every element of `H^{-(1-s)}(□)` is the divergence of a field in
`H^s(□)` with a comparable norm. The element is the functional `φ ↦ ∫ (F · ∇φ + h φ)` with `F`, `h`
in `L²(□)`, that is `-∇·F + h`; the paper needs no others (a source `𝐞 · ∇f` is a function `h`). For
`h = 0` the norm is `divNorm s z l F`. The sign is that of the pairing: `g` replaces `F`, for test
functions in `H¹₀(□)`.

Proof: `g = ∇y` with `y ∈ H¹₀`, `-Δy = -∇·F + h`. By `TK.NormsDual`, `⨍ g · Ψ ≤ C Y` for all
`Ψ ∈ L²` with `N_s(Ψ) ≤ 1`; take for `Ψ` a multiple of `A_m g`,
`A_m = 1 + ∑_{i ≤ m} 9^{is} (1 - Π_i)`, where `Π_i g` is `g_i`, and let `m → ∞`. -/
def TK.NormsSource.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l Y : ℝ), 0 < l → 0 ≤ Y →
    ∀ (F : Plane → Plane) (h : Plane → ℝ), MemLp F 2 (volume.restrict (openSquare z l)) →
      MemLp h 2 (volume.restrict (openSquare z l)) →
      sourceNorm s z l (fun φ r => ∫ x in openSquare z l, (⟪F x, r x⟫ + h x * φ x)) ≤
        ENNReal.ofReal Y →
      ∃ g : Plane → Plane, MemLp g 2 (volume.restrict (openSquare z l)) ∧
        ENNReal.ofReal l * posNorm s z l g ≤ ENNReal.ofReal (C * Y) ∧
        ∀ φ r, IsH10 (openSquare z l) φ r →
          ∫ x in openSquare z l, (⟪F x, r x⟫ + h x * φ x) = ∫ x in openSquare z l, ⟪g x, r x⟫

/-- The converse of `TK.NormsSource`, §6.3 ("the divergence is bounded from `H^{1/10}` to
`H^{-9/10}`"), and the bounds for sources which are functions, §6.2 and §6.4. (i) `∇·F` with
a field `F` of order `s`. (ii) A function `h` of order `-s'`, `s' < 1 - s`; with `s' = 1/9` this
bounds `𝐞 · ∇f` by the norm of `f` in `H^{8/9}`, and with `N_{s'}(h) ≤ ‖h‖` the term `c₃ f`.

Proof: `∫ = l² ⨍`; the pairing of `P` and `N`, and `TK.FunToPos` for `φ`. -/
def TK.SourceBounds.Stmt : Prop :=
  ∀ s s' : ℝ, 0 < s → s < 1 / 2 → 0 < s' → s' < 1 - s → ∃ C : ℝ, 0 < C ∧
    ∀ (z : Plane) (l : ℝ), 0 < l →
    (∀ F : Plane → Plane, MemLp F 2 (volume.restrict (openSquare z l)) →
      divNorm s z l F ≤ ENNReal.ofReal l * posNorm s z l F) ∧
    ∀ h : Plane → ℝ, MemLp h 2 (volume.restrict (openSquare z l)) →
      sourceNorm s z l (fun φ _ => ∫ x in openSquare z l, h x * φ x) ≤
        ENNReal.ofReal (C * l ^ 2) * negNorm s' z l h

end PlanarDrift
