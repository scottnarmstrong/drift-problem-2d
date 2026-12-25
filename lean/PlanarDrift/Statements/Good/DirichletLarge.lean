module

public import PlanarDrift.Statements.Good.Dirichlet

/-! Proposition 4.6 for squares of side `S ≥ r`, §4.3, proof §8.2, and what
Section 13 uses from its norm of `H^{3/4}(U)`, §13.3: a weighted bound at the
boundary and compactness in `L²(U)`. In Lipschitz domains the Lean has no fractional norms
(difference V5). -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- **Proposition 4.6**, §4.3, with the norm of `L²(U)`. `U` is a Lipschitz domain in the unit
square with centre `0`; `δ₀` and `C` depend on `U` only, and not on `S/r`. If `1 ≤ r ≤ S` and the
square with centre `0` and side `S` is `δ`-good at the length `r`, then the solutions of
`-Δu + ηS b(S·)·∇u = f` and `-ā_r Δū = f` with the boundary values `h` satisfy
`‖u - ū‖_{L²(U)} ≤ Cδ(‖f‖_{H¹(U)} + ‖h‖_{H²(U)})`.

Proof: `Good.DirichletGauged` with `z = 0`, `l = S`, and `Good.OfGood`. -/
def Good.DirichletLarge.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → U ⊆ openSquare 0 1 → ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
    ∀ (μ : Measure Drift) (η r S δ : ℝ) (b : Drift), 0 < η → 1 ≤ r → r ≤ S →
      runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2 → 0 < δ → δ ≤ δ₀ → IsGoodAt μ η r δ 0 S b →
    ∀ (f h u v : Plane → ℝ) (p ph : Plane → Plane) (H : Fin 2 → Plane → Plane),
      IsH1 U f p → IsH2 U h ph H →
      SolvesDirichlet U 1 (fun x => (η * S) • b (S • x)) f h u →
      SolvesDirichlet U (runningDiffusivity μ η r) 0 f h v →
      eLpNorm (fun x => u x - v x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (C * δ) * (h1Norm U f p + h2Norm U h ph H)

/-- The difference of the two solutions of Proposition 4.6 near `∂U`: it is bounded in `L²(U)` with
the
weight `dist(x, ∂U)^{-5/4}`. So its norm in the layer of width `t` is at most `C δ t^{5/8}`; any
power above `1/2` is enough for (13.9). In the paper this is contained in the bound in `H^{3/4}(U)`
and the extension by zero, §13.3.

Proof: that of `Good.DirichletGauged`, with the dual problem `-σΔψ = (u-ū) dist^{-5/4}`; the energy
of `ψ` in layers is `Bg.LipLayerStrong` for the exponent `5/4` (Hardy's inequality); `Bg.LipLayer` is
for exponents below `1` only. -/
def Good.DirichletWeighted.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → U ⊆ openSquare 0 1 → ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
    ∀ (μ : Measure Drift) (η r S δ : ℝ) (b : Drift), 0 < η → 1 ≤ r → r ≤ S →
      runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2 → 0 < δ → δ ≤ δ₀ → IsGoodAt μ η r δ 0 S b →
    ∀ (f h u v : Plane → ℝ) (p ph : Plane → Plane) (H : Fin 2 → Plane → Plane),
      IsH1 U f p → IsH2 U h ph H →
      SolvesDirichlet U 1 (fun x => (η * S) • b (S • x)) f h u →
      SolvesDirichlet U (runningDiffusivity μ η r) 0 f h v →
      (∫⁻ x in U, ‖u x - v x‖ₑ ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(5 / 4) : ℝ))) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * δ) * (h1Norm U f p + h2Norm U h ph H)

/-- The differences of the two solutions of Proposition 4.6, divided by `δ` and the norms of the
data,
are contained in a compact subset of `L²(U)`: for every `ε` they are approximated by their averages
over finitely many disjoint sets, which depend on `U` and `ε` only. In the paper this follows from
the bound in `H^{3/4}(U)`, §13.3.

Proof: near `∂U` `Good.DirichletWeighted`; the rest of `U` is covered by finitely many squares `W`
with `3W ⊆ U` (`Bg.CellCover`), in which `-σΔ(u - ū) = ∇·((a - σ)∇u) - e·∇u + (ρ - 1)f` gives the
oscillation of `u - ū` with the factor `δ` (`Good.InteriorUnit`; Proposition 6.7 alone does not).
The
sets are small cells of these squares. -/
def Good.DirichletCompact.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → U ⊆ openSquare 0 1 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (E : Fin m → Set Plane),
      (∀ j, MeasurableSet (E j) ∧ E j ⊆ U ∧ volume (E j) ≠ 0) ∧
      Pairwise (fun i j => Disjoint (E i) (E j)) ∧
    ∀ (μ : Measure Drift) (η r S δ : ℝ) (b : Drift), 0 < η → 1 ≤ r → r ≤ S →
      runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2 → 0 < δ → δ ≤ δ₀ → IsGoodAt μ η r δ 0 S b →
    ∀ (f h u v : Plane → ℝ) (p ph : Plane → Plane) (H : Fin 2 → Plane → Plane),
      IsH1 U f p → IsH2 U h ph H →
      SolvesDirichlet U 1 (fun x => (η * S) • b (S • x)) f h u →
      SolvesDirichlet U (runningDiffusivity μ η r) 0 f h v →
      eLpNorm (fun x => (u x - v x) -
          ∑ j, (E j).indicator (fun _ => ⨍ y in E j, (u y - v y)) x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (ε * δ) * (h1Norm U f p + h2Norm U h ph H)

end PlanarDrift
