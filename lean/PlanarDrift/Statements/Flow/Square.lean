module

public import PlanarDrift.Defs.Flow
public import PlanarDrift.Defs.Gauged

/-! Subsection 7.1, the resolvent in a square of good cells (`x.s7.cells`, `u.s7.drifttested`,
Lemma 7.1, Lemma 7.2, first part of `u.s7.exit`; §7.1).

All statements are for one field `b`, `|b| ≤ 1`, in units of `s` (`Defs/Flow.lean`). The strength
`a ≥ 0` is arbitrary and no constant depends on it: the drift is used through its gauge at the
length one only, `ρ = density a b 1`, `𝐞 = residual a b 1`, `k = stream a b 1`. The qualitative
bounds of `ρ`, `1/ρ` and `k`, which `IsCoeff` needs, are `Gauge.Density.Stmt` and
`Gauge.Residual.Stmt`; the identities (7.1) are `Good.GaugePrimal.Stmt`.

For `f ∈ H¹(U)` the functions `𝖯^U f` and `𝖧^U f` are `killedMean U a b 1 f` and
`killedMean U 0 b (√σ) f`; by `Killed.Solves.Stmt` they are the solutions in `H¹₀(U)`. The norm of
`H^{9/10}` is `funNorm (1/10)`, in units of the side; the powers of `ℓ` absorb the difference. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- `x.s7.cells`, §7.1: in a square of `δ`-good cells the excess of every square with side at
least one is at most `C δ`, and the norm of `𝐞` in `C^{1/8}`, normalized to the side, is at most
`C ℓ δ`. Proof: `TK.SquaresCover.Stmt` with the cells which meet the smaller square. For `𝐞`: it is
continuous, and a segment between two points passes through at most `2 + 2 |x-y|` cells. -/
def Flow.CellSquare.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a σ δ : ℝ) (b : Plane → Plane) (z : Plane) (ℓ : ℕ), 0 ≤ a → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ δ → 1 ≤ ℓ → IsGoodCells a b σ δ z ℓ →
    (∀ (y : Plane) (h : ℝ), 1 ≤ h → openSquare y h ⊆ openSquare z ℓ →
      excess y h (density a b 1) (stream a b 1) σ ≤ ENNReal.ofReal (C * δ)) ∧
    holderNorm (1 / 8) z ℓ (residual a b 1) ≤ ENNReal.ofReal (C * ℓ * δ)

/-- `u.s7.drifttested`, (7.2), §7.1: for a field `e` with norm at most `δ` in
`C^{1/8}`, `|∫_U e·∇(vφ)| + |∫_U φ e·∇v| ≤ C l δ ‖v‖ ‖φ‖`. The integrands are integrable, since `e`
is bounded. Proof: the pairing of `negNorm` and `posNorm`, `TK.Product.Stmt` with `1/8 > 1/10`, and
`TK.FunToPos.Stmt` for the norm of `H^{1/10}` of `φ`. -/
def Flow.DriftTested.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l δ : ℝ) (e : Plane → Plane) (v φ : Plane → ℝ)
    (p q : Plane → Plane), 0 < l → 0 ≤ δ → holderNorm (1 / 8) z l e ≤ ENNReal.ofReal δ →
    IsH1 (openSquare z l) v p → IsH1 (openSquare z l) φ q →
    |∫ x in openSquare z l, ⟪e x, φ x • p x + v x • q x⟫| +
        |∫ x in openSquare z l, φ x * ⟪e x, p x⟫| ≤
      C * l * δ * (funNorm (1 / 10) z l v p).toReal * (funNorm (1 / 10) z l φ q).toReal

/-- Lemma 7.1, Lemma "The resolvent in a square", §7.1: in a square of `δ`-good cells with
side `ℓ ≥ 3` and `ℓ^C δ ≤ 1`, the operator `𝖯^U - 𝖧^U` has norm at most `ℓ^C δ` on `H^{9/10}(U)`.
It is stated for `f ∈ H¹(U)`, which is dense (`Flow.SpaceBasic.Stmt`); the difference is in
`H¹₀(U)`.

Proof, §7.1: `Flow.CellSquare.Stmt`, `Flow.DriftTested.Stmt`, `TK.DualZero.Stmt` and
`TK.Dual.Stmt` for `u = 𝖯^U f`, with the right side bounded by `TK.SourceBounds.Stmt`; the energy
bound comes from the test with `u` itself (`Bg.WeakSolH10.Stmt`). Then the duality of `H^{9/10}` and
`(1-σΔ)⁻¹`, which is `TK.NormsDual.Stmt`, in place of the Fourier series of §7.1. -/
def Flow.Patch.Stmt : Prop :=
  ∃ C : ℕ, ∀ (a σ δ : ℝ) (b : Plane → Plane) (z : Plane) (ℓ : ℕ), 0 ≤ a → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ δ → Odd ℓ → 3 ≤ ℓ → (ℓ : ℝ) ^ C * δ ≤ 1 →
    IsGoodCells a b σ δ z ℓ → ∀ (f : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z ℓ) f p →
    ∃ q : Plane → Plane,
      IsH10 (openSquare z ℓ) (fun x => killedMean (openSquare z ℓ) a b 1 f x -
        killedMean (openSquare z ℓ) 0 b (√σ) f x) q ∧
      funNorm (1 / 10) z ℓ (fun x => killedMean (openSquare z ℓ) a b 1 f x -
          killedMean (openSquare z ℓ) 0 b (√σ) f x) q ≤
        ENNReal.ofReal ((ℓ : ℝ) ^ C * δ) * funNorm (1 / 10) z ℓ f p

/-- Lemma 7.2, Lemma "Decay", §7.1: a solution of `(1+𝓛)w = 0` in a square of `δ₀`-good
cells is exponentially small near the centre, in the supremum over `2□` and in the norm of
`H^{9/10}(2□)`. The second clause is the same for `(1-σΔ)w = 0`, written as `(σ⁻¹-Δ)w = 0`; there
is no condition on the cells.

Proof, §7.1: the test function `φ²w` in the frame between `(t-2)□` and `t□`, for odd `t`, with
`TK.Interior.Stmt` in `3V` for the cells `V` of the frame (`K = 1` there; the equation is
(6.5) with `𝐠 = 0`, by `Good.GaugePrimal.Stmt` and `ρw = w + ∇·(w𝐞) - 𝐞·∇w`). Then
`∫_{(t-4)□} w² ≤ q ∫_{(t+2)□} w²` with `q < 1`, and iteration. For the Laplacian take `ρ = σ`,
`k = 0`, `𝐞 = 0`. -/
def Flow.Decay.Stmt : Prop :=
  ∃ δ₀ C c : ℝ, 0 < δ₀ ∧ 0 < c ∧ ∀ (a σ : ℝ) (b : Plane → Plane) (z : Plane) (ℓ : ℕ), 0 ≤ a →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → σ ∈ Icc (1 / 2 : ℝ) 2 → Odd ℓ → 3 ≤ ℓ →
    ∀ (w : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z ℓ) w p →
      (IsGoodCells a b σ δ₀ z ℓ ∧ IsWeakDriftSol (openSquare z ℓ) a b 1 0 w p) ∨
        IsWeakDriftSol (openSquare z ℓ) 0 b σ⁻¹ 0 w p →
      avgNorm ∞ z 2 w + funNorm (1 / 10) z 2 w p ≤
        ENNReal.ofReal (C * Real.exp (-(c * ℓ))) * eLpNorm w 2 (volume.restrict (openSquare z ℓ))

/-- `u.s7.exit`, first part, §7.1: in a square of `δ₀`-good cells with side `ℓ` the
probability of leaving the square before an exponential time with mean one is at most `C e^{-cℓ}`,
for all starting points in `2□`, hence in the closed cell at the centre. Proof: `Flow.Decay.Stmt`
for `w = exitProb U a b 1 = 1 - 𝖯^U 1`, which is in `H¹(U)`, continuous and at most one
(`Killed.Solves.Stmt`, `Killed.Order.Stmt`), so its norm in `L²(U)` is at most `ℓ`. -/
def Flow.Exit.Stmt : Prop :=
  ∃ δ₀ C c : ℝ, 0 < δ₀ ∧ 0 < c ∧ ∀ (a σ : ℝ) (b : Plane → Plane) (z : Plane) (ℓ : ℕ), 0 ≤ a →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → σ ∈ Icc (1 / 2 : ℝ) 2 → Odd ℓ → 3 ≤ ℓ →
    IsGoodCells a b σ δ₀ z ℓ → ∀ y ∈ openSquare z 2,
      exitProb (openSquare z ℓ) a b 1 y ≤ C * Real.exp (-(c * ℓ))

end PlanarDrift
