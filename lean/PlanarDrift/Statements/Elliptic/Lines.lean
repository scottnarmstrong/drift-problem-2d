module

public import PlanarDrift.Defs.Norms

/-! Lemma 6.5, restriction to lines, §6.4. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- Lemma 6.5 (i), §6.4, proof §6.4: for a continuous function `f` in a square, the
supremum of `|f|` on the lines parallel to an axis is square integrable, with the norm of `H^{1-s}`.
The paper has the exponent `3/4`, that is `s = 1/4`, and uses `9/10` too. The coordinate `i` is
constant on the lines: `i = 0` gives the vertical ones. The inner supremum is a lower semicontinuous
function of `t`.

Proof without Fourier series: on a line, the supremum of `|f_{i+1} - f_i|` has a norm in `L²(dt)` of
at most `3^{(i+1)/2} ‖f_{i+1} - f_i‖ ≤ C 3^{i/2-(1-s)i} N_s(∇f)` by `TK.NormsGradient`, summable for
`s < 1/2`; and `f_i → f` in the square, off the lines between the cells. -/
def TK.Lines.Stmt : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l →
    ∀ (f : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z l) f p →
    ContinuousOn f (openSquare z l) → ∀ i : Fin 2,
    ∫⁻ t in Ioo (z i - l / 2) (z i + l / 2), (⨆ x ∈ {x ∈ openSquare z l | x i = t}, ‖f x‖ₑ) ^ 2 ≤
      ENNReal.ofReal (C * l) * funNorm s z l f p ^ 2

/-- Lemma 6.5 (ii), (6.21), §6.4, proof §6.4: there is a concentric square on
whose boundary `|f|` is bounded by its norm. Its side is between any two given fractions of the side
`l`; in the paper `V'` has the side `κ l`, and `κ' = 1`. §6.4 uses `κ = 1/3`, `κ' = 2/3`. From
`TK.Lines`, by integration over the sides of the concentric squares. -/
def TK.LineSquare.Stmt : Prop :=
  ∀ s κ κ' : ℝ, 0 < s → s < 1 / 2 → 0 ≤ κ → κ < κ' → κ' ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (f : Plane → ℝ) (p : Plane → Plane),
    IsH1 (openSquare z l) f p → ContinuousOn f (openSquare z l) →
    ∃ m : ℝ, κ * l < m ∧ m < κ' * l ∧
      ∀ x ∈ frontier (openSquare z m), ‖f x‖ₑ ≤ ENNReal.ofReal C * funNorm s z l f p

end PlanarDrift
