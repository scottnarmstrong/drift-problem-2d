module

public import PlanarDrift.Defs.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Background, node `b.translation`: the translation lemma in the proof of Lemma 8.4,
§8.2, after Savaré. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- `b.translation`. Let `q` be the gradient of a solution, extended by zero or cut off, let `η` be
a cutoff function and let `B` stand for `(ψ(·-h) - ψ) ∇η`. If the direction `η (q(·-h) - q) + B` is
admissible, so that the equation bounds its pairing with `q` from below by `-t R`, then the
increment `η (q(·-h) - q)` is at most `C t^{1/2}` in `L²`. The statement does not mention an
equation, a domain or the function `ψ`, so that it serves near a Lipschitz boundary (one direction,
`Bg.LipLayer`) and in the interior (all directions, `Bg.InteriorHalf`). It has `|h|` as `t`, but
uses only the bound for `η`.

The proof is in `Proofs/Bg/Whitney/Translation.lean`. -/
def Bg.TranslationCore.Stmt : Prop :=
  ∀ (q B : Plane → Plane) (η : Plane → ℝ) (M t R : ℝ) (h : Plane),
    MemLp q 2 volume → MemLp B 2 volume → Continuous η → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
    0 ≤ M → 0 < t → t ≤ 1 → (∀ x, η (x + h) - η x ≤ M * t) →
    ∫ x, ‖B x‖ ^ 2 ≤ (M * t) ^ 2 * ∫ x, ‖q x‖ ^ 2 →
    -(t * R) ≤ ∫ x, ⟪q x, η x • (q (x - h) - q x) + B x⟫ →
    ∫ x, ‖η x • (q (x - h) - q x)‖ ^ 2 ≤
      t * ((2 + 4 * M + 6 * M ^ 2) * (∫ x, ‖q x‖ ^ 2) + 4 * R)

end PlanarDrift
