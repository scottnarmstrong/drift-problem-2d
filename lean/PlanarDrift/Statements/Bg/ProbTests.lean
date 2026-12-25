module

public import PlanarDrift.Defs.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-! Background, node `b.testexpansion`, §11.4 (Step 2 of the proof of Lemma 11.9): a test
function of the class `𝒯_t(x)` of §11.1 is a series in countably many fixed functions, so that a
bound with large probability for each of these gives a bound for all test functions at once. -/

@[expose] public section

namespace PlanarDrift

/-- `b.testexpansion`. There are functions `e_m`, with support in the ball `B₂(0)` and derivatives
up to order four at most `C(1+|m|)⁴`, such that every `φ ∈ 𝒯_t(x)` is the sum of `c_m e_m((· -
x')/t)` with `|c_m| ≤ C(1+|m|)⁻¹⁰`, if `|x - x'| ≤ t/4`. This holds for a nearest point `x'` of
`(t/4)ℤ²`, whose distance is at most `√2 t/8`. The functions depend neither on `φ` nor on `x`,
`x'`, `t`. The index is `m ∈ ℤ²` and a bit, for the cosine and the sine. The series converges
absolutely and uniformly, since `∑ (1+|m|)⁻⁶ < ∞`; so it may be integrated term by term against a
locally integrable function. A test function with values in the plane is expanded in each
component.

Proof: Fourier series on the square with centre `x'` and side `4t`, with ten integrations by parts,
multiplied by a cutoff function which is one on `B_{5/4}(0)`. The constant is universal. -/
def Bg.TestExpansion.Stmt : Prop :=
  ∃ (C : ℝ) (e : (Fin 2 → ℤ) × Bool → Plane → ℝ),
    (∀ m, ContDiff ℝ (⊤ : ℕ∞) (e m) ∧ tsupport (e m) ⊆ Metric.ball 0 2 ∧
      ∀ j ≤ 4, ∀ y, ‖iteratedFDeriv ℝ j (e m) y‖ ≤ C * (1 + ‖latticePoint m.1‖) ^ 4) ∧
    ∀ (t : ℝ) (x x' : Plane) (φ : Plane → ℝ), 0 < t → ‖x - x'‖ ≤ t / 4 →
      ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Metric.ball x t →
      (∀ j ≤ 10, ∀ y, t ^ j * ‖iteratedFDeriv ℝ j φ y‖ ≤ 1) →
      ∃ c : (Fin 2 → ℤ) × Bool → ℝ, (∀ m, |c m| ≤ C / (1 + ‖latticePoint m.1‖) ^ 10) ∧
        ∀ y, HasSum (fun m => c m * e m (t⁻¹ • (y - x'))) (φ y)

end PlanarDrift
