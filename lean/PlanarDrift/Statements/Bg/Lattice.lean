module

public import PlanarDrift.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Background for Section 7: sums over `ℤ²` with weights (`b.s7.latticesums`, §7.4, §7.5,
§7.6) and the abstract Neumann series (`b.s7.neumann`, §7.3, §7.4). -/

@[expose] public section

open scoped ENNReal

namespace PlanarDrift

/-- The weight `(1+|x|)^{-a} e^{-κ|x|/K}` on `ℤ²`. For `a = 1` it takes the place of `ϖ`, §7.5. -/
noncomputable def Bg.weight (a : ℕ) (κ K : ℝ) (x : Fin 2 → ℤ) : ℝ :=
  Real.exp (-(κ * ‖latticePoint x‖ / K)) / (1 + ‖latticePoint x‖) ^ a

/-- The order of the sum over `ℤ²` of the weight with the exponent `a`. -/
noncomputable def Bg.weightSum (K : ℝ) : ℕ → ℝ
  | 0 => K ^ 2
  | 1 => K
  | 2 => Real.log (2 * K)
  | _ + 3 => 1

/-- `b.s7.latticesums`: sums of one weight. With `ϖ = weight 1 κ K` they bound the sums of `ϖ`,
`(1+|x|)ϖ`, `ϖ²` and `(1+|x|)ϖ³` by `CK`, `CK²` and, for the last two, `C log(2K)`. -/
def Bg.LatticeSum.Stmt : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, ∀ (K : ℝ) (a : ℕ), 1 ≤ K → Summable (Bg.weight a κ K) ∧
    ∑' x, Bg.weight a κ K x ≤ C * Bg.weightSum K a

/-- `b.s7.latticesums`: convolutions. The first weight, that of the kernel, decays at least twice as
fast as the second. The convolution has the smaller of the two exponents, with a factor given by the
larger one. The second clause is the finer bound for `a = b = 1`. These are the sums in the table of
`docs/mean-resolvent.md`. -/
def Bg.LatticeConv.Stmt : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (K κ : ℝ) (x : Fin 2 → ℤ), 1 ≤ K → 0 ≤ κ → κ ≤ c / 2 →
    (∀ a b : ℕ, a ≤ 2 → b ≤ 2 →
      Summable (fun y => Bg.weight a c K (x - y) * Bg.weight b κ K y) ∧
      ∑' y, Bg.weight a c K (x - y) * Bg.weight b κ K y ≤
        C * Bg.weightSum K (max a b) * Bg.weight (min a b) κ K x) ∧
    ∑' y, Bg.weight 1 c K (x - y) * Bg.weight 1 κ K y ≤ C * Real.log (2 * K) * Bg.weight 0 κ K x

/-- `b.s7.neumann`, §7.3 and §7.4: the inverse of `T - D` from the inverse `R` of `T`,
by its series, and the difference of two such inverses. Only `‖D R‖ < 1` is used. The proof is
in `Proofs/Bg/Lattice/Neumann.lean`. -/
def Bg.Neumann.Stmt : Prop :=
  ∀ (A : Type) [NormedRing A] [CompleteSpace A] (T R : A), T * R = 1 → R * T = 1 →
    (∀ D : A, ‖D * R‖ < 1 → ∃ S, HasSum (fun n : ℕ => R * (D * R) ^ n) S ∧
      (T - D) * S = 1 ∧ S * (T - D) = 1 ∧ ‖S‖ ≤ ‖R‖ / (1 - ‖D * R‖)) ∧
    ∀ D D' S S' : A, (T - D) * S = 1 → S' * (T - D') = 1 →
      S * D - S' * D' = S' * (D - D') * (1 + S * D)

/-- `b.s7.neumann`: comparison. If `N ≤ A w + k N` with a positive kernel `k` which halves the
weight `w` and another weight `w₀`, and if `N ≤ M w₀` is known with some finite `M`, then `N ≤ 2 A
w`. It takes the place of the Fourier variables of §7.3. -/
def Bg.Comparison.Stmt : Prop :=
  ∀ (ι : Type) [Countable ι] (N w w₀ : ι → ℝ≥0∞) (k : ι → ι → ℝ≥0∞) (A M : ℝ≥0∞), M ≠ ∞ →
    (∀ x, w₀ x ≠ ∞) → (∀ x, N x ≤ A * w x + ∑' y, k x y * N y) → (∀ x, N x ≤ M * w₀ x) →
    (∀ x, ∑' y, k x y * w y ≤ 2⁻¹ * w x) → (∀ x, ∑' y, k x y * w₀ y ≤ 2⁻¹ * w₀ x) →
    ∀ x, N x ≤ 2 * A * w x

end PlanarDrift
