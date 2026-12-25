module

public import PlanarDrift.Defs.Residual

/-! Section 11, Lemma 11.2, §11.1: the residual and the averages of `ρ_r - 1` from the
integrals of `𝐟_r` against smooth functions. All statements are deterministic; the constants are
universal.

**The seminorms** are the predicate `SeminormLE L t A` with the weight `e^{|x|/8}`, that is, `ι =
1/8` in (11.4). The paper asks that `ι` be smaller than the decay rate of the kernel of
`𝓑⁻¹`. This rate is at least `1/4` with the bounds of `Bg.HeatDeriv`, for `σ ≤ 2`. The sums over
dyadic `t` are sums over `j ∈ ℕ` with `t = 2^{-j}`; `A j` is any bound of `[𝐟]_t`.

**Growth** (§11.1, `u.CU.growth`,). `𝐟` is tested with kernels without
compact support, and `𝓑𝐮 = 𝐟` has only one solution of small growth. This needs that `ρ_r`, `k_r`,
`𝐞_r` are bounded on the plane for each drift, with a constant which depends on `r` and `η`: part
Model (§6.1). -/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace PlanarDrift

/-- `u.CU.slices`, first part, §11.1: the kernel of `𝓑⁻¹` is the sum over the dyadic `t =
2^{-j}` of smooth matrix kernels `G^{(t)}` with `|∇^i G^{(t)}(x)| ≤ C t^{-i} e^{-|x|/(4t)}` for `i ≤
11`; `G j l` is the row `l`. The equation `𝓑𝐮 = 𝐡` for the distribution `𝐡 = H - ∇q` and a bounded
field `𝐮` is tested with smooth fields.

Proof: `∫_{t²}^{4t²} e^{-λ} (e^{λΔ} + ∇∇· ∫_λ^{σλ} e^{λ'Δ} dλ') dλ`, for `t = 1` over `λ ≥ 1`.
The equation is tested with truncated kernels, and an approximate identity gives `𝐮`. -/
def Residual.Slices.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∃ G : ℕ → Fin 2 → Plane → Plane,
    (∀ j l, ContDiff ℝ (⊤ : ℕ∞) (G j l) ∧ ∀ i ≤ 11, ∀ x : Plane,
      ‖iteratedFDeriv ℝ i (G j l) x‖ ≤ C * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j * ‖x‖ / 4))) ∧
    ∀ (H u : Plane → Plane) (q : Plane → ℝ) (B : ℝ), Measurable H → Measurable q → Continuous u →
      (∀ x, ‖H x‖ ≤ B ∧ |q x| ≤ B ∧ ‖u x‖ ≤ B) →
      (∀ φ : Plane → Plane, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∫ y, ⟪u y, resolventOp σ φ y⟫ = pairing H q φ) →
      ∀ (x : Plane) (l : Fin 2), HasSum (fun j => pairing H q fun y => G j l (x - y)) (u x l)

/-- `u.CU.slices`, second part, (11.5), §11.1: a bound by the seminorm `[𝐡]_t` for a
kernel `K` which lives at the scale `t ≤ 1` near `x` and decays like `e^{-|y-x|/(4t)}`.

Proof: a partition of unity at the scale `t` (`Bg.LatticePartition`) writes `K` as a sum over `z ∈
ℤ²` of elements of `C e^{-|z|/8} 𝒯_t(x + tz/2)`, and `e^{|x+tz/2|/8} ≤ e^{|x|/8} e^{|z|/16}`. The
sum converges in `W^{1,1}`, and `H`, `q` are bounded. -/
def Residual.SliceBound.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (H : Plane → Plane) (q : Plane → ℝ) (B : ℝ), Measurable H → Measurable q →
    (∀ x, ‖H x‖ ≤ B ∧ |q x| ≤ B) → ∀ (t A : ℝ), 0 < t → t ≤ 1 → SeminormLE (pairing H q) t A →
    ∀ (x : Plane) (K : Plane → Plane), ContDiff ℝ (⊤ : ℕ∞) K →
      (∀ i ≤ 10, ∀ y, t ^ i * ‖iteratedFDeriv ℝ i K y‖ ≤ Real.exp (-(‖y - x‖ / (4 * t)))) →
      |pairing H q K| ≤ C * A * Real.exp (‖x‖ / 8)

/-- Lemma 11.2 (i), §11.1, proof §11.1. For `|x|, |y| ≤ 1`, in units of `r`, `|𝐞(x)| ≤ C
∑_t [𝐟]_t` and `|𝐞(x) - 𝐞(y)| ≤ C ∑_t min(1, |x-y|/t) [𝐟]_t`. The sums are finite by hypothesis; if
they are infinite, there is nothing to prove.

Inputs: `Residual.Flux`, `Residual.Slices`, `Residual.SliceBound` (for the increments with the
kernel `G^{(t)}(x-·) - G^{(t)}(y-·)`, which has the additional factor `|x-y|/t`), and the bounds of
the gauge. -/
def Residual.TestsField.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (η r σ : ℝ) (b : Drift) (A : ℕ → ℝ), 0 < η → 0 < r → σ ∈ Icc (1 / 2 : ℝ) 2 →
    (∀ j, SeminormLE (rhsPair η b r σ 0 r) ((1 / 2 : ℝ) ^ j) (A j)) → Summable A →
    ∀ x y : Plane, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖rescale 0 r (r • residual η b r) x‖ ≤ C * ∑' j, A j ∧
      ‖rescale 0 r (r • residual η b r) x - rescale 0 r (r • residual η b r) y‖ ≤
        C * ∑' j, min 1 (‖x - y‖ * 2 ^ j) * A j

/-- Lemma 11.2 (ii), §11.1, proof §11.1. For `0 < τ ≤ 1` and `φ ∈ 𝒯_τ(x)`, `|∫ (ρ-1) φ| ≤
C τ² e^{|x|/8} ∑_{τ ≤ t ≤ 1} t⁻¹ [𝐟]_t` in units of `r`. The sum is over `j ≤ m`, where `2^{-m}` is
the smallest dyadic number `≥ τ`, or any smaller one; the terms are nonnegative.

Proof as in the paper, or from the scalar equation `(1-σΔ)(ρ-1) = ∇·𝐟`, which is `Residual.Flux` for
`φ = ∇ψ`: then only the scalar heat kernel occurs. Inputs: `Residual.SliceBound`, `Bg.HeatDeriv`,
`Bg.ResolventUnique`, the bounds of the gauge. -/
def Residual.TestsDensity.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (η r σ : ℝ) (b : Drift) (A : ℕ → ℝ) (m : ℕ) (τ : ℝ), 0 < η → 0 < r →
    σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < τ → τ ≤ 1 → (1 / 2 : ℝ) ^ (m + 1) < τ →
    (∀ j ≤ m, SeminormLE (rhsPair η b r σ 0 r) ((1 / 2 : ℝ) ^ j) (A j)) →
    ∀ (x : Plane) (φ : Plane → ℝ), IsTestAt τ x φ →
      |∫ y, (rescale 0 r (density η b r) y - 1) * φ y| ≤
        C * τ ^ 2 * Real.exp (‖x‖ / 8) * ∑ j ∈ Finset.range (m + 1), 2 ^ j * A j

end PlanarDrift
