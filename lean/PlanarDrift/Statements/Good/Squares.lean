module

public import PlanarDrift.Defs.Gauged
public import PlanarDrift.Defs.Induction

/-! Section 8, Subsection "Good squares" (§8.1): good squares and their subsquares as gauged
squares, the terms with the residual in dual norms, the density in a good square, and the
probability of good squares. All norms are on squares (`docs/differences.md`, V5, V6). -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- (8.1), (8.2), `x.s8.unit`, §8.1: a `δ`-good square is a gauged square
with `Cδ` in place of `δ`. Proof: the squares `□'` of Definition 3.5 cover `□` up to a null set
and have the side `r ≤ S`, so Lemma 6.2 (iii) gives (8.1); `(1 + r²/S²) ≤ 2` gives
(8.2); `Excess.LocalGauge`. -/
def Good.OfGood.Stmt : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (η σ r δ : ℝ) (b : Drift) (x : Plane) (S : ℝ), IsGoodSquare η σ r δ b x S →
    IsGaugedSquare η b (density η b r) (stream η b r) (residual η b r) σ r (C * δ) x S

/-- Lemma 8.1, §8.1: a square of side `tl` in a gauged square of side `l` is a gauged
square with `δ/t` in place of `δ`. Units do not change here; in units of the sides `ω` becomes
`t⁻²ω`. Proof: `(1 + (r/tl)²) t ≤ t⁻¹ (1 + (r/l)²)` and `t^{-1/96} ≤ t⁻¹`. -/
def Good.Smaller.Stmt : Prop :=
  ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ) (z z' : Plane)
    (l t : ℝ), IsGaugedSquare η b ρ k e σ r δ z l → t ∈ Ioc (0 : ℝ) 1 →
    openSquare z' (t * l) ⊆ openSquare z l →
    IsGaugedSquare η b ρ k e σ r (δ / t) z' (t * l)

/-- (8.3), §8.1, in a square: `‖∇·(f𝐞)‖_{H^{-9/10}} ≤ C (l M) ‖f‖_{H^{1/10}}` and
`‖𝐞·F‖_{H^{-9/10}} ≤ C (l M) ‖F‖_{H^{-1/10}}`, in units of the side `l`, for every field with
`‖𝐞‖_{C^{1/8}(□)} ≤ M`. In these units `𝐞` is `l𝐞` and a gradient `F` is `lF`. In a gauged square
one has `l M = δ/(1 + ω)`, `ω = (r/l)²`, which is the paper's bound; in a small subsquare the factor
`l M` is better than what `Good.Smaller` gives, and the proof of Proposition 4.6 needs this. No
gauge
occurs.

Inputs: `TK.Product` with `1/8 > 1/10`, `TK.SourceBounds`. -/
def Good.ResidualNorms.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : Plane → Plane) (z : Plane) (l M : ℝ), 0 < l → 0 ≤ M →
    holderNorm (1 / 8) z l e ≤ ENNReal.ofReal M →
    (∀ f : Plane → ℝ, MemLp f 2 (volume.restrict (openSquare z l)) →
      divNorm (1 / 10) z l (fun x => f x • e x) ≤
        ENNReal.ofReal (C * (l * M)) * posNorm (1 / 10) z l f) ∧
    ∀ F : Plane → Plane, MemLp F 2 (volume.restrict (openSquare z l)) →
      sourceNorm (1 / 10) z l (source z l 0 fun x => ⟪e x, F x⟫) ≤
        ENNReal.ofReal (C * (l * M) * l) * negNorm (1 / 10) z l F

/-- Lemma 8.2, §8.1, in a square: `‖(ρ-1)f‖_{H^{-9/10}(□)} ≤ Cδ‖f‖_{H^{9/10}(□)}`, "however
large or small the values of the density are". A right side `q` is `l²q` in units of the side `l`.
Proof: `∫ (ρ-1)fφ = -r² ∫ 𝐞·(f∇φ + φ∇f)` for `φ ∈ H¹₀(□)`, from (3.3) by approximation, and
`Good.ResidualNorms`. -/
def Good.DensityNorm.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane)
    (σ r δ : ℝ) (z : Plane) (l : ℝ), IsGaugedSquare η b ρ k e σ r δ z l →
    ∀ (f : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z l) f p →
      sourceNorm (1 / 10) z l (source z l 0 fun x => (ρ x - 1) * f x) ≤
        ENNReal.ofReal (C * δ * l ^ 2) * funNorm (1 / 10) z l f p

/-- Lemma 8.3, §8.1, proof §8.1: assume `𝒮(R)`, let `1 ≤ r ≤ R` and `S ≥ r`,
and let `δ = C C_* (S/r)^{9/8} (P g_r)^{1/2} log g_r⁻¹ ≤ 1`. Then a square of side `S` is `δ`-good
at the length `r` with probability at least `1 - C (S/r)² g_r^P`. Definition 3.5 asks for `ā_r ∈
[1/2, 2]`; this is a consequence of Proposition 4.3 and part of the conclusion. `C` is universal; `P₀`
depends on the law and `η₀` on the law, `P` and `C_*` (§4.1, `docs/constants.md`).
 The statement bounds the outer measure of the drifts for which the square is not good, so nothing
has to be measurable (rule M), and a union of finitely many squares is allowed.

Proof: `Good.ProbabilityTail.Stmt` and `Flow.Running.Stmt`; assembly in
`Proofs/Good/AssemblyProbability.lean`. -/
def Good.Probability.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R →
        ∀ (r S δ : ℝ) (x : Plane), r ∈ Icc 1 R → r ≤ S →
          δ = C * Cst * (S / r) ^ (9 / 8 : ℝ) * √(P * coupling η Q r) *
            Real.log (coupling η Q r)⁻¹ → δ ≤ 1 →
          μ {b | ¬IsGoodSquare η (runningDiffusivity μ η r) r δ b x S} ≤
            ENNReal.ofReal (C * (S / r) ^ 2 * coupling η Q r ^ P)

/-- The part of Lemma 8.3 which does not use Proposition 4.3, §8.1: the two bounds of
Definition 3.5, `IsGoodAt`, for every measure with `𝒮(R)`. It does not say that `ā_r ∈ [1/2, 2]`.

The hypothesis `g_r ≤ e⁻¹` stands for "`η` is small": with it `q = P log g_r⁻¹` is allowed in clause
(R) and `(log g_r⁻¹)^{1/2} ≤ log g_r⁻¹`, which the paper uses without a word.

Proof: §8.1, with the squares of side `r` and centres in `x + (r/2)ℤ²` which meet `□`. -/
def Good.ProbabilityTail.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q η Cst P R : ℝ), 0 < Q → 0 < η →
    1 ≤ Cst → 1 ≤ P → Induction μ Q η Cst P R →
    ∀ (r S δ : ℝ) (x : Plane), r ∈ Icc 1 R → r ≤ S → coupling η Q r ≤ Real.exp (-1) →
      δ = C * Cst * (S / r) ^ (9 / 8 : ℝ) * √(P * coupling η Q r) * Real.log (coupling η Q r)⁻¹ →
      δ ≤ 1 →
      μ {b | ¬IsGoodAt μ η r δ x S b} ≤ ENNReal.ofReal (C * (S / r) ^ 2 * coupling η Q r ^ P)

end PlanarDrift
