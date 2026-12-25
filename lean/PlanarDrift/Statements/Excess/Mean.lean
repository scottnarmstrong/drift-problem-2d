module

public import PlanarDrift.Defs.ExcessMean
public import PlanarDrift.Defs.Induction

/-! Subsection 12.4: Lemma 12.4 with its steps (§12.4).

`ξ = meanShift η b r p`, `∇Φ = positionGrad η b r p`, `σ = ā_r`, `⟨·⟩ = stationaryMean μ`. Lengths
are kept (`Defs/ExcessMean.lean`): the paper's `ξ` is `ξ/r`.

**Order of the proof.** Step 1 has a part for each drift (`Excess.MeanShiftRegular`, `PhiEquation`,
`SecondMoment`) and a part in the mean (`MeanDual`, `MeanEnergy`, `MeanFlux`). Step 2 is
`FieldsIntegrable`, `Restrict`. Step 3 is `PhiLocal`, a deterministic statement in one square; the
pair `(u, w)` occurs only in its proof, so no measurability of the pair in the drift is needed. The
absorption of (12.28) is arithmetic with expectations and belongs to the assembly
`Excess.Mean.proof_of`.

**Constants** are universal: they depend neither on the law nor on `η`, `r`, `Q`. The bounds in
`MeanShiftRegular` and `FieldsIntegrable`, which depend on `η` and `r`, are qualitative. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### For each drift -/

/-- `x.s12.Phi`, §12.4: `ξ` is of class `C¹`, linear in `p`, jointly measurable, covariant
under translations, and bounded with its gradient by a constant of `η`, `r`. Proof:
`ξ = -r² (1+r²𝓛)⁻¹(η p·b)`, by the resolvent for functions of linear growth (part Model). -/
def Excess.MeanShiftRegular.Stmt : Prop :=
  ∀ η r : ℝ, 0 < η → 0 < r →
    (∃ K : ℝ, ∀ (b : Drift) (p : Plane), ContDiff ℝ 1 (meanShift η b r p) ∧
      ∀ x, |meanShift η b r p x| ≤ K * ‖p‖ ∧ ‖positionGrad η b r p x‖ ≤ K * ‖p‖) ∧
    (∀ (b : Drift) (p q x : Plane) (c : ℝ),
      meanShift η b r (c • p + q) x = c * meanShift η b r p x + meanShift η b r q x) ∧
    (∀ p, Measurable (fun a : Drift × Plane => meanShift η a.1 r p a.2) ∧
      Measurable (fun a : Drift × Plane => positionGrad η a.1 r p a.2)) ∧
    ∀ (b : Drift) (p z x : Plane),
      meanShift η (Drift.shift z b) r p x = meanShift η b r p (x + z)

/-- (12.23), §12.4, proof §12.4 (`u.s12.Phi`):
`∇·(𝐚∇Φ) = ξ/r² + 𝐞·p + ∇·(ξ𝐞)`, in every square.

Inputs: `𝓛Φ = -ξ/r²` weakly; (3.2) for weak solutions, `Good.GaugePrimal`; `ρ = 1 + r²∇·𝐞`. The
paper cites (3.2) for smooth functions; `Φ` is only in `H²_loc`. -/
def Excess.PhiEquation.Stmt : Prop :=
  ∀ (η r : ℝ) (b : Drift) (p : Plane), 0 < η → 0 < r → ∀ (z : Plane) (l : ℝ), 0 < l →
    IsWeakSol (openSquare z l) (density η b r) (stream η b r)
      (fun x => -(meanShift η b r p x • residual η b r x))
      (fun x => -(meanShift η b r p x / r ^ 2 + ⟪residual η b r x, p⟫)) (positionGrad η b r p)

/-- §12.4: `𝐄ˣ[(p·(X_{T_r}-x))²] = ξ(x)² + (1+r²𝓛)⁻¹(ξ² + 2r²|∇Φ|²)(x)` for each drift and each
point. Proof: the equation of `Φ_x²` with `Φ_x = Φ - p·x`, and the resolvent for functions of
quadratic growth (part Model). -/
def Excess.SecondMoment.Stmt : Prop :=
  ∀ (η r : ℝ) (b : Drift) (p : Plane), 0 < η → 0 < r → ∀ x : Plane,
    ∫ y, ⟪p, y - x⟫ ^ 2 ∂(resolventLaw η b r x) = meanShift η b r p x ^ 2 +
      ∫ y, (meanShift η b r p y ^ 2 + 2 * r ^ 2 * ‖positionGrad η b r p y‖ ^ 2)
        ∂(resolventLaw η b r x)

/-- Step 3 of the proof for one realization, §12.4 (`u.s12.D` and the geometric part of
`u.s12.Phiu`). In a square `I` of side `r` let `ξ` have the gradient `Dξ`, and let `Φ = p·x + ξ`,
with the gradient `p + Dξ`, satisfy (12.23), where the excess of `𝐚` and the norm of `r𝐞` in
`C^{9/10}` are at most `ε`. Let `a = ⨍(ξ/r)²`, `n = Z(Φ)²` and `S = n - p·⨍(𝐚+σ)∇Φ + σ`. Then

* `0 ≤ Z(Φ-u)² ≤ S + a/4 + C ε² (1 + n)`;
* `|⨍(𝐚-σ)∇Φ - 𝖥(I)p|² ≤ C ε² (S + C (a + ε² (1 + n)))`;
* `|⨍ξ𝐞| ≤ a/8 + 2ε²`, from `|r𝐞| ≤ ε`.

Proof: `(u, w)` is the pair of `I` and `p` (Lemma 6.1). (12.27) by Proposition 6.4 and (12.11):
`D ≤ C a^{1/2} + C ε (1 + n^{1/2})`; the term `∇·(ξ𝐞)` is tested as `-∫ξ𝐞·∇φ`, so only the product
of `𝐞 ∈ C^{9/10}` with `ξ` of order `9/10` is needed, and no negative norm of `∇·𝐞`. `‖φ‖ ≤ Cε` by
l.TK.norms. `Excess.PairEnergy` with `v = Φ`; `Excess.FluxDefectPair`; Proposition 6.4 for `Φ - u`.
-/
def Excess.PhiLocal.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ (z : Plane) (r σ ε : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane), 0 < r → σ ∈ Icc (1 / 2 : ℝ) 2 →
      ε ∈ Ioc 0 ε₀ → IsCoeff (openSquare z r) ρ k → excess z r ρ k σ ≤ ENNReal.ofReal ε →
      ContinuousOn e (openSquare z r) →
      holderNorm (9 / 10) z r (fun x => r • e x) ≤ ENNReal.ofReal ε →
      ∀ (p : Plane) (ξ : Plane → ℝ) (Dξ : Plane → Plane), ‖p‖ = 1 → IsH1 (openSquare z r) ξ Dξ →
      IsWeakSol (openSquare z r) ρ k (fun x => -(ξ x • e x)) (fun x => -(ξ x / r ^ 2 + ⟪e x, p⟫))
        (fun x => p + Dξ x) →
      let a := ⨍ x in openSquare z r, (ξ x / r) ^ 2
      let n := ⨍ x in openSquare z r, ρ x * ‖p + Dξ x‖ ^ 2
      let A := ⨍ x in openSquare z r, flux ρ k (fun y => p + Dξ y) x
      let B := ⨍ x in openSquare z r, (p + Dξ x)
      let S := n - ⟪p, A + σ • B⟫ + σ
      0 ≤ S + a / 4 + C * ε ^ 2 * (1 + n) ∧
        ‖A - σ • B - matVec (fluxDefect (openSquare z r) ρ k σ) p‖ ^ 2 ≤
          C * ε ^ 2 * (S + C * (a + ε ^ 2 * (1 + n))) ∧
        ‖⨍ x in openSquare z r, ξ x • e x‖ ≤ a / 8 + 2 * ε ^ 2

/-! ### Stationary means -/

/-- `⟨(1+r²𝓛)⁻¹f⟩ = ⟨ρf⟩` for stationary `f ≥ 0`, §12.4 (`u.s12.meandual`), in `[0,∞]`. Inputs:
`Bg.MeanExchange` for `H(x, y) = 𝔼[G(x, y) f(y)]`, and `∫G(x, y)dx = ρ(y)`, the definition of the
density. -/
def Excess.MeanDual.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ η r : ℝ, 0 < η → 0 < r →
    ∀ f : Drift → Plane → ℝ≥0∞, Measurable (Function.uncurry f) → IsStationary f →
      ∫⁻ b : Drift, (∫⁻ x in unitCell, ∫⁻ y, f b y ∂(resolventLaw η b r x)) ∂μ =
        ∫⁻ b : Drift, (∫⁻ x in unitCell, ENNReal.ofReal (density η b r x) * f b x) ∂μ

/-- (12.24), §12.4, proof §12.4 (`u.s12.meanenergy`):
`⟨ρ|∇Φ|²⟩ = σ - ½⟨(1+ρ)ξ²⟩/r²` for `|p| = 1`. Inputs: `Excess.SecondMoment`, `Excess.MeanDual`,
(1.9), and (P3): the quarter turn gives half of the second moment for each direction. -/
def Excess.MeanEnergy.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ η r : ℝ, 0 < η → 0 < r →
    ∀ p : Plane, ‖p‖ = 1 →
      stationaryMean μ (fun b x => density η b r x * ‖positionGrad η b r p x‖ ^ 2) =
        runningDiffusivity μ η r -
          (stationaryMean μ (fun b x => (meanShift η b r p x / r) ^ 2) +
            stationaryMean μ (fun b x => density η b r x * (meanShift η b r p x / r) ^ 2)) / 2

/-- (12.25), §12.4, proof §12.4 (`u.s12.meanflux`), and §12.4: `⟨𝐚∇Φ⟩ = σp + ⟨ξ𝐞⟩`,
`⟨∇Φ⟩ = p`, `⟨ρ-1⟩ = ⟨k⟩ = 0`.

Inputs: `Excess.PhiEquation` tested with `ξ` times a cutoff function, `Bg.MeanDivergence`,
`Excess.MeanEnergy`; for the entries off the diagonal (P3) with the quarter turn **and** a
reflection, under which `k` changes its sign (the quarter turn alone leaves a multiple of `J`). -/
def Excess.MeanFlux.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ η r : ℝ, 0 < η → 0 < r →
    ∀ p : Plane,
      stationaryMean μ (fun b => flux (density η b r) (stream η b r) (positionGrad η b r p)) =
          runningDiffusivity μ η r • p +
            stationaryMean μ (fun b x => meanShift η b r p x • residual η b r x) ∧
        stationaryMean μ (fun b => positionGrad η b r p) = p ∧
        stationaryMean μ (fun b x => density η b r x - 1) = 0 ∧
        stationaryMean μ (fun b => stream η b r) = 0

/-! ### From means to averages over a square -/

/-- The averages over a square of the fields of Step 2 are integrable functions of the drift (used
without a word, §12.4). Proof: joint measurability and bounds which depend on `η`, `r` only, from
`Excess.MeanShiftRegular` and the bounds of the gauge (part Model). -/
def Excess.FieldsIntegrable.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (η r : ℝ), 0 < η → 0 < r →
    ∀ (p x : Plane) (l : ℝ), 0 < l →
      Integrable (fun b : Drift => ⨍ y in openSquare x l,
        flux (density η b r) (stream η b r) (positionGrad η b r p) y) μ ∧
      Integrable (fun b : Drift => ⨍ y in openSquare x l, positionGrad η b r p y) μ ∧
      Integrable (fun b : Drift => ⨍ y in openSquare x l,
        meanShift η b r p y • residual η b r y) μ ∧
      Integrable (fun b : Drift => ⨍ y in openSquare x l, (density η b r y - 1)) μ ∧
      Integrable (fun b : Drift => ⨍ y in openSquare x l, stream η b r y) μ ∧
      Integrable (fun b : Drift => ⨍ y in openSquare x l,
        density η b r y * ‖positionGrad η b r p y‖ ^ 2) μ ∧
      Integrable (fun b : Drift => ⨍ y in openSquare x l, (meanShift η b r p y / r) ^ 2) μ

/-- (12.26), §12.4 (`u.s12.restrict`): for the five fields `𝐚∇Φ`, `∇Φ`, `ξ𝐞`, `ρ-1`,
`k` the expectation of the average over `I` on the event `𝒢` is `⟨f⟩ + O(γ)` with
`γ = (r⁻¹ + ℙ[𝒢ᶜ]^{1/4}) 𝗆_r`; and `𝔼⨍ρ|∇Φ|² ≤ ⟨ρ|∇Φ|²⟩ + C/r`, `𝔼⨍ξ² ≤ ⟨ξ²⟩ + C/r` (§12.4, in the
units of the paper). `𝒢` is any measurable event.

Inputs: `Bg.SquareMean` for the expectations of the fields, `Excess.MeanEnergy` with
`ā_r ∈ [1/2, 2]`, Hölder's inequality with the exponents `4`, `4`, `2`. -/
def Excess.Restrict.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∀ η r : ℝ, 0 < η → 1 ≤ r → runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2 →
    ∀ (x p : Plane) (G : Set Drift) (M : ℝ), ‖p‖ = 1 → MeasurableSet G → GaugeMomentsLE μ η r M →
      let γ := (1 / r + μ.real Gᶜ ^ (1 / 4 : ℝ)) * M
      ‖(∫ b in G, (⨍ y in openSquare x r,
          flux (density η b r) (stream η b r) (positionGrad η b r p) y) ∂μ) -
        stationaryMean μ (fun b => flux (density η b r) (stream η b r) (positionGrad η b r p))‖ ≤
          C * γ ∧
      ‖(∫ b in G, (⨍ y in openSquare x r, positionGrad η b r p y) ∂μ) -
        stationaryMean μ (fun b => positionGrad η b r p)‖ ≤ C * γ ∧
      ‖(∫ b in G, (⨍ y in openSquare x r, meanShift η b r p y • residual η b r y) ∂μ) -
        stationaryMean μ (fun b y => meanShift η b r p y • residual η b r y)‖ ≤ C * γ ∧
      |(∫ b in G, (⨍ y in openSquare x r, (density η b r y - 1)) ∂μ) -
        stationaryMean μ (fun b y => density η b r y - 1)| ≤ C * γ ∧
      |(∫ b in G, (⨍ y in openSquare x r, stream η b r y) ∂μ) -
        stationaryMean μ (fun b => stream η b r)| ≤ C * γ ∧
      ∫ b, (⨍ y in openSquare x r, density η b r y * ‖positionGrad η b r p y‖ ^ 2) ∂μ ≤
        stationaryMean μ (fun b y => density η b r y * ‖positionGrad η b r p y‖ ^ 2) + C / r ∧
      ∫ b, (⨍ y in openSquare x r, (meanShift η b r p y / r) ^ 2) ∂μ ≤
        stationaryMean μ (fun b y => (meanShift η b r p y / r) ^ 2) + C / r

/-- **Lemma 12.4**, §12.4; proof §12.4. `C` and `ε₀` are universal. The matrix has the
entries `𝔼[1_𝒢 𝖥̃(I; 𝐚_r, ā_r)]_{ij}`; a bound of the operator norm. Each of the two terms of the
hypothesis is at most `ε`. Of the hypotheses on the drift only (P1), (P3) are used.

Assembly: `Excess.Mean.proof_of`. -/
def Excess.Mean.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ),
    IsDriftLaw μ Q → ∀ η r ε : ℝ, 0 < η → 1 ≤ r → ε ∈ Ioc 0 ε₀ →
    runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2 →
    ∀ (x : Plane) (G : Set Drift) (M : ℝ), MeasurableSet G → GaugeMomentsLE μ η r M →
      (∀ b ∈ G, gaugeExcess μ η r x r b ≤ ENNReal.ofReal ε ∧
        holderNorm (9 / 10) x r (fun y => r • residual η b r y) ≤ ENNReal.ofReal ε) →
      OpNormLE (fun i j => ∫ b in G, correctedFluxDefect (openSquare x r) (density η b r)
          (stream η b r) (runningDiffusivity μ η r) i j ∂μ)
        (C * ε ^ 2 + C * ((1 / r + μ.real Gᶜ ^ (1 / 4 : ℝ)) * M))

end PlanarDrift
