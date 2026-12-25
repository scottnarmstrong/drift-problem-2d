module

public import PlanarDrift.Defs.Excess
public import PlanarDrift.Defs.Space

/-! Subsection 12.3: Lemma 12.3, the change of the gauge, with its steps (§12.3).

Two gauges of one drift `β` in the square `3I`, where `I` has the centre `x` and the side `s`: the
long one `(ρ, k, e)` at the length `r ≥ s`, and the short one `(ρ', k', e')` at the length `s`
(`ρ^♯`, `k^♯`, `𝐞^♯` in the paper). Both are `IsLocalGauge`, so no resolvent and no second drift
occurs: two drifts `𝐛`, `𝐛^♯` which are equal in `3I` give one `β = η𝐛` there, by
`Excess.LocalGauge`. Everything is deterministic, and there is no condition on `η`.

Units: the paper works in units of `s` with `𝐞 = s 𝐞_r`, `𝐞^♯ = s 𝐞_s^♯`. Here all lengths are
kept, and the norms of `Defs/Norms.lean` are in units of the side.

**Pairings with `∇·e'` and `curl e'`** (§12.3). The field `e'` is small in `C^{9/10}`.
This does **not** bound `∇·e'` in the norm of order `-1/10`: it is the excluded endpoint `α = 1 - s`
of `Bg.DivergenceNorm`, and no statement below claims such a bound. Use `s = 1/9`, for which
`1 - s = 8/9 < 9/10`: `Bg.DivergenceNorm` bounds `N_{1/9}(∇·e')`, `TK.FunToPos` bounds
`P_{1/9}(χ-1)` by the norm of order `9/10` of `χ-1`, and `Bg.FracDuality` pairs them. Or integrate
by parts, as the paper does at §12.3. `Bg.DivergenceNorm` asks for `e' ∈ C¹` of the plane: multiply
`e'` by a cutoff function which is one near the closed square.

**Energies.** As in the paper `χ = ρ/ρ'` and
`κ = k - χk'`. The energy `Z(v)` is `energyNorm I ρ Dv`, which does not depend on the unit; a field
of order one has the norm `s · N(·)` in these units. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- The gauges of a drift are local gauges in every square: Lemma 3.1 (ii) and (3.4), with the
bounds of `ρ_r`, `1/ρ_r`, `k_r` for each drift (`x.model.density`, `x.model.gauge`), §3.1,
§6.1. -/
def Excess.LocalGauge.Stmt : Prop :=
  ∀ (η r : ℝ) (b : Drift), 0 < η → 0 < r → ∀ (z : Plane) (l : ℝ), 0 < l →
    IsLocalGauge (openSquare z l) r (fun y => η • b y) (density η b r) (stream η b r)
      (residual η b r)

/-- (12.12) and (12.13), §12.3 (`u.s12.localgauge`; the same computation as (3.6),
§3.2), for two local gauges of one drift in a square: `χ = ρ/ρ'` and `κ = k - χk'` are in `H¹`,
`e = (𝐚')ᵗ∇χ + χe' + J∇κ`, and `-∇·((𝐚')ᵗ∇χ) = ∇·((χ-1)e') + ∇·(e' - e)`.

(12.14) is algebra: with `𝐝 = r²(e - e(x)) - s²e'` one has `ρ - ρ' = ∇·𝐝`, `k - k' = curl 𝐝` by
`IsLocalGauge`, hence `χ - 1 = ∇·𝐝 - (χ-1) s²∇·e'` and `κ = curl 𝐝 - (χ-1) s² curl e'`.

Inputs: `Bg.H1Div`, `Bg.H1Mul`, `Bg.ConstantSkew`. -/
def Excess.GaugeQuotient.Stmt : Prop :=
  ∀ (z : Plane) (l r s : ℝ), 0 < l → ∀ (β e e' : Plane → Plane) (ρ k ρ' k' : Plane → ℝ),
    IsLocalGauge (openSquare z l) r β ρ k e → IsLocalGauge (openSquare z l) s β ρ' k' e' →
    ∃ Dχ Dκ : Plane → Plane,
      IsH1 (openSquare z l) (fun y => ρ y / ρ' y) Dχ ∧
      IsH1 (openSquare z l) (fun y => k y - ρ y / ρ' y * k' y) Dκ ∧
      (∀ᵐ y ∂volume.restrict (openSquare z l),
        e y = flux ρ' (-k') Dχ y + (ρ y / ρ' y) • e' y + rot (Dκ y)) ∧
      IsPerturbedSol (openSquare z l) ρ' (-k') e' 1 0 0 (fun y => e' y - e y)
        (fun y => ρ y / ρ' y - 1) Dχ

/-- The hypotheses of Lemma 12.3 without the bound of `ρ_r/ρ_s^♯`, §12.3: two gauges of one
drift in `3I`, `ℰ(3I; 𝐚^♯, σ) ≤ ε`, and (12.10), where each of the three terms is at most `ε`.
-/
structure IsGaugePair (ε σ s r : ℝ) (x : Plane) (β : Plane → Plane) (ρ k : Plane → ℝ)
    (e : Plane → Plane) (ρ' k' : Plane → ℝ) (e' : Plane → Plane) : Prop where
  long : IsLocalGauge (openSquare x (3 * s)) r β ρ k e
  short : IsLocalGauge (openSquare x (3 * s)) s β ρ' k' e'
  excess_le : excess x (3 * s) ρ' k' σ ≤ ENNReal.ofReal ε
  residual_short : holderNorm (9 / 10) x (3 * s) (fun y => s • e' y) ≤ ENNReal.ofReal ε
  residual_centre : s * ‖e x‖ ≤ ε
  residual_long :
    holderNorm (9 / 10) x (3 * s) (fun y => (r ^ 2 / s) • (e y - e x)) ≤ ENNReal.ofReal ε

/-- The conclusion of Step 1, (12.15), with the bound `δ`:
`sup_{(3/2)I} |χ-1| + ‖χ-1‖_{H^{9/10}(I)} + ‖κ‖_{H^{9/10}(I)} ≤ δ`. -/
structure IsGaugeClose (δ s : ℝ) (x : Plane) (ρ k ρ' k' : Plane → ℝ) : Prop where
  sup_le : ∀ y ∈ openSquare x (3 / 2 * s), |ρ y / ρ' y - 1| ≤ δ
  ratio : ∃ Dχ, IsH1 (openSquare x s) (fun y => ρ y / ρ' y - 1) Dχ ∧
    funNorm (1 / 10) x s (fun y => ρ y / ρ' y - 1) Dχ ≤ ENNReal.ofReal δ
  stream : ∃ Dκ, IsH1 (openSquare x s) (fun y => k y - ρ y / ρ' y * k' y) Dκ ∧
    funNorm (1 / 10) x s (fun y => k y - ρ y / ρ' y * k' y) Dκ ≤ ENNReal.ofReal δ

/-- Step 1, one step: (12.16), §12.3 (`u.s12.onestep`). For `0 < ℓ ≤ 1` and a square `□`
with centre `y` and side `ℓs` such that `3□ ⊆ 3I`, `|χ(y)-1| ≤ C(ℓ) ε (1 + ‖χ-1‖_{L²(3□)})`, if `ε`
is small depending on `ℓ`; the norm is normalized. The values at points are meant literally: `ρ` and
`ρ'` are continuous, by `IsLocalGauge.divergence_eq`.

Inputs: `Excess.GaugeQuotient`, Lemma 6.2 (iii), Proposition 6.9 and Proposition 6.7 with `c₁ = 1`,
`c₂ = c₃ = 0` for the field `(ρ', -k')`, `Bg.CircleMean` with `μ = 0`, and for `∫ϑ(χ-1)∇·e'` the
pairing with `s = 1/9` or the integration by parts of §12.3 (see the head of the file). -/
def Excess.QuotientStep.Stmt : Prop :=
  ∀ ℓ ∈ Ioc (0 : ℝ) 1, ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ (ε σ s r : ℝ) (x : Plane) (β e e' : Plane → Plane) (ρ k ρ' k' : Plane → ℝ),
      ε ∈ Ioc 0 ε₀ → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < s → s ≤ r →
      IsGaugePair ε σ s r x β ρ k e ρ' k' e' →
      ∀ y, openSquare y (3 * (ℓ * s)) ⊆ openSquare x (3 * s) →
        ENNReal.ofReal |ρ y / ρ' y - 1| ≤
          ENNReal.ofReal (C * ε) * (1 + avgNorm 2 y (3 * (ℓ * s)) fun y' => ρ y' / ρ' y' - 1)

/-- Step 1, (12.15), §12.3 (`u.s12.ratio`). `C` does not depend on `K`.

Proof: `Excess.QuotientStep` with `ℓ = 1/(3K+3)`, applied `K+1` times on squares between `3I` and
`2I`, and once more with `ℓ = 1/6`; then Proposition 6.7 in `(3/2)I` with side `s/2` for the unit
square, (12.12) for `∇κ`, (12.14) for a mean of `κ`, where the term `(χ-1) curl e'` is treated
as the divergence in `Excess.QuotientStep`, Lemma 6.3 (i). -/
def Excess.GaugeRatio.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (ε σ s r : ℝ) (x : Plane) (β e e' : Plane → Plane) (ρ k ρ' k' : Plane → ℝ),
      ε ∈ Ioc 0 ε₀ → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < s → s ≤ r →
      IsGaugePair ε σ s r x β ρ k e ρ' k' e' →
      avgNorm 2 x (3 * s) (fun y => ρ y / ρ' y) ≤ ENNReal.ofReal ((ε ^ K)⁻¹) →
      IsGaugeClose (C * ε) s x ρ k ρ' k'

/-- Step 2, first half, §12.3 (`u.s12.halfdefect`), with (12.17), (12.18) and the first
bound of (12.21): an `𝐚`-harmonic function `v` in `I` is almost `𝐚'`-harmonic, its flux is close
to `σ∇v` in both gauges, and it is close in energy to the `𝐚'`-harmonic function `v'` with the same
boundary values.

Inputs: `Bg.H1Div`, `Bg.H10Mul` for the test functions `φ/χ`, `κφ/χ` (no `W^{1,4}` is needed),
the products (12.11), Proposition 6.4 in `I`, where `ℰ(I; 𝐚', σ) ≤ 3^{1/96} ε` since `I` is a cell
of `3I`. -/
def Excess.HarmonicTransfer.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ (ε σ s r : ℝ) (x : Plane) (β e e' : Plane → Plane) (ρ k ρ' k' : Plane → ℝ),
      ε ∈ Ioc 0 ε₀ → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < s → s ≤ r →
      IsGaugePair ε σ s r x β ρ k e ρ' k' e' → IsGaugeClose ε s x ρ k ρ' k' →
      ∀ (v : Plane → ℝ) (Dv : Plane → Plane), IsH1 (openSquare x s) v Dv →
        IsWeakSol (openSquare x s) ρ k 0 0 Dv →
        ENNReal.ofReal s * negNorm (1 / 10) x s Dv ≤
            ENNReal.ofReal (C * energyNorm (openSquare x s) ρ Dv) ∧
          divNorm (1 / 10) x s (flux ρ' k' Dv) ≤
            ENNReal.ofReal (C * ε * energyNorm (openSquare x s) ρ Dv) ∧
          ENNReal.ofReal s * negNorm (1 / 10) x s (fun y => flux ρ' k' Dv y - σ • Dv y) ≤
            ENNReal.ofReal (C * ε * energyNorm (openSquare x s) ρ Dv) ∧
          s * ‖⨍ y in openSquare x s, (flux ρ k Dv y - σ • Dv y)‖ ≤
            C * ε * energyNorm (openSquare x s) ρ Dv ∧
          ∀ (v' : Plane → ℝ) (Dv' : Plane → Plane), IsH1 (openSquare x s) v' Dv' →
            IsWeakSol (openSquare x s) ρ' k' 0 0 Dv' →
            IsH10 (openSquare x s) (fun y => v y - v' y) (fun y => Dv y - Dv' y) →
            energyNorm (openSquare x s) ρ (fun y => Dv y - Dv' y) ≤
              C * ε * energyNorm (openSquare x s) ρ Dv

/-- Step 2, conclusion, §12.3 (`u.s12.adjoint`): `ℰ₀(I; 𝐚, σ) ≤ C ε`. The second half, for
`𝐚ᵗ`-harmonic functions, is (12.19) and (12.20).

Inputs: `Excess.HarmonicTransfer`, `Excess.SameEnergy` for both gauges, (3.11) for `𝐚'`,
`Bg.Dirichlet`, Lemma 6.2 (i). -/
def Excess.DefectTransfer.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ (ε σ s r : ℝ) (x : Plane) (β e e' : Plane → Plane) (ρ k ρ' k' : Plane → ℝ),
      ε ∈ Ioc 0 ε₀ → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < s → s ≤ r →
      IsGaugePair ε σ s r x β ρ k e ρ' k' e' → IsGaugeClose ε s x ρ k ρ' k' →
      defect (openSquare x s) ρ k σ ≤ ENNReal.ofReal (C * ε)

/-- Step 3, §12.3 (`u.s12.compare`): the corrected flux defects of the two gauges are equal up
to `C ε²`, and at most `C ε`. The bound of the defect from Step 2 is a hypothesis.

Inputs: `Excess.FluxDefectAffine` for both gauges, `Excess.HarmonicTransfer`, Proposition 6.4,
Lemma 6.3 (ii), (iii), `Excess.FluxDefectPair`. The integrals of `(χ-1)∇·e'` and `(χ-1) curl e'`
are pairings of the orders `1/9` and `-1/9` (not `1/10`, see the head of the file), so no integral
over `∂I` is needed. -/
def Excess.CorrectedTransfer.Stmt : Prop :=
  ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ (ε σ s r : ℝ) (x : Plane) (β e e' : Plane → Plane) (ρ k ρ' k' : Plane → ℝ),
      ε ∈ Ioc 0 ε₀ → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < s → s ≤ r →
      IsGaugePair ε σ s r x β ρ k e ρ' k' e' → IsGaugeClose ε s x ρ k ρ' k' →
      defect (openSquare x s) ρ k σ ≤ ENNReal.ofReal ε →
      OpNormLE (correctedFluxDefect (openSquare x s) ρ' k' σ) (C * ε) ∧
      OpNormLE (correctedFluxDefect (openSquare x s) ρ k σ -
        correctedFluxDefect (openSquare x s) ρ' k' σ) (C * ε ^ 2)

/-- **Lemma 12.3**, §12.3. `C` is universal, `ε₀` depends on `K` only. The hypotheses are
those of the paper: `σ ∈ [1/2, 2]` is said at §12.1, and that `ρ`, `ρ⁻¹`, `k` are bounded in `3I`
(without a bound which enters `C` or `ε₀`) is a part of `IsLocalGauge`. The bound of the corrected
flux defect of `𝐚` follows by the triangle inequality.

Assembly: `Excess.Transfer.proof_of`, from `Excess.GaugeRatio`, `Excess.DefectTransfer` and
`Excess.CorrectedTransfer`. -/
def Excess.Transfer.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (ε σ s r : ℝ) (x : Plane) (β e e' : Plane → Plane) (ρ k ρ' k' : Plane → ℝ),
      ε ∈ Ioc 0 ε₀ → σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < s → s ≤ r →
      IsGaugePair ε σ s r x β ρ k e ρ' k' e' →
      avgNorm 2 x (3 * s) (fun y => ρ y / ρ' y) ≤ ENNReal.ofReal ((ε ^ K)⁻¹) →
      defect (openSquare x s) ρ k σ ≤ ENNReal.ofReal (C * ε) ∧
      OpNormLE (correctedFluxDefect (openSquare x s) ρ' k' σ) (C * ε) ∧
      OpNormLE (correctedFluxDefect (openSquare x s) ρ k σ -
        correctedFluxDefect (openSquare x s) ρ' k' σ) (C * ε ^ 2)

end PlanarDrift
