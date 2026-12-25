module

public import PlanarDrift.Statements.Bg.Eigenvalue
public import PlanarDrift.Statements.Sharp.Main

/-! The proof of Theorem C, §13.3, from the lemmas Lemma 13.1 and l.SH.lil. Assemblies in
`Proofs/Sharp/Rate/`: `Sharp.Dyadic`, `Sharp.Bounds`, `Sharp.RateUnit`, `Sharp.Rate`.

**Differences from the paper.** `w_R = (u_R - x₁)/D_R` with `(log log R / log R)^{1/2}` in place of
`D_R`. The bound in `H^{3/4}(U)` is replaced by `Good.DirichletWeighted` and
`Good.DirichletCompact`, the convergence in `H^{5/4}` by `Bg.TestLaplacian`, and the choice of a
subsequence by finitely many averages, `Bg.SupTest`. The null set does not depend on the solutions
`u_R`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-- `(log log R / log R)^{1/2}`, the rate of Theorems A and C. -/
noncomputable def rateSize (R : ℝ) : ℝ := √(Real.log (Real.log R) / Real.log R)

/-- Theorem C for one drift and one domain, `SharpRateOn` without the "almost surely". -/
def IsSharpRate (η : ℝ) (b : Plane → Plane) (U : Set Plane) (l : ℝ) : Prop :=
  ∀ u : ℝ → Plane → ℝ,
    (∀ R : ℝ, 0 < R →
      SolvesDirichlet U 1 (fun x => (η * R) • b (R • x)) 0 (fun x => x 0) (u R)) →
    limsup (fun R : ℝ => ENNReal.ofReal √(Real.log R / Real.log (Real.log R)) *
      eLpNorm (fun x => u R x - x 0) 2 (volume.restrict U)) atTop =
      ENNReal.ofReal (√(8 * Real.pi) / l)

/-- The upper bound in (13.8) along the powers of two, for one drift: the limit superior of
`|∫_V (u - x₁) Δφ| / (log log r / log r)^{1/2}` is at most `a`, uniformly for all solutions `u` with
`‖u - x₁‖ ≤ M (log log r / log r)^{1/2}`. -/
def Sharp.IsUpper (η : ℝ) (b : Plane → Plane) (V : Set Plane) (φ : Plane → ℝ) (M a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (u : Plane → ℝ) (p : Plane → Plane),
    IsHomogeneousSol V (fun x => (η * 2 ^ n) • b ((2 : ℝ) ^ n • x)) u p →
    eLpNorm (fun x => u x - x 0) 2 (volume.restrict V) ≤ ENNReal.ofReal (M * rateSize (2 ^ n)) →
    |∫ x in V, (u x - x 0) * Δ φ x| ≤ (a + ε) * rateSize (2 ^ n)

/-- The lower bound in (13.8) along the powers of two: the limit superior is at least `a`. -/
def Sharp.IsLower (η : ℝ) (b : Plane → Plane) (V : Set Plane) (φ : Plane → ℝ) (M a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ∀ (u : Plane → ℝ) (p : Plane → Plane),
    IsHomogeneousSol V (fun x => (η * 2 ^ n) • b ((2 : ℝ) ^ n • x)) u p →
    eLpNorm (fun x => u x - x 0) 2 (volume.restrict V) ≤ ENNReal.ofReal (M * rateSize (2 ^ n)) →
    (a - ε) * rateSize (2 ^ n) ≤ |∫ x in V, (u x - x 0) * Δ φ x|

/-! ### Leaves -/

/-- The numbers of Section 13 along the powers of two, for fixed `η`: `D_r` is asymptotic to
`(log log r / log r)^{1/2}`, `g_r^{1/2} = o(D_r)`, and `σ = ā_{r₀} → ā`, §13.3, because `r₀ → ∞`. -/
def Sharp.RateNumbers.Stmt : Prop :=
  ∀ (μ : Measure Drift) [hμ : IsProbabilityMeasure μ] (Q η A Cst P : ℝ), 0 < Q → 0 < η →
    ∀ S : ℝ → Scales, (S = fun r => ⟨μ, hμ, Q, η, A, Cst, P, r⟩) →
    Tendsto (fun n : ℕ => (S (2 ^ n)).D / rateSize (2 ^ n)) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => √(S (2 ^ n)).g / rateSize (2 ^ n)) atTop (nhds 0) ∧
    ∀ ahom : ℝ, Tendsto (runningDiffusivity μ η) atTop (nhds ahom) →
      Tendsto (fun n : ℕ => (S (2 ^ n)).σ) atTop (nhds ahom)

/-- (13.8) for all real `R`, §13.3, for one drift: the bounds along the powers of two for
finitely many dilated functions `φ(·/θᵢ)`, `1 ≤ θᵢ ≤ 2`, give the upper bound for all `R`. The `θᵢ`
and the sets `Wᵢ` do not depend on the drift.

Proof: `R = θ r`, `r = 2ⁿ`; `u^θ(y) = θ u(y/θ)` solves the equation at the length `r` in `θV`, and
`∫_V (u - x₁) Δφ = θ⁻¹ ∫_{θV} (u^θ - x₁) Δφ^θ`, `‖u^θ - x₁‖ = θ² ‖u - x₁‖`. `W = W_i` is a
neighbourhood of the support of `φ(·/θᵢ)` which lies in `θV` for all `θ` near `θᵢ`. The rate is
decreasing for large `R`, and its values at `r` and `θr` are asymptotic. No measurability of the
drift is needed. -/
def Sharp.DilateNet.Stmt : Prop :=
  ∀ (V : Set Plane) (φ : Plane → ℝ) (M ε : ℝ), IsOpen V → Bornology.IsBounded V → IsTest V φ →
    0 < ε → ∃ (m : ℕ) (θ : Fin m → ℝ) (W : Fin m → Set Plane) (M' : ℝ),
      (∀ i, θ i ∈ Icc (1 : ℝ) 2 ∧ IsOpen (W i) ∧ Bornology.IsBounded (W i) ∧
        IsTest (W i) fun x => φ ((θ i)⁻¹ • x)) ∧
      ∀ (η : ℝ) (b : Plane → Plane),
        (∀ i, Sharp.IsUpper η b (W i) (fun x => φ ((θ i)⁻¹ • x)) M'
          (√(8 * Real.pi) * √(∫ x, φ ((θ i)⁻¹ • x) ^ 2))) →
        ∀ᶠ R : ℝ in atTop, ∀ (u : Plane → ℝ) (p : Plane → Plane),
          IsHomogeneousSol V (fun x => (η * R) • b (R • x)) u p →
          eLpNorm (fun x => u x - x 0) 2 (volume.restrict V) ≤ ENNReal.ofReal (M * rateSize R) →
          |∫ x in V, (u x - x 0) * Δ φ x| ≤
            (√(8 * Real.pi) * √(∫ x, φ x ^ 2) + ε) * rateSize R

/-- The change of units `x = K y`, for one drift: `u_R(K·)/K` solves the problem in `K⁻¹U` at the
length `KR`, and `‖u_R - x₁‖_{L²(U)} = K² ‖u_R(K·)/K - x₁‖_{L²(K⁻¹U)}`; the rates at `R` and `KR`
are asymptotic. Input: `Bg.H1Affine`, or `Drift.Rescale` and `Drift.Rescale.proof`. -/
def Sharp.RateDilate.Stmt : Prop :=
  ∀ (η : ℝ) (b : Plane → Plane) (U : Set Plane) (K l : ℝ), IsOpen U → 1 ≤ K → 0 < l →
    IsSharpRate η b ((fun y => K • y) ⁻¹' U) (K ^ 2 * l) → IsSharpRate η b U l

/-! ### Steps which are assembled from the leaves -/

/-- (13.8) along the powers of two, §13.3, with a null set which depends on `V`, `φ`, `M`. From
`Sharp.Test`, `Sharp.Iterated`, `Sharp.RateNumbers`. -/
def Sharp.Dyadic.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀,
      (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) →
      ∀ ahom : ℝ, 0 < ahom → Tendsto (runningDiffusivity μ η) atTop (nhds ahom) →
      ∀ (V : Set Plane) (φ : Plane → ℝ) (M : ℝ), IsOpen V → Bornology.IsBounded V → IsTest V φ →
        ∀ᵐ b : Drift ∂μ, Sharp.IsUpper η b V φ M (√(8 * Real.pi) * √(∫ x, φ x ^ 2)) ∧
          Sharp.IsLower η b V φ M (√(8 * Real.pi) * √(∫ x, φ x ^ 2))

/-- What takes the place of "`w_R` is bounded in `H^{3/4}(U)`", §13.3: for `U` in the unit square,
almost surely for all large `R`, bounds of `u - x₁` in `L²(U)`, near the boundary, and of its
distance from finitely many averages. From `Drift.GoodAbove` and `Good.DirichletLarge`,
`Good.DirichletWeighted`, `Good.DirichletCompact` for `f = 0`, `h = x₁`, `S = R`. -/
def Sharp.Bounds.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀,
      (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) →
      ∀ U, IsLipschitzDomain U → U ⊆ openSquare 0 1 → ∃ M : ℝ, 0 < M ∧
        (∀ᵐ b : Drift ∂μ, ∀ᶠ R : ℝ in atTop, ∀ u : Plane → ℝ,
          SolvesDirichlet U 1 (fun x => (η * R) • b (R • x)) 0 (fun x => x 0) u →
          eLpNorm (fun x => u x - x 0) 2 (volume.restrict U) ≤ ENNReal.ofReal (M * rateSize R) ∧
          layerNorm U (fun x => u x - x 0) ≤ ENNReal.ofReal (M * rateSize R)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (E : Fin m → Set Plane),
          (∀ j, MeasurableSet (E j) ∧ E j ⊆ U ∧ volume (E j) ≠ 0) ∧
          Pairwise (fun i j => Disjoint (E i) (E j)) ∧
          ∀ᵐ b : Drift ∂μ, ∀ᶠ R : ℝ in atTop, ∀ u : Plane → ℝ,
            SolvesDirichlet U 1 (fun x => (η * R) • b (R • x)) 0 (fun x => x 0) u →
            eLpNorm (fun x => (u x - x 0) -
                ∑ j, (E j).indicator (fun _ => ⨍ y in E j, (u y - y 0)) x) 2 (volume.restrict U) ≤
              ENNReal.ofReal (ε * rateSize R)

/-- Theorem C for a domain in the unit square, §13.3. From `Sharp.Dyadic`, `Sharp.Bounds`,
`Sharp.DilateNet`, `Bg.TestLaplacian`, `Bg.SupTest`, `Bg.FirstEigenvalue`. -/
def Sharp.RateUnit.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
    ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀,
      (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) →
      ∀ ahom : ℝ, 0 < ahom → Tendsto (runningDiffusivity μ η) atTop (nhds ahom) →
      ∀ U, IsLipschitzDomain U → U ⊆ openSquare 0 1 → ∀ l : ℝ, IsFirstEigenvalue U l →
        SharpRateOn μ η U l

end PlanarDrift
