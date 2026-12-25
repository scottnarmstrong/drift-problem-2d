module

public import PlanarDrift.Defs.Coupling
public import PlanarDrift.Defs.Drift
public import PlanarDrift.Defs.Particle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! **The main theorems:** Theorem A, §1.2, the estimate (1.3) at a single scale, §1.2,
Theorem B, §1.4, and Theorem C, §1.4.

The constants `η₀`, `ahom` and `C` are chosen after the law of the drift and before the realization `ω`,
the scale and the data. The statements are for every probability space on which the drift is defined. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

universe u

/-- What the estimate (1.3) ((1.3), §1.2) says about the numbers `ahom η`,
`0 < η ≤ η₀`, at one scale `R`. The constant `C` depends on `U` and `ε`, and not on `η` or `R`. The
event `G` depends on the drift only, and not on the data `f`, `h`. -/
def HomogenizesTo {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (b : Ω → Plane → Plane)
    (η₀ : ℝ) (ahom : ℝ → ℝ) : Prop :=
  (∀ η ∈ Ioc 0 η₀, ahom η ∈ Icc (3 / 4) (4 / 3)) ∧
  ∀ U, IsLipschitzDomain U → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 2 ≤ R →
    (∀ ω f Df h Dh D2h, IsH1 U f Df → IsH2 U h Dh D2h →
      UniquelySolvable U 1 (fun x => (η * R) • b ω (R • x)) f h ∧
      UniquelySolvable U (ahom η) 0 f h) ∧
    ∃ G : Set Ω, MeasurableSet[fieldSigma b univ] G ∧ ENNReal.ofReal (1 - ε) ≤ P G ∧
      ∀ ω ∈ G, ∀ f Df h Dh D2h, IsH1 U f Df → IsH2 U h Dh D2h → ∀ uR ubar,
        SolvesDirichlet U 1 (fun x => (η * R) • b ω (R • x)) f h uR →
        SolvesDirichlet U (ahom η) 0 f h ubar →
        eLpNorm (fun x => uR x - ubar x) 2 (volume.restrict U) ≤
          ENNReal.ofReal (C * Real.log R ^ (-(1 / 2) : ℝ)) * (h1Norm U f Df + h2Norm U h Dh D2h)

/-- **The estimate (1.3)** at a single scale ((1.3), §1.2).  Theorem A does not imply it. -/
def SingleScale.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q : ℝ), IsRandomDrift P b Q →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ ahom : ℝ → ℝ, HomogenizesTo P b η₀ ahom

/-- What Theorem A says about the numbers `ahom η` and the random lengths `X η`, for `0 < η ≤ η₀`.
`X η` is determined by the drift, is at least `4`, and exceeds `R` with probability at most
`C₀ (log R)^{-100}`. So it is finite almost surely; where it is infinite, nothing is claimed. The
constant `C` depends on `U`, and not on `η`, the realization, `R` or the data. -/
def HomogenizesAbove {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (b : Ω → Plane → Plane)
    (η₀ C₀ : ℝ) (ahom : ℝ → ℝ) (X : ℝ → Ω → ℝ≥0∞) : Prop :=
  (∀ η ∈ Ioc 0 η₀, ahom η ∈ Icc (3 / 4) (4 / 3) ∧
    Measurable[fieldSigma b univ] (X η) ∧ (∀ ω, 4 ≤ X η ω) ∧
    ∀ R : ℝ, 4 ≤ R → P {ω | ENNReal.ofReal R < X η ω} ≤ ENNReal.ofReal (C₀ / Real.log R ^ 100)) ∧
  ∀ U, IsLipschitzDomain U → ∃ C : ℝ, ∀ η ∈ Ioc 0 η₀, ∀ ω, ∀ R : ℝ, X η ω ≤ ENNReal.ofReal R →
    ∀ f Df h Dh D2h, IsH1 U f Df → IsH2 U h Dh D2h →
      UniquelySolvable U 1 (fun x => (η * R) • b ω (R • x)) f h ∧
      UniquelySolvable U (ahom η) 0 f h ∧
      ∀ uR ubar, SolvesDirichlet U 1 (fun x => (η * R) • b ω (R • x)) f h uR →
        SolvesDirichlet U (ahom η) 0 f h ubar →
        eLpNorm (fun x => uR x - ubar x) 2 (volume.restrict U) ≤
          ENNReal.ofReal (C * √(Real.log (Real.log R) / Real.log R)) *
            (h1Norm U f Df + h2Norm U h Dh D2h)

/-- **Theorem A** (`t.A`, §1.2). -/
def TheoremA.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q : ℝ), IsRandomDrift P b Q →
    ∃ η₀ C₀ : ℝ, 0 < η₀ ∧ ∃ (ahom : ℝ → ℝ) (X : ℝ → Ω → ℝ≥0∞), HomogenizesAbove P b η₀ C₀ ahom X

/-- `a` is the running diffusivity `ā_r`, (1.9), §1.4. Here `K (ω, x)` is the law of the
particle which starts at `x` in the drift `b ω`. -/
def IsRunningDiffusivity {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (K : Kernel (Ω × Plane) Path) (r a : ℝ) : Prop :=
  0 < a ∧
    ∫⁻ ω, (∫⁻ x in unitCell, ∫⁻ q, ‖position q - x‖ₑ ^ 2 ∂(pathTimeLaw (K (ω, x)) r)) ∂P =
      ENNReal.ofReal (4 * r ^ 2 * a)

/-- `S` is the running strength `Q_r` of the drift, (1.10), §1.4. The integral converges
absolutely. -/
def IsRunningStrength {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (b : Ω → Plane → Plane)
    (K : Kernel (Ω × Plane) Path) (r S : ℝ) : Prop :=
  CovIntegrable P (fun ω x => timeAverage (K (ω, x)) r (b ω)) ∧
  ∀ i j, covIntegral P (fun ω x => timeAverage (K (ω, x)) r (b ω)) i j = if i = j then S else 0

/-- What Theorem B says for one `η`, with the diffusivity `ahom`. The first clause says that the
diffusion exists and is unique, for every realization and every starting point. -/
def FlowsTo {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (b : Ω → Plane → Plane)
    (Q η C ahom : ℝ) : Prop :=
  ∃ K : Kernel (Ω × Plane) Path,
    (∀ ω x, IsParticle η (b ω) x (K (ω, x)) ∧
      ∀ Px, IsParticle η (b ω) x Px → Px = K (ω, x)) ∧
    ∃ a S : ℝ → ℝ,
      (∀ r, 1 ≤ r →
        IsRunningDiffusivity P K r (a r) ∧ IsRunningStrength P b K r (S r) ∧
        |a r - ahom| ≤ C * idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r ∧
        |η ^ 2 * S r / (4 * Real.pi * a r ^ 2) / idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r - 1| ≤
          C * idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r ^ (1 / 10 : ℝ) ∧
        (idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r ^ (-(1 / 16) : ℝ) ≤ r →
          |a r - ahom - 2 * ahom * idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r| ≤
            C * idealCoupling (η ^ 2 * Q / (4 * Real.pi)) r ^ (11 / 10 : ℝ))) ∧
      Tendsto (fun r => η ^ 2 * S r / (4 * Real.pi * a r ^ 2) * Real.log r) atTop (𝓝 1) ∧
      Tendsto (fun r => (a r - ahom) * Real.log r) atTop (𝓝 (2 * ahom))

/-- **Theorem B** (`t.B`, §1.4), "with `ahom` as in Theorem A": here `ahom` is determined by the
estimate (1.3), `HomogenizesTo`; `MainTheorems` says that it is the one of Theorem A. -/
def TheoremB.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q : ℝ), IsRandomDrift P b Q →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ ahom : ℝ → ℝ, HomogenizesTo P b η₀ ahom ∧
      ∃ C : ℝ, ∀ η ∈ Ioc 0 η₀, FlowsTo P b Q η C (ahom η)

/-- `l` is an eigenvalue of `-Δ` in `U` with zero boundary values: there is an eigenfunction in
`H¹₀(U)` which is not zero. -/
def IsDirichletEigenvalue (U : Set Plane) (l : ℝ) : Prop :=
  ∃ (u : Plane → ℝ) (p : Plane → Plane), IsH10 U u p ∧ ¬u =ᵐ[volume.restrict U] 0 ∧
    ∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = l * ∫ x in U, u x * φ x

/-- `l = λ₁(U)` is the first eigenvalue of `-Δ` in `U` with zero boundary values, §1.4. -/
def IsFirstEigenvalue (U : Set Plane) (l : ℝ) : Prop :=
  IsDirichletEigenvalue U l ∧ ∀ m, IsDirichletEigenvalue U m → l ≤ m

/-- What Theorem C says for `0 < η ≤ η₀`: the domain has a first eigenvalue `l > 0`, the Dirichlet
problems for `f = 0` and `h(x) = x₁` have exactly one solution `u_R`, and almost surely
`limsup (log R / log log R)^{1/2} ‖u_R - x₁‖_{L²(U)} = (8π)^{1/2} / l` as `R → ∞` through the real
numbers. The limit superior is taken in `[0,∞]`. The null set may depend on `U` and `η`. -/
def SharpRate {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (b : Ω → Plane → Plane) (η₀ : ℝ) :
    Prop :=
  ∀ U, IsLipschitzDomain U → U.Nonempty → ∃ l : ℝ, 0 < l ∧ IsFirstEigenvalue U l ∧
    ∀ η ∈ Ioc 0 η₀,
      (∀ ω, ∀ R : ℝ, 0 < R →
        UniquelySolvable U 1 (fun x => (η * R) • b ω (R • x)) 0 (fun x => x 0)) ∧
      ∀ᵐ ω ∂P, ∀ u : ℝ → Plane → ℝ,
        (∀ R : ℝ, 0 < R →
          SolvesDirichlet U 1 (fun x => (η * R) • b ω (R • x)) 0 (fun x => x 0) (u R)) →
        limsup (fun R : ℝ => ENNReal.ofReal √(Real.log R / Real.log (Real.log R)) *
          eLpNorm (fun x => u R x - x 0) 2 (volume.restrict U)) atTop =
          ENNReal.ofReal (√(8 * Real.pi) / l)

/-- **Theorem C** (`t.C`, §1.4), with `η₀` as in Theorem A. -/
def TheoremC.Stmt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q : ℝ), IsRandomDrift P b Q →
    ∃ η₀ C₀ : ℝ, 0 < η₀ ∧ ∃ (ahom : ℝ → ℝ) (X : ℝ → Ω → ℝ≥0∞), HomogenizesAbove P b η₀ C₀ ahom X ∧
      SharpRate P b η₀

end PlanarDrift
