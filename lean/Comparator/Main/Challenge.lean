module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.Covariance

/-!
# A diffusion in a small random drift in two dimensions: Theorems A, B and C

*Quantitative homogenization of a diffusion in a small random drift in two dimensions*
(`paper/drift-2d.tex`).

* **Theorem A**, homogenization of the Dirichlet problem almost surely, at all scales above a random length (§1.2): `TheoremA`, copied from `PlanarDrift.TheoremA.Stmt`.
* **The estimate (1.3)**, homogenization of the Dirichlet problem at one scale (§1.2): `SingleScale`, copied from `PlanarDrift.SingleScale.Stmt`.
* **Theorem B**, the running diffusivity and strength (§1.4): `TheoremB`, copied from `PlanarDrift.TheoremB.Stmt`.
* **Theorem C**, the sharp rate (§1.4): `TheoremC`, copied from `PlanarDrift.TheoremC.Stmt`.
* **All of them together**, with one `η₀` and one `ā(η)`: `MainTheorems`, copied from `PlanarDrift.MainTheorems.Stmt`.
* **The constants depend only on the law of the drift** (§1.2, §1.4): `MainConstantsOfLaw`, copied from `PlanarDrift.MainConstantsOfLaw`.

This file defines the random drift `b` with its assumptions (P1)–(P4), Sobolev functions on the plane and the Dirichlet problem, the diffusion with generator
`Δ - η b·∇`, the running diffusivity `ā_r` and strength `Q_r` of the drift, and the coupling `g_r`.
Every definition is copied word for word from the library, with its docstring; declarations that the theorems do not use are left out. Only the proof of
`Drift.toLp_injective` is written differently: a pattern match in it would give a helper whose name contains the name of the file. The module is named above each part. The
sign § in a comment refers to a subsection of the paper. The last theorem states the results; its proof is in `Solution.lean`.

Notes.
* Integrals and covariances are numbers in Lean even where they do not converge. `IsRunningStrength` asserts that its integral converges absolutely, and the
  running diffusivity is an integral of a nonnegative function with values in `[0, ∞]`.
* The bound `|b| ≤ 1` holds at every point: this fixes the representative of the field, whose values enter the equation of the particle. Equality in law and
  independence refer to the integrals of `b` over bounded Borel sets.
* The diffusion is the solution of the martingale problem on continuous paths. Theorem B asserts that it exists and is unique for every realization and every
  starting point.
* The first eigenvalue of Theorem C is the smallest eigenvalue of `-Δ` with zero boundary values; its existence is part of the theorem. Limits superior are taken
  in `[0, ∞]`.
* In Theorems A, B and C the constants are chosen after the probability space and the random drift, and before the realization, the scale and the data. The last
  statement, `MainConstantsOfLaw`, chooses them after the law of the drift and before the probability space and the drift; there the random length is one function
  of the drift. The law is a measure on the space of drifts, the classes of fields with `|b| ≤ 1` almost everywhere, with the Borel sets of a weighted `L²` distance.
-/

@[expose] public section

namespace PlanarDriftComparator.Main

/-! ## The plane

Copied from `PlanarDrift.Defs.Basic`. -/

section

/-- The plane with the Euclidean norm. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The open square with centre `z` and side `l`, sides parallel to the axes. -/
def openSquare (z : Plane) (l : ℝ) : Set Plane := {x | ∀ i, |x i - z i| < l / 2}

/-- The half-open unit square `[0,1)²`. -/
def unitCell : Set Plane := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

/-- The point of `ℤ²` with the given coordinates. -/
noncomputable def latticePoint (z : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun i => (z i : ℝ)

end

/-! ## The coupling

Copied from `PlanarDrift.Defs.Coupling`. -/

section

/-- The coupling `g_r = (g₀⁻¹ + log r)⁻¹` of (1.7), §1.4, for `r ≥ 1`. -/
noncomputable def idealCoupling (g₀ r : ℝ) : ℝ := (g₀⁻¹ + Real.log r)⁻¹

end

/-! ## The random drift

Copied from `PlanarDrift.Defs.Drift`. -/

section

open MeasureTheory ProbabilityTheory Set

/-- The bounded Borel subsets of `U`. -/
abbrev BoundedBorel (U : Set Plane) : Type :=
  {E : Set Plane // MeasurableSet E ∧ Bornology.IsBounded E ∧ E ⊆ U}

/-- The restriction of a field to `U`, given by its integrals over the bounded Borel subsets. -/
noncomputable def restrictField (U : Set Plane) (β : Plane → Plane) : BoundedBorel U → Plane :=
  fun E => ∫ x in E.1, β x

/-- The σ-algebra generated by the restriction of the random field `b` to `U`. -/
@[reducible] noncomputable def fieldSigma {Ω : Type*} (b : Ω → Plane → Plane) (U : Set Plane) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => restrictField U (b ω)) inferInstance

/-- Two random fields have the same law. (The maps are measurable if the fields are jointly
measurable and bounded.) -/
def SameLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (b b' : Ω → Plane → Plane) : Prop :=
  P.map (fun ω => restrictField univ (b ω)) = P.map (fun ω => restrictField univ (b' ω))

/-- The matrix `∫_{ℝ²} ∫_{[0,1)²} cov[f(y), f(y+z)] dy dz` of (1.1) and (1.10), §1.1, §1.4. -/
noncomputable def covIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → Plane → Plane) (i j : Fin 2) : ℝ :=
  ∫ z, ∫ y in unitCell, cov[fun ω => f ω y i, fun ω => f ω (y + z) j; P]

/-- The integral in `covIntegral` converges absolutely. -/
def CovIntegrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → Plane → Plane) : Prop :=
  ∀ i j : Fin 2, Integrable
    (fun q : Plane × Plane => cov[fun ω => f ω q.2 i, fun ω => f ω (q.2 + q.1) j; P])
    (volume.prod (volume.restrict unitCell))

/-- The assumptions on the drift, §1.1, with the constant `Q` of (P4). -/
structure IsRandomDrift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (b : Ω → Plane → Plane)
    (Q : ℝ) : Prop where
  /-- `b` is a random vector field. -/
  measurable : Measurable (Function.uncurry b)
  /-- `|b| ≤ 1`. -/
  bound : ∀ ω x, ‖b ω x‖ ≤ 1
  /-- (P1) Stationarity: `b(· + z)` has the law of `b` for every `z ∈ ℤ²`. -/
  stationary : ∀ z : Fin 2 → ℤ, SameLaw P (fun ω x => b ω (x + latticePoint z)) b
  /-- (P2) Finite range: the restrictions of `b` to two (open) sets at distance at least one are
  independent. The paper says it for any two sets, so this assumes less. -/
  independent : ∀ U V : Set Plane, IsOpen U → IsOpen V → (∀ x ∈ U, ∀ y ∈ V, 1 ≤ dist x y) →
    Indep (fieldSigma b U) (fieldSigma b V) P
  /-- (P3) Isotropy: `Oᵗ b(O ·)` has the law of `b` for every symmetry `O` of `(-1,1)²`. -/
  isotropic : ∀ O : Plane ≃ₗᵢ[ℝ] Plane, O '' openSquare 0 2 = openSquare 0 2 →
    SameLaw P (fun ω x => O.symm (b ω (O x))) b
  /-- (P4) The left side of (1.1) is `Q I`. -/
  covariance : ∀ i j, covIntegral P b i j = if i = j then Q else 0
  /-- (P4) Nondegeneracy. -/
  nondegenerate : 0 < Q

end

/-! ## Sobolev functions and the Dirichlet problem

Copied from `PlanarDrift.Defs.Sobolev`. -/

section

open MeasureTheory Filter Topology
open scoped Gradient RealInnerProductSpace ENNReal

/-- Bounded Lipschitz domains: near each boundary point and in suitable orthonormal coordinates, `U`
is the set above the graph of a Lipschitz function. Connectedness is not required, so
that Theorem A covers more sets than in the paper. -/
structure IsLipschitzDomain (U : Set Plane) : Prop where
  isOpen : IsOpen U
  isBounded : Bornology.IsBounded U
  graph : ∀ x ∈ frontier U, ∃ (O : Plane ≃ₗᵢ[ℝ] Plane) (l : ℝ) (L : NNReal) (γ : ℝ → ℝ),
    0 < l ∧ LipschitzWith L γ ∧ ∀ y, dist y x < l → (y ∈ U ↔ γ (O (y - x) 0) < O (y - x) 1)

/-- Smooth test functions with compact support in `U`. -/
structure IsTest (U : Set Plane) (φ : Plane → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ U

/-- `u ∈ H¹(U)` with the gradient `p`. -/
structure IsH1 (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane) : Prop where
  memLp : MemLp u 2 (volume.restrict U)
  gradMemLp : MemLp p 2 (volume.restrict U)
  weakGrad : ∀ φ, IsTest U φ → ∀ i : Fin 2,
    ∫ x in U, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x in U, p x i * φ x

/-- `u ∈ H¹₀(U)` with the gradient `p`: a limit in `H¹(U)` of test functions. -/
structure IsH10 (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane) : Prop extends IsH1 U u p where
  approx : ∃ φ : ℕ → Plane → ℝ, (∀ n, IsTest U (φ n)) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 (volume.restrict U)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x - p x) 2 (volume.restrict U)) atTop (𝓝 0)

/-- `h ∈ H²(U)` with the gradient `p` and the second derivatives `H i = ∇ pᵢ`. -/
structure IsH2 (U : Set Plane) (h : Plane → ℝ) (p : Plane → Plane) (H : Fin 2 → Plane → Plane) :
    Prop where
  isH1 : IsH1 U h p
  grad : ∀ i, IsH1 U (fun x => p x i) (H i)

/-- The norm of `H¹(U)`, for a function `f` with the gradient `p`. -/
noncomputable def h1Norm (U : Set Plane) (f : Plane → ℝ) (p : Plane → Plane) : ℝ≥0∞ :=
  eLpNorm f 2 (volume.restrict U) + eLpNorm p 2 (volume.restrict U)

/-- The norm of `H²(U)`, for a function `h` with the gradient `p` and second derivatives `H`. -/
noncomputable def h2Norm (U : Set Plane) (h : Plane → ℝ) (p : Plane → Plane)
    (H : Fin 2 → Plane → Plane) : ℝ≥0∞ :=
  h1Norm U h p + ∑ i, eLpNorm (H i) 2 (volume.restrict U)

/-- `u ∈ H¹(U)` is the weak solution of `-σ Δu + β·∇u = f` in `U` with `u = h` on `∂U`, that is,
`u - h ∈ H¹₀(U)`. -/
def SolvesDirichlet (U : Set Plane) (σ : ℝ) (β : Plane → Plane) (f h u : Plane → ℝ) : Prop :=
  ∃ p q : Plane → Plane, IsH1 U u p ∧ IsH10 U (fun x => u x - h x) q ∧ ∀ φ, IsTest U φ →
    σ * (∫ x in U, ⟪p x, ∇ φ x⟫) + ∫ x in U, ⟪β x, p x⟫ * φ x = ∫ x in U, f x * φ x

/-- The Dirichlet problem has exactly one solution, up to null sets. -/
def UniquelySolvable (U : Set Plane) (σ : ℝ) (β : Plane → Plane) (f h : Plane → ℝ) : Prop :=
  ∃ u, SolvesDirichlet U σ β f h u ∧
    ∀ v, SolvesDirichlet U σ β f h v → v =ᵐ[volume.restrict U] u

end

/-! ## The particle

Copied from `PlanarDrift.Defs.Particle`. -/

section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal Gradient RealInnerProductSpace Laplacian

/-- Continuous paths `[0,∞) → ℝ²` with the compact-open topology and its Borel σ-algebra, which is
the one generated by the evaluations. -/
abbrev Path : Type := C(ℝ≥0, Plane)

/-- The σ-algebra of the path up to time `s`. -/
noncomputable def pathFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Path) :=
  Filtration.natural (fun t (ω : Path) => ω t)
    (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)

/-- `-𝓛 φ = Δφ - η β·∇φ`. -/
noncomputable def generator (η : ℝ) (β : Plane → Plane) (φ : Plane → ℝ) (x : Plane) : ℝ :=
  Δ φ x - η * ⟪β x, ∇ φ x⟫

/-- `Px` is the law `𝐏^x` of the diffusion `dX = -η β(X) dt + √2 dW` with `X₀ = x`: the solution of
the martingale problem of Stroock and Varadhan for the generator `-𝓛`. -/
structure IsParticle (η : ℝ) (β : Plane → Plane) (x : Plane) (Px : Measure Path) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure Px
  start : ∀ᵐ ω ∂Px, ω 0 = x
  martingale : ∀ φ, IsTest univ φ → Martingale
    (fun (t : ℝ≥0) (ω : Path) => φ (ω t) - ∫ s in (0 : ℝ)..t, generator η β φ (ω s.toNNReal))
    pathFiltration Px

/-- The joint law of the path `X` and of the time `T_r`, an exponential random variable with mean
`r²` which is independent of `X`, §1.4. -/
noncomputable def pathTimeLaw (Px : Measure Path) (r : ℝ) : Measure (Path × ℝ) :=
  Px.prod (expMeasure (r ^ 2)⁻¹)

/-- The position `X_T`. -/
def position (q : Path × ℝ) : Plane := q.1 q.2.toNNReal

/-- `𝐄^x[f(X_{T_r})]`, the value of `𝖯_r f` at `x`, (1.8), §1.4. -/
noncomputable def timeAverage (Px : Measure Path) (r : ℝ) (f : Plane → Plane) : Plane :=
  ∫ q, f (position q) ∂(pathTimeLaw Px r)

end

/-! ## The theorems

Copied from `PlanarDrift.Statements.Main`. -/

section

open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal Gradient RealInnerProductSpace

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
def SingleScale : Prop :=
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
def TheoremA : Prop :=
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
def TheoremB : Prop :=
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
def TheoremC : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q : ℝ), IsRandomDrift P b Q →
    ∃ η₀ C₀ : ℝ, 0 < η₀ ∧ ∃ (ahom : ℝ → ℝ) (X : ℝ → Ω → ℝ≥0∞), HomogenizesAbove P b η₀ C₀ ahom X ∧
      SharpRate P b η₀

end

/-! ## All theorems together

Copied from `PlanarDrift.Statements.MainTheorems`. -/

section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

universe u

/-- **Theorems A, B and C and the estimate (1.3) together**, with one `η₀` and one number `ahom η`
for each `η`: "with `ahom` as in Theorem A" (§1.4), "the solutions `u_R` of Theorem A" (§1.4). -/
def MainTheorems : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane) (Q : ℝ), IsRandomDrift P b Q →
    ∃ η₀ C₀ C : ℝ, 0 < η₀ ∧ ∃ (ahom : ℝ → ℝ) (X : ℝ → Ω → ℝ≥0∞),
      HomogenizesAbove P b η₀ C₀ ahom X ∧ HomogenizesTo P b η₀ ahom ∧
      (∀ η ∈ Ioc 0 η₀, FlowsTo P b Q η C (ahom η)) ∧ SharpRate P b η₀

end

/-! ## The space of drifts, and the law of a drift

Copied from `PlanarDrift.Defs.Space`. -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-- The finite measure `(1+|x|)⁻³ dx`. The weight is polynomial, so that shifts are bounded. -/
noncomputable def driftWeight : Measure Plane :=
  volume.withDensity fun x => ENNReal.ofReal ((1 + ‖x‖) ^ (-3 : ℝ))

instance : IsFiniteMeasure driftWeight :=
  isFiniteMeasure_withDensity_ofReal (integrable_one_add_norm (E := Plane) (μ := volume) (r := 3)
    (by rw [finrank_euclideanSpace_fin]; norm_num)).2

theorem ae_driftWeight : ae driftWeight = ae volume := by
  have h : Measurable fun x : Plane => ENNReal.ofReal ((1 + ‖x‖) ^ (-3 : ℝ)) := by fun_prop
  refine le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (withDensity_absolutelyContinuous' h.aemeasurable (.of_forall fun x => ?_)).ae_le
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

/-- The space `𝔅` of drifts: classes of fields with `|b| ≤ 1` almost everywhere, with the distance
of `L²((1+|x|)⁻³ dx)`. -/
structure Drift where
  /-- The class of the field. -/
  toLp : Lp Plane 2 driftWeight
  /-- `|b| ≤ 1` almost everywhere. -/
  ae_norm_le : ∀ᵐ x, ‖toLp x‖ ≤ 1

namespace Drift

theorem toLp_injective : Function.Injective toLp := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  congr

noncomputable instance : MetricSpace Drift := MetricSpace.induced toLp toLp_injective inferInstance

/-- The Borel σ-algebra. -/
noncomputable instance : MeasurableSpace Drift := borel Drift

noncomputable instance : Zero Drift where
  zero :=
    { toLp := 0
      ae_norm_le := by
        have h := Lp.coeFn_zero Plane 2 driftWeight
        rw [EventuallyEq, ae_driftWeight] at h
        exact h.mono fun x hx => by rw [hx]; simp }

theorem memLp_of_bound {f : Plane → Plane} (hf : AEStronglyMeasurable f volume)
    (h : ∀ᵐ x, ‖f x‖ ≤ 1) : MemLp f 2 driftWeight := by
  refine MemLp.of_bound (hf.mono_ac (withDensity_absolutelyContinuous _ _)) 1 ?_
  rwa [ae_driftWeight]

open Classical in
/-- The class of a field `f` which is measurable and bounded by one (zero for all other `f`). -/
noncomputable def ofField (f : Plane → Plane) : Drift :=
  if h : AEStronglyMeasurable f volume ∧ ∀ᵐ x, ‖f x‖ ≤ 1 then
    { toLp := (memLp_of_bound h.1 h.2).toLp f
      ae_norm_le := by
        have h1 := (memLp_of_bound h.1 h.2).coeFn_toLp
        rw [EventuallyEq, ae_driftWeight] at h1
        filter_upwards [h1, h.2] with x hx hx2
        rwa [hx] }
  else 0

end Drift

/-- The law on the space of drifts of a random drift `b` on a probability space `Ω`. -/
noncomputable def driftLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Ω → Plane → Plane) : Measure Drift :=
  P.map fun ω => Drift.ofField (b ω)

end

/-! ## The estimate (1.3) with its constant written out

Copied from `PlanarDrift.Proofs.Corollary.ConstantsOfLaw`. -/

section

open MeasureTheory Set

universe u

/-- `HomogenizesTo` with the constant `C U ε` written out. -/
def HomogenizesWith {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (b : Ω → Plane → Plane)
    (η₀ : ℝ) (ahom : ℝ → ℝ) (C : Set Plane → ℝ → ℝ) : Prop :=
  (∀ η ∈ Ioc 0 η₀, ahom η ∈ Icc (3 / 4) (4 / 3)) ∧
  ∀ U, IsLipschitzDomain U → ∀ ε : ℝ, 0 < ε → ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, 2 ≤ R →
    (∀ ω f Df h Dh D2h, IsH1 U f Df → IsH2 U h Dh D2h →
      UniquelySolvable U 1 (fun x => (η * R) • b ω (R • x)) f h ∧
      UniquelySolvable U (ahom η) 0 f h) ∧
    ∃ G : Set Ω, MeasurableSet[fieldSigma b univ] G ∧ ENNReal.ofReal (1 - ε) ≤ P G ∧
      ∀ ω ∈ G, ∀ f Df h Dh D2h, IsH1 U f Df → IsH2 U h Dh D2h → ∀ uR ubar,
        SolvesDirichlet U 1 (fun x => (η * R) • b ω (R • x)) f h uR →
        SolvesDirichlet U (ahom η) 0 f h ubar →
        eLpNorm (fun x => uR x - ubar x) 2 (volume.restrict U) ≤
          ENNReal.ofReal (C U ε * Real.log R ^ (-(1 / 2) : ℝ)) *
            (h1Norm U f Df + h2Norm U h Dh D2h)

end

/-! ## The constants depend only on the law

Copied from `PlanarDrift.Proofs.Corollary.MainConstantsOfLaw`. -/

section

open MeasureTheory Filter Set Topology
open scoped ENNReal Gradient

universe u

/-- `HomogenizesAbove` (Theorem A, §1.2) with the constant `C U` written out. -/
def HomogenizesAboveWith {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (b : Ω → Plane → Plane)
    (η₀ C₀ : ℝ) (ahom : ℝ → ℝ) (X : ℝ → Ω → ℝ≥0∞) (C : Set Plane → ℝ) : Prop :=
  (∀ η ∈ Ioc 0 η₀, ahom η ∈ Icc (3 / 4) (4 / 3) ∧
    Measurable[fieldSigma b univ] (X η) ∧ (∀ ω, 4 ≤ X η ω) ∧
    ∀ R : ℝ, 4 ≤ R → P {ω | ENNReal.ofReal R < X η ω} ≤ ENNReal.ofReal (C₀ / Real.log R ^ 100)) ∧
  ∀ U, IsLipschitzDomain U → ∀ η ∈ Ioc 0 η₀, ∀ ω, ∀ R : ℝ, X η ω ≤ ENNReal.ofReal R →
    ∀ f Df h Dh D2h, IsH1 U f Df → IsH2 U h Dh D2h →
      UniquelySolvable U 1 (fun x => (η * R) • b ω (R • x)) f h ∧
      UniquelySolvable U (ahom η) 0 f h ∧
      ∀ uR ubar, SolvesDirichlet U 1 (fun x => (η * R) • b ω (R • x)) f h uR →
        SolvesDirichlet U (ahom η) 0 f h ubar →
        eLpNorm (fun x => uR x - ubar x) 2 (volume.restrict U) ≤
          ENNReal.ofReal (C U * √(Real.log (Real.log R) / Real.log R)) *
            (h1Norm U f Df + h2Norm U h Dh D2h)

/-- Theorems A, B, C and the estimate (1.3) with one `η₀`, one `ahom`, one random length and
constants which depend only on `Q` and the law `μ` of the drift (§1.2, §1.4).
The random length on the probability space is `ω ↦ X η [b ω]`. -/
def MainConstantsOfLaw : Prop :=
  ∀ (μ : Measure Drift) (Q : ℝ), ∃ η₀ C₀ : ℝ, 0 < η₀ ∧ ∃ (ahom : ℝ → ℝ) (X : ℝ → Drift → ℝ≥0∞)
    (C : Set Plane → ℝ) (C' : Set Plane → ℝ → ℝ) (C'' : ℝ),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Plane → Plane), IsRandomDrift P b Q → driftLaw P b = μ →
    HomogenizesAboveWith P b η₀ C₀ ahom (fun η ω => X η (Drift.ofField (b ω))) C ∧
    HomogenizesWith P b η₀ ahom C' ∧
    (∀ η ∈ Ioc 0 η₀, FlowsTo P b Q η C'' (ahom η)) ∧ SharpRate P b η₀

end

/-- Theorem A, the estimate (1.3), Theorems B and C, all of them together, and with constants which
depend only on the law of the drift. -/
theorem main : TheoremA ∧ SingleScale ∧ TheoremB ∧ TheoremC ∧ MainTheorems ∧ MainConstantsOfLaw :=
  sorry

end PlanarDriftComparator.Main
