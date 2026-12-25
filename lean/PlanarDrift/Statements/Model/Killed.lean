module

public import PlanarDrift.Statements.Model.Resolvent

/-! The resolvents in open sets with zero boundary values (`x.model.killed`, `u.model.killed.*`;
§5.2, §7.1, §8.3, §9.1, §10.1, §11.4).

The sets are open, and `θ > 0`, or `θ ≥ 0` and the set is bounded. The amplitude `η` is any real
number; for `η = 0` these are the resolvents of the Laplacian. No regularity of the boundary is
used, so boundary values are meant in the sense of `H¹₀(U)`.

`killedSol U η b θ f` is `(θ+𝓛)⁻¹f`, and `killedAdjoint U η b θ f` is `(θ+𝓛*)⁻¹f`, for `f ∈ L²(U)`.
The first is the integral over the second variable of the kernel `killedDensity`, the other over the
first variable; so the duality `∫_U g (θ+𝓛)⁻¹f = ∫_U f (θ+𝓛*)⁻¹g` is Tonelli's theorem, with
`Killed.Kernel`. The probability `w_U(x)` of leaving `U` before the time `T_r` is
`exitProb U η b r x` (design D2). The maximum principles in bounded open sets are
`Good.MaxPrinciple` and `Good.Comparison`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### Existence and uniqueness -/

/-- `u.model.killed.exist` for `𝓛`, §7.1, §8.3 (Theorems 8.1 and 8.3 of Gilbarg and Trudinger):
for `f ∈ L²(U)` the function `killedSol U η b θ f` is in `H¹₀(U)` and solves `(θ+𝓛)u = f`, it is the
only such function, it is continuous in `U`, and it is zero outside. The integrals converge for
every `x`.

Proof: `∫ f(y) observedDensity … x y dy` solves
`(θ + m 1_{Kᶜ} + 𝓛)u = f` in the plane. For `f ≥ 0` it decreases in `m`; the energy bounds
`m ∫_{Kᶜ} u²`, so the limit is in `H¹`, vanishes outside `K ⊂ U` and is in `H¹₀(U)`
(`Bg.H10OfCompact`, and a cutoff if `U` is not bounded). It solves the equation inside `K`, where
`Bg.DriftHolder` gives convergence at every point. In `K` the limits increase. Uniqueness:
`Good.MaxPrinciple`, and `Resolvent.Unique` for the extension of `|u|` if `U` is not bounded. -/
def Killed.Solves.Stmt : Prop :=
  ∀ (U : Set Plane) (η θ : ℝ) (b : Plane → Plane), IsOpen U →
    0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U) → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ∀ f : Plane → ℝ, MemLp f 2 (volume.restrict U) →
      (∀ x, Integrable f (killedGreen U η b θ x)) ∧ (∀ x ∉ U, killedSol U η b θ f x = 0) ∧
      ContinuousOn (killedSol U η b θ f) U ∧
      ∃ p, IsH10 U (killedSol U η b θ f) p ∧ IsWeakDriftSol U η b θ f (killedSol U η b θ f) p ∧
        ∀ u' p', IsH10 U u' p' → IsWeakDriftSol U η b θ f u' p' →
          u' =ᵐ[volume.restrict U] killedSol U η b θ f

/-- `u.model.killed.exist` for `𝓛*`: the same for `killedAdjoint U η b θ f`, which is `𝖦*f` of §10.1
and §10.1 for `θ = 0`. It holds at every point `y`, since the kernel is given at every pair of
points. Proof: as for `Killed.Solves`, with the kernel integrated over the first variable; or by
duality from there, up to null sets, and then `Bg.DriftHolder`. -/
def Killed.Adjoint.Stmt : Prop :=
  ∀ (U : Set Plane) (η θ : ℝ) (b : Plane → Plane), IsOpen U →
    0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U) → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ∀ f : Plane → ℝ, MemLp f 2 (volume.restrict U) →
      (∀ y, Integrable fun x => (killedDensity U η b θ x y).toReal * f x) ∧
      (∀ y ∉ U, killedAdjoint U η b θ f y = 0) ∧ ContinuousOn (killedAdjoint U η b θ f) U ∧
      ∃ p, IsH10 U (killedAdjoint U η b θ f) p ∧
        IsWeakAdjointSol U η b θ f (killedAdjoint U η b θ f) p ∧
        ∀ w' p', IsH10 U w' p' → IsWeakAdjointSol U η b θ f w' p' →
          w' =ᵐ[volume.restrict U] killedAdjoint U η b θ f

/-- `u.model.killed.exist`, bounds which are uniform in the drift, for a set in a disk of radius `D`
with `|η| D ≤ A`. The kernel is at most the one without a drift; it is measurable, and zero outside
`U × U`. So `(θ+𝓛)⁻¹` and `(θ+𝓛*)⁻¹` map `L²(U)` into `L^∞` and into `H¹₀(U)`. Proof: compare with
the disk of radius `2D` and `θ = 0`. There the mass is at most `CD²` by an explicit supersolution,
and `Resolvent.Kernel` at the length `D` gives the pointwise bound with the resolvent equation. -/
def Killed.Kernel.Stmt : Prop :=
  ∀ A : ℝ, ∃ C : ℝ, ∀ (U : Set Plane) (z : Plane) (D η θ : ℝ) (b : Plane → Plane), IsOpen U →
    U ⊆ Metric.ball z D → 0 < D → |η| * D ≤ A → 0 ≤ θ → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    Measurable (Function.uncurry (killedDensity U η b θ)) ∧
    (∀ᵐ q : Plane × Plane, q ∉ U ×ˢ U → killedDensity U η b θ q.1 q.2 = 0) ∧
    (∀ x y, x ≠ y →
      killedDensity U η b θ x y ≤ ENNReal.ofReal (C * (1 + Real.posLog (D / ‖x - y‖)))) ∧
    ∀ f : Plane → ℝ, MemLp f 2 (volume.restrict U) →
      ∀ u, u = killedSol U η b θ f ∨ u = killedAdjoint U η b θ f →
        (∀ x, ENNReal.ofReal |u x| ≤ ENNReal.ofReal (C * D) * eLpNorm f 2 (volume.restrict U)) ∧
        ∀ p, IsH10 U u p → eLpNorm p 2 (volume.restrict U) ≤
          ENNReal.ofReal (C * D) * eLpNorm f 2 (volume.restrict U)

/-- `u` with the gradient `p` solves `-∇·(∇u + α u b) + β b·∇u + θu = f + ∇·g` in `U`, and
`u - h ∈ H¹₀(U)`, where `h` has the gradient `Dh`. The case `(α, β) = (0, η)` is `(θ+𝓛)u = f + ∇·g`,
the case `(η, 0)` is `(θ+𝓛*)u = f + ∇·g`. -/
structure IsDataSol (U : Set Plane) (α β θ : ℝ) (b : Plane → Plane) (f : Plane → ℝ)
    (g : Plane → Plane) (h : Plane → ℝ) (Dh : Plane → Plane) (u : Plane → ℝ) (p : Plane → Plane) :
    Prop where
  isH1 : IsH1 U u p
  boundary : IsH10 U (fun x => u x - h x) (fun x => p x - Dh x)
  eqn : ∀ φ, IsTest U φ →
    ∫ x in U, (⟪p x + (α * u x) • b x, ∇ φ x⟫ + (β * ⟪b x, p x⟫ + θ * u x) * φ x) =
      ∫ x in U, (f x * φ x - ⟪g x, ∇ φ x⟫)

/-- `u.model.killed.exist` and `u.model.cont` for the Dirichlet problem in a bounded open set with
general data: boundary values `h ∈ H¹(U)` and a right side `f + ∇·g`, `f, g ∈ L²(U)`, for `𝓛` and
for `𝓛*` (§1.2, §4.6, §8.3, §10.3). There is exactly one solution, with a bound which is
uniform in the drift, and it is continuous in the drift in the norm of `H¹(U)`: for fixed data, if
`bₙ → b` almost everywhere in `U`, then `uₙ → u`. With `h ∈ H²(U)` it gives the clause on unique
solutions of Theorem A.

Proof: solve with a large mass `θ + M` (`Bg.LaxMilgram`) and correct by `Killed.Solves` or
`Killed.Adjoint` with the right side `Mu`, which is in `L²`; the bound is that of `Killed.Kernel`.
Uniqueness: the maximum principles. For the continuity, `uₙ - u` solves the problem for `bₙ` with
zero boundary values and the right side `α ∇·(u (bₙ - b)) - β (bₙ - b)·∇u`, which tends to zero in
`L²` by dominated convergence; so the uniform bound suffices, and no compactness is needed. -/
def Killed.Data.Stmt : Prop :=
  ∀ (U : Set Plane) (α β θ : ℝ), IsOpen U → Bornology.IsBounded U → 0 ≤ θ → α = 0 ∨ β = 0 →
    (∃ C : ℝ, ∀ b : Plane → Plane, Measurable b → (∀ x, ‖b x‖ ≤ 1) →
      ∀ (f : Plane → ℝ) (g : Plane → Plane) (h : Plane → ℝ) (Dh : Plane → Plane),
      MemLp f 2 (volume.restrict U) → MemLp g 2 (volume.restrict U) → IsH1 U h Dh →
      ∃ u p, IsDataSol U α β θ b f g h Dh u p ∧
        eLpNorm u 2 (volume.restrict U) + eLpNorm p 2 (volume.restrict U) ≤ ENNReal.ofReal C *
          (eLpNorm f 2 (volume.restrict U) + eLpNorm g 2 (volume.restrict U) + h1Norm U h Dh) ∧
        ∀ u' p', IsDataSol U α β θ b f g h Dh u' p' →
          u' =ᵐ[volume.restrict U] u ∧ p' =ᵐ[volume.restrict U] p) ∧
    ∀ (bs : ℕ → Plane → Plane) (b : Plane → Plane), (∀ n, Measurable (bs n) ∧ ∀ x, ‖bs n x‖ ≤ 1) →
      Measurable b → (∀ x, ‖b x‖ ≤ 1) →
      (∀ᵐ x ∂volume.restrict U, Filter.Tendsto (fun n => bs n x) Filter.atTop (nhds (b x))) →
      ∀ (f : Plane → ℝ) (g : Plane → Plane) (h : Plane → ℝ) (Dh : Plane → Plane),
      MemLp f 2 (volume.restrict U) → MemLp g 2 (volume.restrict U) → IsH1 U h Dh →
      ∀ (us : ℕ → Plane → ℝ) (ps : ℕ → Plane → Plane) (u : Plane → ℝ) (p : Plane → Plane),
      (∀ n, IsDataSol U α β θ (bs n) f g h Dh (us n) (ps n)) → IsDataSol U α β θ b f g h Dh u p →
      Filter.Tendsto (fun n => eLpNorm (fun x => us n x - u x) 2 (volume.restrict U) +
        eLpNorm (fun x => ps n x - p x) 2 (volume.restrict U)) Filter.atTop (nhds 0)

/-! ### Order, and the probability of leaving a set -/

/-- `u.model.killed.order`, §7.1, §9.1, §11.4. (i) For the plane one finds `P_r`.
(ii) `P_r^U ≤ P_r^V` as measures, for `U ⊆ V`, so `0 ≤ w_V ≤ w_U ≤ 1`. (iii) The difference
`P_r^V - P_r^U` is a positive measure of mass `w_U - w_V`, hence `|P_r^V f - P_r^U f| ≤ sup|f| w_U`;
with `V = ℝ²` this is the strong Markov property in the only form in which the paper needs it. For
unbounded `f` use (ii) and the inequality of Cauchy and Schwarz. (iv) `w_U < 1` in `U`, and
`w_U > 0` if `U` is bounded (§7.1).

(ii) is proved: `killedLaw_mono`, `killedLaw_le_resolventLaw`. For (i) the second series does not
depend on `m`. For (iv) the kernel is bounded below in small disks, and a particle leaves a disk. -/
def Killed.Order.Stmt : Prop :=
  ∀ (U V : Set Plane) (η r : ℝ) (b : Plane → Plane), IsOpen U → IsOpen V → U ⊆ V → 0 < r →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    (∀ x, killedLaw univ η b r x = resolventLaw η b r x) ∧
    (∀ x, killedLaw U η b r x ≤ killedLaw V η b r x ∧ 0 ≤ exitProb V η b r x ∧
      exitProb V η b r x ≤ exitProb U η b r x ∧ exitProb U η b r x ≤ 1) ∧
    (∀ (f : Plane → ℝ) (B : ℝ), AEStronglyMeasurable f volume → (∀ᵐ x, |f x| ≤ B) → ∀ x,
      |killedMean V η b r f x - killedMean U η b r f x| ≤ B * exitProb U η b r x) ∧
    (∀ x ∈ U, exitProb U η b r x < 1) ∧
    (Bornology.IsBounded U → ∀ x, 0 < exitProb U η b r x)

/-- `u.model.killed.order`: for `U ⊆ V`, also for `V = ℝ²`, the function `h = P_r^V f - P_r^U f` is
continuous in `U` and solves `(1+r²𝓛)h = 0` there, §7.1, §9.1, §11.4. With `f = 1` and
`V = ℝ²` it is `w_U`. In particular `P_r^V f` is locally in `H¹(V)`. The function `f` may be a
polynomial. Proof: both functions solve `(1+r²𝓛)u = f` in `U`, by `Killed.Solves` and
`Resolvent.Solves`; for the growth of `f` in unbounded sets use bounded truncations and
`killedLaw ≤ resolventLaw`. -/
def Killed.Difference.Stmt : Prop :=
  ∀ (U V : Set Plane) (η r : ℝ) (b : Plane → Plane), IsOpen U → IsOpen V → U ⊆ V → 0 < r →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ (f : Plane → ℝ) (B : ℝ) (n : ℕ),
    AEStronglyMeasurable f volume → (∀ᵐ x, |f x| ≤ B * (1 + ‖x‖) ^ n) →
    ContinuousOn (fun x => killedMean V η b r f x - killedMean U η b r f x) U ∧
    ∃ p, IsH1Loc U (fun x => killedMean V η b r f x - killedMean U η b r f x) p ∧
      IsWeakDriftSol U η b (r ^ 2)⁻¹ 0
        (fun x => killedMean V η b r f x - killedMean U η b r f x) p

/-- `u.model.killed.local`, first part: the resolvents in `U` depend on the drift in `U` only. So
quantities made of them are functions of `Drift.cut U b`, and `Drift.Independent` applies. Proof:
uniqueness and continuity, `Killed.Solves` and `Killed.Adjoint`; outside `U` the measure is zero. -/
def Killed.Local.Stmt : Prop :=
  ∀ (U : Set Plane) (η θ : ℝ) (b b' : Plane → Plane), IsOpen U →
    0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U) → Measurable b → (∀ x, ‖b x‖ ≤ 1) → Measurable b' →
    (∀ x, ‖b' x‖ ≤ 1) → (∀ᵐ x ∂volume.restrict U, b x = b' x) →
    (∀ x, killedGreen U η b θ x = killedGreen U η b' θ x) ∧
    ∀ f : Plane → ℝ, MemLp f 2 (volume.restrict U) →
      killedAdjoint U η b θ f = killedAdjoint U η b' θ f

/-- `u.model.killed.local`, second part, (5.9), §5.2: `w_U(x) ≤ C e^{-cd/r}` if
`B_d(x) ⊆ U`. The constants depend on a bound of `ηr`; this is not p.displacement. Proof: in
`B_d(x)` the function `w` is at most `C ∑ᵢ cosh(c(yᵢ-xᵢ)/r) / cosh(cd/(2r))`, a supersolution. -/
def Killed.Decay.Stmt : Prop :=
  ∀ A : ℝ, ∃ C c : ℝ, 0 < c ∧ ∀ (η r : ℝ) (b : Plane → Plane), 0 < r → |η| * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ (U : Set Plane) (x : Plane) (d : ℝ), IsOpen U →
      Metric.ball x d ⊆ U → exitProb U η b r x ≤ C * Real.exp (-(c * d / r))

/-- `u.model.res.sym` in open sets: the map `y ↦ z + S O y` as in `Resolvent.Affine`. In the first
two clauses the factor `S²` is the unit of time. Proof: change of variables in the series; the
exhausting sets `innerSet` change, but not the supremum, by monotonicity. -/
def Killed.Affine.Stmt : Prop :=
  ∀ (U : Set Plane) (η θ S : ℝ) (b b' : Plane → Plane) (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane),
    IsOpen U → 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U) → 0 < S → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    b' = (fun y => O.symm (b (z + S • O y))) →
    (∀ x, killedGreen U η b θ (z + S • O x) = ENNReal.ofReal (S ^ 2) •
      (killedGreen ((fun y => z + S • O y) ⁻¹' U) (S * η) b' (S ^ 2 * θ) x).map
        fun y => z + S • O y) ∧
    (∀ (f : Plane → ℝ) (y : Plane), MemLp f 2 (volume.restrict U) →
      killedAdjoint U η b θ f (z + S • O y) = S ^ 2 *
        killedAdjoint ((fun y => z + S • O y) ⁻¹' U) (S * η) b' (S ^ 2 * θ)
          (fun y => f (z + S • O y)) y) ∧
    ∀ r : ℝ, 0 < r → ∀ x, killedLaw U η b r (z + S • O x) =
      (killedLaw ((fun y => z + S • O y) ⁻¹' U) (S * η) b' (r / S) x).map fun y => z + S • O y

end PlanarDrift
