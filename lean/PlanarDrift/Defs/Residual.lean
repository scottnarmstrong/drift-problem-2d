module

public import PlanarDrift.Defs.Completion
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Basic

/-! Definitions of Section 11, §§11–11.5: test classes and seminorms (`x.CU.tests`,
`x.CU.seminorm`), the right side `𝐟_r` and the operator `𝓑` (`x.CU.f`), the comparison of two gauges
(`x.CU.quotient`, `x.CU.D`), the parameters of §11.4 (`x.CU.params`), the local residual and
the leading field (`x.CU.local`, `x.CU.omega`, `x.CU.fhat`), the weight `μ(t)` (`x.CU.weight`).

**Units.** A field in units of `S` with the origin at `z` is `rescale z S f = f (z + S ·)`; the
residual and the drift carry a factor `S` more (§6.1).

**Fields as functionals.** `𝐟_r` contains `∇ρ_r`, which is only in `L²_loc`. The paper uses `𝐟` only
through its integrals against smooth fields (§11.1), so here it is the functional `rhsPair` on test
fields, in which the derivative is on the test field. The leading field, a distribution in the paper
(§11.4), is a functional too.

**Seminorms** `[𝐡]_t` are bounds, `SeminormLE L t A`, and not suprema: no supremum is taken over an
uncountable class, and none has to be finite or measurable. The constant `ι` of Lemma 11.2 is `1/8`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-! ### Test functions -/

section Tests

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `φ ∈ 𝒯_l(x)`, §11.1: `φ ∈ C_c^∞(B_l(x))` and `l^j |∇^j φ| ≤ 1` for `j ≤ 10`, with values in `F =
ℝ` or the plane. `|∇^j φ|` is the norm of the multilinear map. The support is compact, being closed
and bounded. -/
structure IsTestAt (l : ℝ) (x : Plane) (φ : Plane → F) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  support : tsupport φ ⊆ Metric.ball x l
  bound : ∀ j ≤ 10, ∀ y, l ^ j * ‖iteratedFDeriv ℝ j φ y‖ ≤ 1

/-- `φ ∈ C_c^n(U)` and `l^j |∇^j φ| ≤ A` for `j ≤ n`. For `l = 1` it says that `‖φ‖_{C^n} ≤ A`; it
is used with `n = 1, 2` (Lemma 11.5, Lemma 11.7) and `n = 4` (§11.4). -/
structure IsCkTest (n : ℕ) (l : ℝ) (U : Set Plane) (A : ℝ) (φ : Plane → F) : Prop where
  contDiff : ContDiff ℝ n φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ U
  bound : ∀ j ≤ n, ∀ y, l ^ j * ‖iteratedFDeriv ℝ j φ y‖ ≤ A

end Tests

/-! ### The right side `𝐟_r` and the operator `𝓑` -/

/-- `∫ 𝐡·φ` for the distribution `𝐡 = H - ∇q`: `∫ (H·φ + q ∇·φ)`. It is read for bounded measurable
`H`, `q` and for fields `φ` of class `C¹` which are integrable with their derivatives. -/
noncomputable def pairing (H : Plane → Plane) (q : Plane → ℝ) (φ : Plane → Plane) : ℝ :=
  ∫ y, (⟪H y, φ y⟫ + q y * divergence φ y)

/-- The right side `𝐟_r = η ρ_r 𝐛 - (σ-1) ∇ρ_r` of §11.1, in units of `S` with the origin at `z`,
that is the field `S 𝐟_r(z + S ·)`, integrated against `φ`. The field `𝐟` of (11.3), §11.1, is the
case `z = 0`, `S = r`. -/
noncomputable def rhsPair (η : ℝ) (b : Plane → Plane) (r σ : ℝ) (z : Plane) (S : ℝ)
    (φ : Plane → Plane) : ℝ :=
  pairing (rescale z S fun y => (S * η * density η b r y) • b y)
    (rescale z S fun y => (σ - 1) * density η b r y) φ

/-- The operator `𝓑φ = φ - Δφ - (σ-1) ∇∇·φ` of §11.1, for a field `φ` of class `C²`. -/
noncomputable def resolventOp (σ : ℝ) (φ : Plane → Plane) (x : Plane) : Plane :=
  φ x - Δ φ x - (σ - 1) • ∇ (divergence φ) x

/-- `[𝐡]_t ≤ A` for the seminorm (11.4), §11.1, with `ι = 1/8`; `L φ` is the integral
of `𝐡·φ`. It implies `A ≥ 0`. -/
def SeminormLE (L : (Plane → Plane) → ℝ) (t A : ℝ) : Prop :=
  ∀ (x : Plane) (φ : Plane → Plane), IsTestAt t x φ → |L φ| ≤ A * Real.exp (‖x‖ / 8)

/-! ### Two gauges -/

/-- The quotient `χ` of the density at the length `r` of the drift `b` and the density at the length
`s` of the drift `d`, in units of `s` with the origin at `X`, §11.3. -/
noncomputable def densityQuotient (η : ℝ) (b d : Plane → Plane) (r s : ℝ) (X : Plane) : Plane → ℝ :=
  rescale X s fun y => density η b r y / density η d s y

/-- The integral of `φ` against the right side of (11.2), §11.1, `(χ-1) 𝐞 + (𝐚ᵗ-σ) ∇χ - σ
∇((χ-1)(ρ-1)) - J ∇((χ-1) k)`, where `p = ∇χ` and `𝐚ᵗ = ρ I + k J`. In the last two terms the
derivatives are on `φ`: `-∫ J∇w·φ = ∫ w curl φ`. -/
noncomputable def identityPair (ρ k : Plane → ℝ) (e : Plane → Plane) (σ : ℝ) (χ : Plane → ℝ)
    (p φ : Plane → Plane) : ℝ :=
  ∫ y, ((χ y - 1) * ⟪e y, φ y⟫ + ⟪flux ρ (-k) p y - σ • p y, φ y⟫ +
    σ * ((χ y - 1) * (ρ y - 1)) * divergence φ y + (χ y - 1) * k y * curl φ y)

/-- The setting of §11.3: the square with centre `X` and side `s ≥ 1`, `ā_s ∈ [1/2, 2]`, a
drift `d` for which `𝒢(□)` holds, a length `r ≥ s` and a drift `b` which is equal to `d` in the
halo. So `d` is a completion of the square for `b`. The case `r = s` is used at §11.4. -/
structure QuotientSetting (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane)
    (b d : Drift) : Prop where
  eta_pos : 0 < η
  one_le : 1 ≤ s
  le : s ≤ r
  odd : Odd N
  three_le : 3 ≤ N
  delta_pos : 0 < δ
  delta_le : δ ≤ 1
  diffusivity : runningDiffusivity μ η s ∈ Icc (1 / 2) 2
  completion : IsCompletion μ Q η P N δ s X b d

/-- The number `D` of §11.3 is at most `D`, for the square with centre `X` and side `s`. In
units of `s` with the origin at `X`, the functions in `𝒯_τ(y)`, `|y - x| ≤ Nτ`, are those in
`𝒯_1(y')`, `|y'| ≤ N`. -/
structure IsAverageBound (η : ℝ) (b : Plane → Plane) (r : ℝ) (N : ℕ) (s : ℝ) (X : Plane) (D : ℝ) :
    Prop where
  /-- The averages of `ρ_r - 1` near the square, at its scale. -/
  average : ∀ y : Plane, ‖y‖ ≤ N → ∀ φ : Plane → ℝ, IsTestAt 1 y φ →
    |∫ u, (rescale X s (density η b r) u - 1) * φ u| ≤ D
  /-- The second term, `e^{-N/16} (1 + ‖ρ_r‖)` with the normalized norm of `L⁴(N□)`. -/
  tail : ENNReal.ofReal (Real.exp (-(N / 16))) * (1 + avgNorm 4 X (N * s) (density η b r)) ≤
    ENNReal.ofReal D

/-- The hypotheses of Lemma 11.6, §11.3, apart from the smallness of `δ`: a square with a
completion `d` (and not "a locally good square", see `Defs/Completion.lean`), `N ≥ C P log g_s⁻¹`
with `C = 100`, and a bound for `D`. The paper also uses that `N/8` is large (§11.3: squares of side
`8` lie in the halo), which follows from `P ≥ P₀` and `η ≤ η₀`; here it is `24 ≤ N`. -/
structure ComparisonSetting (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s r : ℝ) (X : Plane)
    (b d : Drift) (D : ℝ) : Prop extends QuotientSetting μ Q η P N δ s r X b d where
  large : 24 ≤ N
  log_le : 100 * P * Real.log (coupling η Q s)⁻¹ ≤ N
  average : IsAverageBound η b r N s X D

/-! ### The parameters of §11.4 -/

/-- The data which are fixed from §11.4 to the end of the section: the law with its number `Q`, the
strength `η`, the constant `A` in `N` and `δ` (§11.4: "large, depending on the law"), `C_*`, `P` and
the length `r`. It has no hypotheses; these are in `Standing`. -/
structure Scales where
  μ : Measure Drift
  isProbabilityMeasure : IsProbabilityMeasure μ
  Q : ℝ
  η : ℝ
  A : ℝ
  Cst : ℝ
  P : ℝ
  r : ℝ

namespace Scales

attribute [instance] Scales.isProbabilityMeasure

variable (S : Scales)

/-- `g = g_r`. -/
noncomputable def g : ℝ := coupling S.η S.Q S.r

/-- `Λ = L (log g⁻¹)^k`, §11.4. The constant `L` depends on `P`, `C_*` and the law, and the power
`k` is universal: both are quantified in this way in the statements. -/
noncomputable def lam (k : ℕ) (L : ℝ) : ℝ := L * Real.log S.g⁻¹ ^ k

/-- `N`, an odd integer between `A P log g⁻¹` and `A P log g⁻¹ + 2`, §11.4. -/
noncomputable def N : ℕ := 2 * ⌈(S.A * S.P * Real.log S.g⁻¹ - 1) / 2⌉₊ + 1

/-- `δ = A C_* N² (P g)^{1/2} log g⁻¹`, §11.4. -/
noncomputable def δ : ℝ := S.A * S.Cst * S.N ^ 2 * √(S.P * S.g) * Real.log S.g⁻¹

/-- `r₀ = ⌊g^{1/10} r⌋`, §11.4. It is an integer, which matters for (P1). -/
noncomputable def r₀ : ℝ := ⌊S.g ^ (1 / 10 : ℝ) * S.r⌋₊

/-- `h = r₀ / r`, §11.4. -/
noncomputable def h : ℝ := S.r₀ / S.r

/-- `σ = ā_{r₀}`, §11.4. -/
noncomputable def σ : ℝ := runningDiffusivity S.μ S.η S.r₀

/-- `n = ⌈g^{-1/100}⌉`, the side of the blocks, §11.4. -/
noncomputable def n : ℕ := ⌈S.g ^ (-(1 / 100) : ℝ)⌉₊

/-- `M = A N²`, the bound for the number of bad squares, §11.5. -/
noncomputable def M : ℝ := S.A * S.N ^ 2

/-- The weight `μ(t) = t^{49/50} max(t, g^{P/8})^{1/50}`, §11.5. -/
noncomputable def weight (t : ℝ) : ℝ :=
  t ^ (49 / 50 : ℝ) * max t (S.g ^ (S.P / 8)) ^ (1 / 50 : ℝ)

/-- The numbers of §11.5 as powers of two: `K = 2^κ ∈ [M², 2M²)` and `τ_* = 2^{-m}` with `1 ≤ τ_* /
max(g^{P/4}, r⁻¹) < 2`. (`κ` and `m` exist and are unique.) -/
structure IsDyadic (κ m : ℕ) : Prop where
  le_K : S.M ^ 2 ≤ 2 ^ κ
  K_lt : 2 ^ κ < 2 * S.M ^ 2
  le_tau : max (S.g ^ (S.P / 4)) S.r⁻¹ ≤ (1 / 2 : ℝ) ^ m
  tau_lt : (1 / 2 : ℝ) ^ m < 2 * max (S.g ^ (S.P / 4)) S.r⁻¹

/-! ### The local residual and the leading field -/

/-- The integral of `𝐟·φ`, with `𝐟` of (11.3) in units of `r` and the origin at `0`. -/
noncomputable def rhs (b : Plane → Plane) (φ : Plane → Plane) : ℝ :=
  rhsPair S.η b S.r S.σ 0 S.r φ

/-- `ẽ = r₀ 𝐞_{r₀}(r₀ ·)`, §11.4. -/
noncomputable def trueField (b : Plane → Plane) : Plane → Plane :=
  rescale 0 S.r₀ (S.r₀ • residual S.η b S.r₀)

/-- The event `𝒢(□_z)` for the square `□_z` with centre `r₀ z` and side `r₀`, §11.4. -/
noncomputable def good (z : Fin 2 → ℤ) : Set Drift :=
  goodHalo S.μ S.Q S.η S.P S.N S.δ S.r₀ (S.r₀ • latticePoint z)

/-- The halo of `□_z`. -/
noncomputable def haloAt (z : Fin 2 → ℤ) : Set Plane := halo S.N S.r₀ (S.r₀ • latticePoint z)

/-- The local residual `ê_z(y) = 𝔼[1_{𝒢(□_z)} ẽ(y) | 𝐛|_{N□_z}]`, §11.4, at the realization
`b`. It is read for `y ∈ z + (-2,2)²`, where the integrand is bounded by `δ`. The null sets of the
paper's conditional expectations, which depend on `y`, do not occur: it is an integral against one
kernel. -/
noncomputable def localField (z : Fin 2 → ℤ) (b : Drift) (y : Plane) : Plane :=
  Drift.localMean S.μ (S.haloAt z) (S.good z) (fun d => S.trueField d y) b

/-- `∫ ê_z · 𝓑ψ`. -/
noncomputable def localInt (z : Fin 2 → ℤ) (ψ : Plane → Plane) (b : Drift) : ℝ :=
  ∫ y, ⟪S.localField z b y, resolventOp S.σ ψ y⟫

/-- `∫ ẽ · 𝓑ψ`. -/
noncomputable def trueInt (ψ : Plane → Plane) (b : Drift) : ℝ :=
  ∫ y, ⟪S.trueField b y, resolventOp S.σ ψ y⟫

/-- The integral `∫ f̂·φ` of the leading field (11.11), §11.4, with the partition of unity
`ω_z = ω(· - z)`. For a field `φ` with compact support the sum is finite. -/
noncomputable def leading (ω : Plane → ℝ) (b : Drift) (φ : Plane → Plane) : ℝ :=
  S.h * ∑ᶠ z : Fin 2 → ℤ, S.localInt z (fun y => ω (y - latticePoint z) • φ (S.h • y)) b

/-- `ξ̂_z = ∫ ê_z · 𝓑(ω_z p)`, §11.4, for a constant vector `p`. -/
noncomputable def localCell (ω : Plane → ℝ) (p : Plane) (z : Fin 2 → ℤ) : Drift → ℝ :=
  S.localInt z fun y => ω (y - latticePoint z) • p

/-- `ξ̃_z = ∫ ẽ · 𝓑(ω_z p)`, §11.4. -/
noncomputable def trueCell (ω : Plane → ℝ) (p : Plane) (z : Fin 2 → ℤ) : Drift → ℝ :=
  S.trueInt fun y => ω (y - latticePoint z) • p

/-- A square of `n²` points of `ℤ²`, §11.4. -/
noncomputable def block (a : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (a i) (a i + S.n)

/-! ### Bounds for one realization, §11.5 -/

/-- `[𝐟]_t ≤ a μ(t)` for every `t = 2^{-j} ≤ 1`, §11.5. -/
def AllScales (b : Drift) (a : ℝ) : Prop :=
  ∀ j : ℕ, SeminormLE (S.rhs b) ((1 / 2 : ℝ) ^ j) (a * S.weight ((1 / 2 : ℝ) ^ j))

/-- What the bound (a), `Y ≤ g^{-εP}`, gives (§11.5), with `ε = 1/1000`; `C` is a
constant of the law. The number `Y` itself is not needed. -/
structure CrudeBounds (C : ℝ) (b : Drift) : Prop where
  /-- (11.15), §11.5. -/
  rhs : ∀ (j : ℕ) (x : Plane) (φ : Plane → Plane), IsTestAt ((1 / 2 : ℝ) ^ j) x φ →
    |S.rhs b φ| ≤ C * S.g ^ (-(S.P / 1000)) * ((1 / 2 : ℝ) ^ j) ^ (1 - 1 / 1000 : ℝ) *
      Real.exp (‖x‖ / 16)
  /-- The norm of `ρ_r` in `L⁴` of the square with centre `r x` and side `l r`, §11.5. -/
  fourth : ∀ (x : Plane) (l : ℝ), 0 < l → l ≤ 1 →
    avgNorm 4 (S.r • x) (l * S.r) (density S.η b S.r) ≤
      ENNReal.ofReal (C * S.g ^ (-(S.P / 1000)) * l ^ (-(1 / 1000) : ℝ) * Real.exp (‖x‖ / 16))

/-- (b) and (c) of §11.5, with `K = 2^κ`, `τ_* = 2^{-m}`. In (b), "locally good" is replaced by
"with a completion", and in (c) the conditional law is carried by the drifts equal to `b` in the
halo: almost surely this is no change (`Residual.CompletionExists`), and it is what Steps 2 to 5
use. The sets which are counted are finite. -/
structure FewBad (κ m : ℕ) (b : Drift) : Prop where
  /-- (b): `t = 2^{-j} ∈ [K τ_*, g^{1/40}]`, `τ = t / K`, the point `x = (t/4) i ∈ B_{2N}`, and the
  squares with centre `r x'` and side `τ r` for `x' = (τ/4) i' ∈ B_{3t}(x)`. -/
  small : ∀ j : ℕ, j + κ ≤ m → (1 / 2 : ℝ) ^ j ≤ S.g ^ (1 / 40 : ℝ) → ∀ i : Fin 2 → ℤ,
    ‖((1 / 2 : ℝ) ^ j / 4) • latticePoint i‖ < 2 * S.N →
    ({i' : Fin 2 → ℤ | ‖((1 / 2 : ℝ) ^ (j + κ) / 4) • latticePoint i' -
          ((1 / 2 : ℝ) ^ j / 4) • latticePoint i‖ < 3 * (1 / 2 : ℝ) ^ j ∧
        ¬∃ d, IsCompletion S.μ S.Q S.η S.P S.N S.δ ((1 / 2 : ℝ) ^ (j + κ) * S.r)
          (S.r • ((1 / 2 : ℝ) ^ (j + κ) / 4) • latticePoint i') b d}.ncard : ℝ) ≤ S.M
  /-- (c): the squares `□_z` with `h z ∈ B_{2N}`. -/
  large : ({z : Fin 2 → ℤ | ‖S.h • latticePoint z‖ < 2 * S.N ∧
      ¬(IsLocallyGood S.μ S.Q S.η S.P S.N S.δ S.r₀ (S.r₀ • latticePoint z) b ∧
        ∀ᵐ d ∂Drift.condLaw S.μ (S.haloAt z) (Drift.cut (S.haloAt z) b),
          Drift.AgreeOn (S.haloAt z) b d)}.ncard : ℝ) ≤ S.M

/-- The three assertions of Lemma 11.10 for one realization, §11.5, with `ε = 1/1000`: `C` is a
constant of the law, and `lam` a number `Λ`. For the last one, `B` is any bound of `[f̂]_t`. -/
structure Controlled (ω : Plane → ℝ) (C lam : ℝ) (b : Drift) : Prop where
  /-- (11.14), first bound. -/
  all : S.AllScales b (lam * √S.g)
  /-- (11.14), second bound. -/
  crude : ∀ j : ℕ, SeminormLE (S.rhs b) ((1 / 2 : ℝ) ^ j)
    (C * S.g ^ (-(S.P / 1000)) * ((1 / 2 : ℝ) ^ j) ^ (1 - 1 / 1000 : ℝ))
  /-- The comparison with the leading field for `t ≥ g^{1/40}`. -/
  large : ∀ j : ℕ, S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ j → ∀ B : ℝ,
    SeminormLE (S.leading ω b) ((1 / 2 : ℝ) ^ j) B →
    SeminormLE (S.rhs b) ((1 / 2 : ℝ) ^ j) (B + lam * S.g ^ (3 / 5 : ℝ))

end Scales

/-- The function `ω` of §11.4, whose translates under `ℤ²` are a partition of unity. It exists by
`Bg.LatticePartition`. -/
structure IsLatticeProfile (ω : Plane → ℝ) : Prop where
  test : IsTest (openSquare 0 2) ω
  nonneg : ∀ x, 0 ≤ ω x
  sum_eq_one : ∀ x, ∑ᶠ k : Fin 2 → ℤ, ω (x - latticePoint k) = 1

/-- "In the rest of the section we assume `𝒮(R)` with `R ≥ η^{-2/5}` and fix `r ∈ [R, 2R]`. The
number `P` is large", §11.4, with the convention §4.1: `P₀` depends on the law and on `A`, and
not on `C_*`; a constant `L`, which the numbers `Λ` contain, and `η₀` depend on `P` and `C_*` too,
and not on `R`, `r`, `η`. The assertion `B` is about the data of the section and `L`. In the
statements, constants which depend neither on `P` nor on `C_*` are quantified before `Standing`. -/
def Standing (μ : Measure Drift) [hμ : IsProbabilityMeasure μ] (Q A : ℝ) (B : Scales → ℝ → Prop) :
    Prop :=
  ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ L η₀ : ℝ, 1 ≤ L ∧ 0 < η₀ ∧
    ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ, η ^ (-(2 / 5) : ℝ) ≤ R → Induction μ Q η Cst P R →
      ∀ r ∈ Icc R (2 * R), B ⟨μ, hμ, Q, η, A, Cst, P, r⟩ L

end PlanarDrift
