module

public import PlanarDrift.Defs.Density
public import PlanarDrift.Defs.Gauged

/-! Definitions of Section 9 which belong to its proofs: the lengths of one octave (9.3),
the induction hypothesis (9.10) and the event of §9.2 for neighboring squares, the
shells `V_j` with the suprema `Ξ_j^±` (§9.3), and the lengths, the variables `Y`, `Z̄` and the
event of the proof of Proposition 9.7 (§9.3).

The events are predicates of a drift. The statements bound the outer measure of the drifts for which
the predicate fails; this is the form of `docs/design.md`, D10, with a measurable hull. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### One octave -/

/-- The lengths of an octave, (9.3), §9.1: `g_ℓ⁻¹ ≤ ℓ ≤ R`,
`g_ℓ^{-1/20}/2 ≤ K ≤ 2 g_ℓ^{-1/20}`, `s = K ℓ`. -/
structure IsOctave (η Q R ℓ K s : ℝ) : Prop where
  coupling_inv_le : (coupling η Q ℓ)⁻¹ ≤ ℓ
  le : ℓ ≤ R
  factor : K ∈ Icc (1 / 2 * coupling η Q ℓ ^ (-(1 / 20) : ℝ))
    (2 * coupling η Q ℓ ^ (-(1 / 20) : ℝ))
  eq : s = K * ℓ

/-- `Υ = ψ_ℓ * (∇·𝐞_ℓ)`, §9.1, written with the gradient on `ψ_ℓ`. -/
noncomputable def smearedDivergence (η : ℝ) (b : Plane → Plane) (ℓ : ℝ) (y : Plane) : ℝ :=
  ∫ x, ⟪residual η b ℓ x, ∇ (ringDensity ℓ) (y - x)⟫

/-- `γ(z) = ∫_{[0,1)²} cov[Υ(y), Υ(y+z)] dy`, §9.1. -/
noncomputable def smearedCov (μ : Measure Drift) (η ℓ : ℝ) (z : Plane) : ℝ :=
  ∫ y in unitCell, ProbabilityTheory.covariance (fun b : Drift => smearedDivergence η b ℓ y)
    (fun b : Drift => smearedDivergence η b ℓ (y + z)) μ

/-! ### Neighboring squares -/

/-- (9.10), §9.2, up to the length `t`: `𝔼[exp(α D_r(y, v))] ≤ e^{C₀ α}` for `0 < r ≤ t`
and `|v|_∞ ≤ 1`. -/
def NeighborBound (μ : Measure Drift) (η C₀ α t : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ t → ∀ y v : Plane, (∀ i, |v i| ≤ 1) →
    ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (α * neighborSup η b r y v)) ∂μ ≤
      ENNReal.ofReal (Real.exp (C₀ * α))

/-- The assertions (i)–(iv) of §9.2 for the drift `b`. The square with centre `y` and side `r`
is divided into `N²` tiles of side `h = r/N`; their centres are `subCentre y r N k`, and those of
the shifted tiles `subCentre y r N k + u`. The octaves are `s_i = 2^i h` with `s_{i+1} ≤ r/4`. A
square is good at a length with the number `δ` in (i) and `δ₀` in (ii), (iii). -/
structure IsTypical (μ : Measure Drift) (η δ₀ δ r : ℝ) (y u : Plane) (N : ℕ) (b : Drift) :
    Prop where
  /-- (i) The squares `□_{16 s_i}(a)` are good at the length `s_i`. -/
  octaves : ∀ k : Fin 2 → Fin N, ∀ a, a = subCentre y r N k ∨ a = subCentre y r N k + u →
    ∀ i : ℕ, 2 ^ (i + 1) * (r / N) ≤ r / 4 →
      IsGoodSquare η (runningDiffusivity μ η (2 ^ i * (r / N))) (2 ^ i * (r / N)) δ b a
        (16 * (2 ^ i * (r / N)))
  /-- (ii) The square `□_{7r}(y)` is good at the length `r`. -/
  whole : IsGoodSquare η (runningDiffusivity μ η r) r δ₀ b y (7 * r)
  /-- (iii) If `h > 1/η`, the squares `□_{8h}(a)` are good at the length `h`. -/
  tiles : 1 < η * (r / N) → ∀ k : Fin 2 → Fin N, ∀ a,
    a = subCentre y r N k ∨ a = subCentre y r N k + u →
      IsGoodSquare η (runningDiffusivity μ η (r / N)) (r / N) δ₀ b a (8 * (r / N))
  /-- (iv) If `h > 1/η`, the averages of the centered local terms are at most one. -/
  mean : 1 < η * (r / N) → ∀ a : Plane, a = 0 ∨ a = u →
    |((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin N, (localTerm η b 8 (r / N) (subCentre y r N k + a) -
      ∫ b' : Drift, localTerm η b' 8 (r / N) (subCentre y r N k + a) ∂μ)| ≤ 1

/-! ### Shells -/

/-- The least power of two `2^k`, `k ∈ ℕ`, which is at least `t`. -/
noncomputable def nextPowerTwo (t : ℝ) : ℝ := 2 ^ ⌈Real.logb 2 t⌉₊

/-- The lengths `r_j`, §9.3: `r_0` is the least power of two with `r_0 ≥ g_0^{-10}`, and `r_{j+1}`
the least one with `r_{j+1} ≥ g_{r_j}^{-10} r_j`. -/
noncomputable def shellRadius (η Q : ℝ) : ℕ → ℝ
  | 0 => nextPowerTwo (coupling η Q 1 ^ (-10 : ℝ))
  | j + 1 => nextPowerTwo (coupling η Q (shellRadius η Q j) ^ (-10 : ℝ) * shellRadius η Q j)

/-- The coupling `g_{r_j}`. -/
noncomputable def shellCoupling (η Q : ℝ) (j : ℕ) : ℝ := coupling η Q (shellRadius η Q j)

/-- The wider shell `V_j = {g_{r_j}² r_j < |x| < g_{r_j}⁻² r_{j+1}}`, §9.3. -/
noncomputable def shell (η Q : ℝ) (j : ℕ) : Set Plane :=
  annulus 0 (shellCoupling η Q j ^ 2 * shellRadius η Q j)
    (shellCoupling η Q j ^ (-2 : ℝ) * shellRadius η Q (j + 1))

/-- `Ξ_j^±`, §9.3, for `σ = ±1`: the supremum of `±(M̄_{r_j}(w) - M̄_{r_{j+1}}(w))` over the
positive solutions with zero flux in `V_j`. -/
noncomputable def shellSup (η : ℝ) (b : Plane → Plane) (Q : ℝ) (j : ℕ) (σ : ℝ) : ℝ :=
  sSup ((fun w => σ * (ringLogMean (shellRadius η Q j) 0 w -
    ringLogMean (shellRadius η Q (j + 1)) 0 w)) '' fluxSols η b (shell η Q j))

/-! ### The proof for one shell -/

/-- `h`, §9.3: the largest of the lengths `2^{-i} r_j` which is at most `g⁴ r_j`, `g = g_{r_j}`. -/
noncomputable def shellTile (η Q : ℝ) (j : ℕ) : ℝ :=
  shellRadius η Q j / nextPowerTwo (shellCoupling η Q j ^ (-4 : ℝ))

/-- `d = g⁻² r_{j+1}`, §9.3, the outer radius of `V_j`. -/
noncomputable def shellOuter (η Q : ℝ) (j : ℕ) : ℝ :=
  shellCoupling η Q j ^ (-2 : ℝ) * shellRadius η Q (j + 1)

/-- `S = g_d^{-1/2} d`, §9.3: the length of the density with which all solutions are compared. -/
noncomputable def shellLength (η Q : ℝ) (j : ℕ) : ℝ :=
  coupling η Q (shellOuter η Q j) ^ (-(1 / 2) : ℝ) * shellOuter η Q j

/-- `F = g⁻²`, §9.3: the local terms use solutions in `B_{Fh}(a)`. -/
noncomputable def shellFactor (η Q : ℝ) (j : ℕ) : ℝ := shellCoupling η Q j ^ (-2 : ℝ)

/-- The number `m` of octaves, §9.3: `g⁻¹ r_{j+1} ≤ 2^m h < 2 g⁻¹ r_{j+1}`. -/
noncomputable def shellOctaves (η Q : ℝ) (j : ℕ) : ℕ :=
  ⌈Real.logb 2 ((shellCoupling η Q j)⁻¹ * shellRadius η Q (j + 1) / shellTile η Q j)⌉₊

/-- `s_i = 2^i h`, §9.3. -/
noncomputable def shellOctave (η Q : ℝ) (j i : ℕ) : ℝ := 2 ^ i * shellTile η Q j

/-- `ℓ_i = g_h^{1/20} s_i`, §9.3: the length of the gauge for the octave `s_i`. -/
noncomputable def shellGauge (η Q : ℝ) (j i : ℕ) : ℝ :=
  coupling η Q (shellTile η Q j) ^ (1 / 20 : ℝ) * shellOctave η Q j i

/-- The probability density `ν_t`, §9.3, for `t/16` a multiple of `h`: the average of the
translates of `ψ_t` by the centres of the squares of side `h` which divide the square with centre
`0` and side `t/16`. So `M̄_t(w)` is the integral of `ν_t(a) M_h(a; w)`. -/
noncomputable def ringAverage (t h : ℝ) (a : Plane) : ℝ :=
  ((⌊t / (16 * h)⌋₊ : ℝ) ^ 2)⁻¹ * ∑ k : Fin 2 → Fin ⌊t / (16 * h)⌋₊,
    ringDensity t (a - subCentre 0 (t / 16) ⌊t / (16 * h)⌋₊ k)

/-- `ν = ν_{r_j} - ν_{r_{j+1}}`, §9.3. -/
noncomputable def shellWeight (η Q : ℝ) (j : ℕ) (a : Plane) : ℝ :=
  ringAverage (shellRadius η Q j) (shellTile η Q j) a -
    ringAverage (shellRadius η Q (j + 1)) (shellTile η Q j) a

/-- `f(a) = log ∫ ρ_S ψ_h(· - a)`, §9.3. -/
noncomputable def shellLog (η : ℝ) (b : Plane → Plane) (Q : ℝ) (j : ℕ) (a : Plane) : ℝ :=
  Real.log (∫ x, ringDensity (shellTile η Q j) (x - a) * density η b (shellLength η Q j) x)

/-- The random variable `Y = ∫ ν(a) (f̃(a) - Γ_a^F) da`, §9.3, where `f̃` is the truncation of `f`
at `± g⁻¹`. -/
noncomputable def shellModel (η : ℝ) (b : Plane → Plane) (Q : ℝ) (j : ℕ) : ℝ :=
  ∫ a, shellWeight η Q j a *
    (max (-(shellCoupling η Q j)⁻¹) (min (shellCoupling η Q j)⁻¹ (shellLog η b Q j a)) -
      localTerm η b (shellFactor η Q j) (shellTile η Q j) a)

/-- The random variable `Z̄ = ∫ ν(a) ∑_{i<m} Z_{s_i}(a) da`, §9.3. -/
noncomputable def shellLinear (μ : Measure Drift) (η Q : ℝ) (j : ℕ) (b : Drift) : ℝ :=
  ∫ a, shellWeight η Q j a * ∑ i ∈ Finset.range (shellOctaves η Q j),
    octaveTerm μ η (shellGauge η Q j i) (shellOctave η Q j i) a b

/-- The assertions (i)–(v) of §9.3 for the drift `b`, with `g = g_{r_j}` and the constant `C`.
Assertions (ii)–(iv) are stated for all points `a` with `|a| ≤ 11 r_{j+1}/10`. The paper has a
finite net of points in the event and passes to all `a` in Steps 3 and 4 (§9.3). -/
structure IsTypicalShell (μ : Measure Drift) (η Q C δ₀ : ℝ) (j : ℕ) (b : Drift) : Prop where
  /-- (i) The ratio of two positive solutions with zero flux in `V_j` is almost constant in
  `{2r_j/5 ≤ |x| ≤ 11 r_{j+1}/10}`. -/
  ratio : ∀ w₁ ∈ fluxSols η b (shell η Q j), ∀ w₂ ∈ fluxSols η b (shell η Q j), ∀ x x' : Plane,
    ‖x‖ ∈ Icc (2 / 5 * shellRadius η Q j) (11 / 10 * shellRadius η Q (j + 1)) →
    ‖x'‖ ∈ Icc (2 / 5 * shellRadius η Q j) (11 / 10 * shellRadius η Q (j + 1)) →
    |Real.log (w₁ x / w₂ x) - Real.log (w₁ x' / w₂ x')| ≤ C * shellCoupling η Q j
  /-- (ii) The ratio of two positive solutions in `B_{Fh}(a)` is almost constant in `B_h(a)`. -/
  ratio_tile : ∀ a : Plane, ‖a‖ ≤ 11 / 10 * shellRadius η Q (j + 1) →
    ∀ w₁ ∈ posSols η b (ball a (shellFactor η Q j * shellTile η Q j)),
    ∀ w₂ ∈ posSols η b (ball a (shellFactor η Q j * shellTile η Q j)),
    ∀ x ∈ closedBall a (shellTile η Q j), ∀ x' ∈ closedBall a (shellTile η Q j),
      |Real.log (w₁ x / w₂ x) - Real.log (w₁ x' / w₂ x')| ≤ C * shellCoupling η Q j
  /-- (iii) The density `ρ_S` is close to a positive solution in `B_d`. -/
  density : ∃ w ∈ posSols η b (ball 0 (shellOuter η Q j)), ∀ x ∈ ball 0 (shellOuter η Q j),
    |Real.log (density η b (shellLength η Q j) x / w x)| ≤ C * shellCoupling η Q j
  /-- (iii) `|f(a)| ≤ C log g⁻¹`. -/
  log_le : ∀ a : Plane, ‖a‖ ≤ 11 / 10 * shellRadius η Q (j + 1) →
    |shellLog η b Q j a| ≤ C * Real.log (shellCoupling η Q j)⁻¹
  /-- (iv) The estimates of Lemma 9.1 for the octaves `s_i`, `i < m`. -/
  octaves : ∀ i < shellOctaves η Q j, ∀ a : Plane, ‖a‖ ≤ 11 / 10 * shellRadius η Q (j + 1) →
    |octaveTerm μ η (shellGauge η Q j i) (shellOctave η Q j i) a b| ≤
        C * shellCoupling η Q j ^ (2 / 5 : ℝ) ∧
      ∀ w ∈ posSols η b (ball 0 (shellOuter η Q j)),
        |Real.log ((∫ x, ringDensity (shellOctave η Q j i) (x - a) * w x) /
            ∫ x, ringDensity (shellOctave η Q j (i + 1)) (x - a) * w x) -
          octaveTerm μ η (shellGauge η Q j i) (shellOctave η Q j i) a b| ≤
        C * shellCoupling η Q j ^ (13 / 25 : ℝ)
  /-- (iv) The square `□_{16 s_m}(0)` is good at the length `s_m`. -/
  good : IsGoodSquare η
    (runningDiffusivity μ η (shellOctave η Q j (shellOctaves η Q j)))
    (shellOctave η Q j (shellOctaves η Q j)) δ₀ b 0 (16 * shellOctave η Q j (shellOctaves η Q j))
  /-- (v) The average of the local terms is small. -/
  mean : |∫ a, shellWeight η Q j a * localTerm η b (shellFactor η Q j) (shellTile η Q j) a| ≤
    shellCoupling η Q j ^ (1 / 2 : ℝ)

end PlanarDrift
