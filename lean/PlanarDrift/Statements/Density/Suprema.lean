module

public import PlanarDrift.Defs.Density

/-! Positive solutions of `𝓛* w = 0` and the suprema over them: elementary rules, Harnack's
inequality at lengths up to a multiple of `1/η` (9.9), measurability and locality of suprema
(rule M; `u.s910.meas`), and the facts about each of the quantities `H_r`, `D_r`, `Θ_d`, `Γ_a^F`,
`𝖬_r(z)` of `Defs/Density.lean`. The proofs of Sections 9 and 10 use these quantities through the
statements of this file only.

The paper declares the measurability of suprema over solutions by convention (§1.8). It is needed
here: independence is applied to the suprema (§9.2, §9.3, §10.3), and expectations
are exchanged with averages over the centre (§9.2). A supremum over positive solutions
is upper semicontinuous in the drift: normalized solutions for converging drifts converge locally
uniformly, up to a subsequence, to a solution for the limit drift, by Harnack's inequality and an
interior Hölder bound.

A field is a measurable function `b : Plane → Plane` with `|b| ≤ 1`; a drift is such a function by
`Drift.measurable_coe` and `Drift.norm_value_le`. -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace PlanarDrift

/-! ### Rules for solutions -/

/-- `x.s8.solution`, (8.8): the rules for `𝒫(V)` and for zero flux which the paper uses
without a word. For open sets `V`: (i) only the class of the field matters; (ii) restriction to a
smaller open set; (iii) positive multiples; (iv) translation; (v) units, `x ↦ S x`; (vi) in a disk
every positive solution has zero flux; (vii) so its restriction to an open subset, for instance to
an annulus, has zero flux (§9.3). Proof: change of variables; for (vi) and (vii), a function
in `IsFluxTest V` with `V ⊆ B` is constant near the complement of the disk `B`, which is connected,
hence it is a test function in `B`. -/
def Density.SolutionRules.Stmt : Prop :=
  ∀ (η : ℝ) (b : Plane → Plane), Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ V : Set Plane, IsOpen V →
    (∀ b' : Plane → Plane, b' =ᵐ[volume] b → posSols η b' V = posSols η b V ∧
      fluxSols η b' V = fluxSols η b V) ∧
    (∀ W ⊆ V, IsOpen W → ∀ w ∈ posSols η b V, w ∈ posSols η b W) ∧
    (∀ w ∈ posSols η b V, ∀ c : ℝ, 0 < c → (fun x => c * w x) ∈ posSols η b V) ∧
    (∀ (z : Plane) (w : Plane → ℝ), (fun x => w (x + z)) ∈
      posSols η (fun x => b (x + z)) {x | x + z ∈ V} ↔ w ∈ posSols η b V) ∧
    (∀ (S : ℝ) (w : Plane → ℝ), 0 < S → ((fun x => w (S • x)) ∈
      posSols (S * η) (fun x => b (S • x)) {x | S • x ∈ V} ↔ w ∈ posSols η b V)) ∧
    (∀ (y : Plane) (r : ℝ), fluxSols η b (ball y r) = posSols η b (ball y r)) ∧
    ∀ (y : Plane) (r : ℝ), V ⊆ ball y r → ∀ w ∈ posSols η b (ball y r), w ∈ fluxSols η b V

/-- `u.s910.small`, (9.9), §9.2, §10.1, §10.2: the classical Harnack inequality for
`𝓛* w = 0` at lengths up to a multiple of `1/η`, with constants which are uniform in the field.
(i) In a disk. (ii) In compact subsets of a connected open set, with a constant which also depends
on `η` and the sets; this makes the suprema finite. (iii) A nonnegative solution in a connected open
set is zero or positive (§10.1, §10.2).

Input: `b.harnack.classical` in units of `min(r, 1/η)`, and a chain of disks. For (iii) apply it to
`w + ε w₀` with a positive solution `w₀`. -/
def Density.SmallHarnack.Stmt : Prop :=
  (∀ A : ℝ, ∃ C : ℝ, ∀ (η r : ℝ) (b : Plane → Plane) (y : Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ w ∈ posSols η b (ball y (2 * r)),
      ∀ x ∈ ball y r, ∀ x' ∈ ball y r, w x ≤ C * w x') ∧
  (∀ (η : ℝ) (V K : Set Plane), 0 ≤ η → IsOpen V → IsPreconnected V → IsCompact K → K ⊆ V →
    ∃ C : ℝ, ∀ b : Plane → Plane, Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ w ∈ posSols η b V,
      ∀ x ∈ K, ∀ x' ∈ K, w x ≤ C * w x') ∧
  ∀ (η : ℝ) (V : Set Plane) (b : Plane → Plane) (w : Plane → ℝ) (p : Plane → Plane), 0 ≤ η →
    IsOpen V → IsPreconnected V → Measurable b → (∀ x, ‖b x‖ ≤ 1) → IsAdjointSol η b V w p →
    (∀ x ∈ V, 0 ≤ w x) → (∀ x ∈ V, w x = 0) ∨ ∀ x ∈ V, 0 < w x

/-! ### Measurability of suprema -/

/-- `u.s910.meas`, the general fact (§1.8, §9.2, §9.3, §10.3). Let `V` be a bounded connected open
set, and let `Φ v` be functionals of positive continuous functions in `V` which do not change if the
function is multiplied by a positive constant and which are continuous for `v' → v` and locally
uniform convergence in `V`. (By the second property `Φ v` does not see the values outside `V`.) Then
for every drift there are positive solutions, with zero flux, and the supremum of `Φ v` over them is
finite. It is measurable for the information of the drift in `V`, and measurable jointly in the
parameter `v`, the centre `y` and the drift, if the drift is shifted by `y`.

Input: `u.model.compact`, here with a converging parameter; `b.harnack.classical` and
`b.hoelder.classical`; `u.model.sigma`; the joint measurability of `b x`. The reduction to
compactness is in `Proofs/Density/Suprema/Measurable.lean`. -/
def Density.SupMeasurable.Stmt : Prop :=
  ∀ (τ : Type) [MetricSpace τ] [SecondCountableTopology τ] [MeasurableSpace τ] [BorelSpace τ]
    (η : ℝ) (V : Set Plane) (Φ : τ → (Plane → ℝ) → ℝ), 0 ≤ η → IsOpen V → IsConnected V →
    Bornology.IsBounded V →
    (∀ (v : τ) (w : Plane → ℝ) (c : ℝ), ContinuousOn w V → (∀ x ∈ V, 0 < w x) → 0 < c →
      Φ v (fun x => c * w x) = Φ v w) →
    (∀ (v : ℕ → τ) (v₀ : τ) (w : ℕ → Plane → ℝ) (w₀ : Plane → ℝ), Tendsto v atTop (𝓝 v₀) →
      (∀ n, ContinuousOn (w n) V ∧ ∀ x ∈ V, 0 < w n x) → ContinuousOn w₀ V →
      (∀ x ∈ V, 0 < w₀ x) → TendstoLocallyUniformlyOn w w₀ atTop V →
      Tendsto (fun n => Φ (v n) (w n)) atTop (𝓝 (Φ v₀ w₀))) →
    ∀ sols : (Plane → Plane) → Set Plane → Set (Plane → ℝ), sols = posSols η ∨ sols = fluxSols η →
      (∀ b : Drift, (sols b V).Nonempty ∧ ∀ v, BddAbove (Φ v '' sols b V)) ∧
      (∀ v, Measurable[Drift.sigma V] fun b : Drift => sSup (Φ v '' sols b V)) ∧
      Measurable fun q : (τ × Plane) × Drift =>
        sSup (Φ q.1.1 '' sols (fun x => q.2 (x + q.1.2)) V)

/-- `u.s910.meas`, the instances with the averages `M̄_s`, for Lemma 9.4, `Ξ_j^±` and
(9.22): let `V` be a bounded connected open set which contains the closed annuli with the
radii `2s/5`, `11s/10` and `2t/5`, `11t/10` around `y`, and let `f` be continuous. The suprema of
`f (M̄_s(y; w) - M̄_t(y; w))`, and of `f (log w(y) - M̄_t(y; w))` if `y ∈ V`, over the positive
solutions in `V`, with or without the condition of zero flux, are finite and determined by the drift
in `V`. The cases are `f = |·|` and `f = ± id`. From `Density.SupMeasurable.Stmt`; `M̄_s(y; w)` is
an integral of `log w` against a bounded function which is zero outside the annulus. -/
def Density.RingSup.Stmt : Prop :=
  ∀ (η : ℝ) (y : Plane) (V : Set Plane) (f : ℝ → ℝ), 0 ≤ η → IsOpen V → IsConnected V →
    Bornology.IsBounded V → Continuous f →
    ∀ sols : (Plane → Plane) → Set Plane → Set (Plane → ℝ), sols = posSols η ∨ sols = fluxSols η →
    ∀ t : ℝ, 0 < t → {x | 2 / 5 * t ≤ dist x y ∧ dist x y ≤ 11 / 10 * t} ⊆ V →
      (∀ s : ℝ, 0 < s → {x | 2 / 5 * s ≤ dist x y ∧ dist x y ≤ 11 / 10 * s} ⊆ V →
        (∀ b : Drift, BddAbove ((fun w => f (ringLogMean s y w - ringLogMean t y w)) ''
          sols b V)) ∧
        Measurable[Drift.sigma V] fun b : Drift =>
          sSup ((fun w => f (ringLogMean s y w - ringLogMean t y w)) '' sols b V)) ∧
      (y ∈ V →
        (∀ b : Drift, BddAbove ((fun w => f (Real.log (w y) - ringLogMean t y w)) '' sols b V)) ∧
        Measurable[Drift.sigma V] fun b : Drift =>
          sSup ((fun w => f (Real.log (w y) - ringLogMean t y w)) '' sols b V))

/-! ### The quantities of Sections 9 and 10 -/

/-- `x.s910.H`, the Harnack ratio, §4.4, §10.1. (i) It is an upper bound for the ratios of
every solution, and it is at least one, since `𝒫(B_{3r}(x))` is not empty. (ii) It is bounded at
lengths up to a multiple of `1/η` (§4.4). (iii) Shifts. (iv) Measurable in the drift, and jointly
in the points and the drift. From `Density.SupMeasurable.Stmt` and `Density.SmallHarnack.Stmt`. -/
def Density.HarnackRatio.Stmt : Prop :=
  (∀ (η r : ℝ) (b : Plane → Plane) (x y : Plane), 0 ≤ η → 0 < r → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → dist x y ≤ r → 1 ≤ harnackRatio η b r x y ∧
      ∀ w ∈ posSols η b (ball x (3 * r)),
        w x ≤ harnackRatio η b r x y * w y ∧ w y ≤ harnackRatio η b r x y * w x) ∧
  (∀ A : ℝ, ∃ C : ℝ, ∀ (η r : ℝ) (b : Plane → Plane) (x y : Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → dist x y ≤ r → harnackRatio η b r x y ≤ C) ∧
  (∀ (η r : ℝ) (b : Drift) (x y z : Plane),
    harnackRatio η (Drift.shift z b) r x y = harnackRatio η b r (x + z) (y + z)) ∧
  ∀ η r : ℝ, 0 ≤ η → 0 < r →
    (∀ x y : Plane, dist x y ≤ r →
      Measurable[Drift.sigma (ball x (3 * r))] fun b : Drift => harnackRatio η b r x y) ∧
    Measurable fun q : (closedBall (0 : Plane) r × Plane) × Drift =>
      harnackRatio η q.2 r q.1.2 (q.1.2 + q.1.1)

/-- `x.s910.D`, the supremum `D_r(y, v)`, §9.2, for `|v|_∞ ≤ 1`. (i) It is nonnegative and an
upper bound for the increments of every solution. (ii) It is bounded at lengths up to a multiple of
`1/η`, §9.2. (iii) Shifts. (iv) It is determined by the drift in `B_{5r}(y)`, measurable, and
measurable jointly in the displacement, the centre and the drift (the displacement depends on the
centre at §9.2). From `Density.SupMeasurable.Stmt` and `Density.SmallHarnack.Stmt`. -/
def Density.NeighborSup.Stmt : Prop :=
  (∀ (η r : ℝ) (b : Plane → Plane) (y v : Plane), 0 ≤ η → 0 < r → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → (∀ i, |v i| ≤ 1) → 0 ≤ neighborSup η b r y v ∧
      ∀ w ∈ posSols η b (ball y (5 * r)),
        |logMean r y w - logMean r (y + r • v) w| ≤ neighborSup η b r y v) ∧
  (∀ A : ℝ, ∃ C : ℝ, ∀ (η r : ℝ) (b : Plane → Plane) (y v : Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → (∀ i, |v i| ≤ 1) → neighborSup η b r y v ≤ C) ∧
  (∀ (η r : ℝ) (b : Drift) (y v z : Plane),
    neighborSup η (Drift.shift z b) r y v = neighborSup η b r (y + z) v) ∧
  ∀ η r : ℝ, 0 ≤ η → 0 < r →
    (∀ y v : Plane, (∀ i, |v i| ≤ 1) →
      Measurable[Drift.sigma (ball y (5 * r))] fun b : Drift => neighborSup η b r y v) ∧
    Measurable fun q : ({v : Plane // ∀ i, |v i| ≤ 1} × Plane) × Drift =>
      neighborSup η q.2 r q.1.2 q.1.1

/-- `x.s910.Theta`, §10.1. (i) `Θ_d(x) ≥ 1`, the two bounds (10.1), as integrals of
fourth powers, and (10.2), for every solution in `B_{3d}(x)`. (ii) If `η d ≤ 1`, then `Θ_d(x)`
is bounded for every realization, §10.1. (iii) It is measurable in the drift. From
`Density.HarnackRatio.Stmt` and Jensen's inequality. The integrands are bounded on `B_d(x)`. -/
def Density.Theta.Stmt : Prop :=
  (∀ (η d : ℝ) (b : Plane → Plane) (x : Plane), 0 ≤ η → 0 < d → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → 1 ≤ theta η b d x ∧ ∀ w ∈ posSols η b (ball x (3 * d)),
      (IntegrableOn (fun y => (w y / w x) ^ 4) (ball x d) ∧
        ⨍ y in ball x d, (w y / w x) ^ 4 ≤ theta η b d x ^ 4) ∧
      (IntegrableOn (fun y => (w x / w y) ^ 4) (ball x d) ∧
        ⨍ y in ball x d, (w x / w y) ^ 4 ≤ theta η b d x ^ 4) ∧
      (theta η b d x)⁻¹ * ⨍ y in ball x d, w y ≤ w x ∧
      w x ≤ theta η b d x * ⨍ y in ball x d, w y) ∧
  (∃ C : ℝ, ∀ (η d : ℝ) (b : Plane → Plane) (x : Plane), 0 ≤ η → 0 < d → η * d ≤ 1 →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → theta η b d x ≤ C) ∧
  ∀ (η d : ℝ) (x : Plane), 0 ≤ η → 0 < d → Measurable fun b : Drift => theta η b d x

/-- `x.s910.Gamma`, the local terms, §9.2, with `localSol` in place of `w_a` (difference V7).
(i) The inequality (9.12): `Γ_a(w)` changes by at most the oscillation of `log(w/w')` in
`B_h(a)`. (ii) `Γ_a^F` is `Γ_a` of a positive solution in `B_{Fh}(a)`; that solution is `localSol`,
up to a null set. (iii) Shifts, so that the law of `Γ_a^F` is `ℤ²`-periodic in `a` by (P1). (iv) It
is determined by the drift in `B_{2Fh}(a)`, and measurable jointly in `a` and the drift.

Input: `u.model.killed.exist` (adjoint problem), `u.model.killed.local`, `u.model.cont`, and
`Density.SmallHarnack.Stmt` for the positivity. -/
def Density.LocalTerm.Stmt : Prop :=
  (∀ (h : ℝ) (a : Plane) (w w' : Plane → ℝ) (m M : ℝ), 0 < h → ContinuousOn w (closedBall a h) →
    ContinuousOn w' (closedBall a h) → (∀ x ∈ closedBall a h, 0 < w x ∧ 0 < w' x) →
    (∀ x ∈ ball a h, m ≤ Real.log (w x / w' x) ∧ Real.log (w x / w' x) ≤ M) →
    |logGap h a w - logGap h a w'| ≤ M - m) ∧
  (∀ (η F h : ℝ) (b : Plane → Plane) (a : Plane), 0 < η → 8 ≤ F → 0 < h → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → ∃ w ∈ posSols η b (ball a (F * h)),
      localTerm η b F h a = logGap h a w) ∧
  (∀ (η F h : ℝ) (b : Drift) (a z : Plane),
    localTerm η (Drift.shift z b) F h a = localTerm η b F h (a + z)) ∧
  ∀ η F h : ℝ, 0 < η → 8 ≤ F → 0 < h →
    (∀ a : Plane, Measurable[Drift.sigma (ball a (2 * F * h))]
      fun b : Drift => localTerm η b F h a) ∧
    Measurable fun q : Plane × Drift => localTerm η q.2 F h q.1

/-- `x.s910.M`, the numbers `𝖬_r(z)`, §10.3, for all solutions in `H¹(□_{3r}(z))`. (i) The
inequality (10.10) holds with `𝖬_r(z)` itself, so it is the least number; in particular
`averageBounds` is not empty. (ii) The bound (10.11), with a universal constant. (iii) The
density `ρ_S`, `S ≥ r`, belongs to the family with `θ = (r/S)²`, `λ = 1`, §10.3. (iv) It is
determined by the drift in `□_{3r}(z)`. (v) Shifts.

Proof of (i) and (ii): `|b| ≤ 1`, Hölder's inequality, and `u ∈ L⁴` by `Bg.H1Lp.Stmt`; without the
last fact the norm would be `toReal ∞ = 0`. Proof of (iv): the data `ψ`, `θ`, `λ` and the boundary
values of `u` parametrize the solutions, and for fixed data `u` is continuous in the drift in `H¹`
and in `L⁴` (`u.model.cont`; the difference is in `H¹₀`, which lies in `L⁴`, `Bg.H1Lp.Stmt`). So
`{𝖬_r(z) ≤ t}` is closed (`u.model.sup`), and `u.model.sigma` gives the locality. -/
def Density.AverageBound.Stmt : Prop :=
  (∃ C : ℝ, ∀ (η r : ℝ) (b : Plane → Plane) (z : Plane), 0 ≤ η → 0 < r → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → averageBound η b r z ∈ averageBounds η b r z ∧
      averageBound η b r z ≤ C * (η * r)) ∧
  (∀ (η r S : ℝ) (b : Plane → Plane) (z : Plane), 0 < η → 0 < r → r ≤ S → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → ∃ p, IsFamilySol η b r z ((r / S) ^ 2) 1 (density η b S) p) ∧
  (∀ (η r : ℝ) (z : Plane), 0 ≤ η → 0 < r →
    Measurable[Drift.sigma (openSquare z (3 * r))] fun b : Drift => averageBound η b r z) ∧
  ∀ (η r : ℝ) (b : Drift) (z y : Plane),
    averageBound η (Drift.shift y b) r z = averageBound η b r (z + y)

end PlanarDrift
