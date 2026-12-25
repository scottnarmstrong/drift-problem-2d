module

public import PlanarDrift.Defs.FlowChain

/-! Subsection 7.5, chains and clusters (`x.s7.chain`, `x.s7.cluster`, `u.s7.isolated`,
Lemma 7.8, Lemma 7.9; §7.5).

The combinatorial part, `Flow.ClusterSum.Stmt` and `Flow.ClusterAll.Stmt`, is about sums of
products of weights over `(ℤ²)ⁿ` and contains no operators. A chain with `m+1` corrections has the
positions `z : Fin (m+1) → ℤ²`. The sums are taken in `[0,∞]`. The paper sums over the
configurations with `n` clusters; here `n` is replaced by its largest value, half of the number of
corrections, which is what the propositions use. The bonds may be different, so a "dot" on a bond
is the difference of two bonds. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `x.s7.chain`, (7.16), §7.5, for every realization: the norm of a chain is at most
the product of the norms of the operators, of the bounds of the oscillation of the bonds, and of
the distance of the datum from the constants. Proof: `‖D h‖ ≤ A |h|`, since `D` vanishes on
constants; induction over `m`. -/
def Flow.ChainBound.Stmt : Prop :=
  ∀ (ℓ : ℕ) (m : ℕ) (A : ℝ) (D : Fin (m + 1) → (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace)
    (β : Fin m → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (w : Fin m → (Fin 2 → ℤ) → ℝ),
    0 ≤ A → (∀ j z, ‖D j z‖ ≤ A ∧ D j z (LocalSpace.one ℓ) = 0) → (∀ j x, 0 ≤ w j x) →
    (∀ j x u, (β j x u).osc ≤ w j x * ‖u‖) → ∀ (z : Fin (m + 1) → Fin 2 → ℤ) (h : LocalSpace ℓ),
      ‖chainAt D β z h‖ ≤ A ^ (m + 1) * (∏ j, w j (z j.castSucc - z j.succ)) * h.osc

/-- `u.s7.isolated`, §7.5. The value of a bounded functional on a chain of centred
corrections is a bounded random variable. Its expectation vanishes if one point has a distance
larger than `ℓ` from all others; and the covariance of two chains vanishes if one of the points has
this property among the points of both chains, or if no point of the first is close to a point of
the second one.

Proof: `Flow.MeanCorrection.Stmt` (iv), and `IndepFun.integral_bilin_comp_comp` of Mathlib for the
isolated factor, whose mean is zero; the chain is linear in each correction. -/
def Flow.Isolated.Stmt : Prop :=
  ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ (ℓ : ℕ) (A : ℝ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace), 1 ≤ ℓ → IsCorrection ℓ A D → ∀ (m m' : ℕ)
    (β : Fin m → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (β' : Fin m' → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (ν ν' : SourceSpace →L[ℝ] ℝ)
    (h h' : LocalSpace ℓ) (z : Fin (m + 1) → Fin 2 → ℤ) (z' : Fin (m' + 1) → Fin 2 → ℤ),
    (StronglyMeasurable fun b => chainAt (fun _ => centredAt μ D b) β z) ∧
    (¬NoIsolated ℓ z → ∫ b, chainAt (fun _ => centredAt μ D b) β z ∂μ = 0) ∧
    (¬NoIsolated ℓ (Sum.elim z z') ∨ ¬IsLinked ℓ z z' →
      cov[fun b => ν (chainAt (fun _ => centredAt μ D b) β z h),
        fun b => ν' (chainAt (fun _ => centredAt μ D b) β' z' h'); μ] = 0)

/-- Lemma 7.8 (i) and Lemma 7.8 (ii), §7.5, the sums over the positions. `w` is the
weight of a bond, `(1+|x|)⁻¹ e^{-κ|x|/(K+ℓ)}`. For two chains with `m+m'+2` points without an
isolated one, with a link between the chains and with `z_0 = 0`, the sum of the products is at most
`Λ K^{n-1}`, where `n = ⌊(m+m'+2)/2⌋` is the largest possible number of clusters. For one chain
with the weight `1 + |z_m|`, it is at most `Λ` for two or three points and at most `Λ
K^{⌊(m+1)/2⌋}` for more.

Proof, §7.5: contract the clusters; a spanning tree of bonds between them; every cluster after
the first gives `∑ w ≤ C(K+ℓ)`, and one bond with the factor `1+|x|` gives `C(K+ℓ)²`
(`Bg.LatticeSum.Stmt`). The constant depends on `m`, `m'` and `κ`. -/
def Flow.ClusterSum.Stmt : Prop :=
  ∀ (κ : ℝ) (m m' : ℕ), 0 < κ → ∃ C : ℕ, ∀ (K : ℝ) (ℓ : ℕ), 1 ≤ K → 1 ≤ ℓ →
    (∑' p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ),
      {p | NoIsolated ℓ (Sum.elim (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) p.2) ∧
          IsLinked ℓ (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) p.2}.indicator
        (fun p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ) => ENNReal.ofReal
          (bondProd (Bg.weight 1 κ (K + ℓ)) (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) *
            bondProd (Bg.weight 1 κ (K + ℓ)) p.2)) p) ≤
      ENNReal.ofReal (C * (ℓ : ℝ) ^ C * K ^ ((m + m') / 2)) ∧
    (∑' p : Fin m → Fin 2 → ℤ,
      {p | NoIsolated ℓ (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)}.indicator
        (fun p : Fin m → Fin 2 → ℤ => ENNReal.ofReal
          ((1 + ‖latticePoint ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))‖) *
            bondProd (Bg.weight 1 κ (K + ℓ)) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))) p) ≤
      ENNReal.ofReal (C * (ℓ : ℝ) ^ C * K ^ (if m ≤ 2 then 0 else (m + 1) / 2))

/-- Lemma 7.8 (iii), §7.5: if the number of clusters is not restricted, both
sums are at most `(Λ K)ⁿ`, for `n` points, with a constant which does not depend on the number of
points. For two chains only the link is used. -/
def Flow.ClusterAll.Stmt : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℕ, ∀ (m m' : ℕ) (K : ℝ) (ℓ : ℕ), 1 ≤ K → 1 ≤ ℓ →
    (∑' p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ),
      {p | IsLinked ℓ (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) p.2}.indicator
        (fun p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ) => ENNReal.ofReal
          (bondProd (Bg.weight 1 κ (K + ℓ)) (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) *
            bondProd (Bg.weight 1 κ (K + ℓ)) p.2)) p) ≤
      ENNReal.ofReal ((C * (ℓ : ℝ) ^ C * K) ^ (m + m' + 2)) ∧
    (∑' p : Fin m → Fin 2 → ℤ, ENNReal.ofReal
      ((1 + ‖latticePoint ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))‖) *
        bondProd (Bg.weight 1 κ (K + ℓ)) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))) ≤
      ENNReal.ofReal ((C * (ℓ : ℝ) ^ C * K) ^ (m + 1))

/-- Lemma 7.9 (i), second bound, §7.5, for two chains with four corrections in total: the
sum over the positions of the difference between the covariance and the sum over the pairings,
except `AA|BB`, of the expectations with two independent copies is at most `Λ A⁴ ∏ B_j`, where
`B_j` bounds the oscillation of the bond number `j` for distances at most `4ℓ` only. So if one of
the bonds is a difference between `K` and `K'`, one gains `K⁻²`. The functionals and data may
depend on the positions.

Proof, §7.5: only configurations with one cluster contribute. With two clusters of two points
the covariance is the expectation for the pairing given by the clusters (`Bg.IndepCopy.Stmt`), and
all other pairings vanish; with an isolated point all terms vanish. -/
def Flow.FourPairs.Stmt : Prop :=
  ∃ C : ℕ, ∀ (m m' : ℕ), m + m' = 2 → ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ),
    IsDriftLaw μ Q → ∀ (ℓ : ℕ) (A : ℝ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace), 1 ≤ ℓ →
    IsCorrection ℓ A D → ∀ (β : Fin m → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (β' : Fin m' → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (B : Fin m → ℝ) (B' : Fin m' → ℝ)
    (ν ν' : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ) → SourceSpace →L[ℝ] ℝ)
    (h h' : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ) → LocalSpace ℓ),
    (∀ j, 0 ≤ B j) → (∀ j, 0 ≤ B' j) →
    (∀ (x : Fin 2 → ℤ) (u : SourceSpace), ‖x‖ ≤ 4 * ℓ → (∀ j, (β j x u).osc ≤ B j * ‖u‖) ∧
      ∀ j, (β' j x u).osc ≤ B' j * ‖u‖) →
    (∀ p, ‖ν p‖ ≤ 1 ∧ ‖ν' p‖ ≤ 1 ∧ (h p).osc ≤ 1 ∧ (h' p).osc ≤ 1) →
    ∑' p : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ), ENNReal.ofReal
      |cov[fun b => ν p (chainAt (fun _ => centredAt μ D b) β
            (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) (h p)),
          fun b => ν' p (chainAt (fun _ => centredAt μ D b) β' p.2 (h' p)); μ] -
        ∑ᶠ (c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool) (_ : IsPairing c), ∫ b, ∫ b',
          ν p (chainAt (pairedAt μ D b b' (c ∘ Sum.inl)) β
              (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) (h p)) *
            ν' p (chainAt (pairedAt μ D b b' (c ∘ Sum.inr)) β' p.2 (h' p)) ∂μ ∂μ| ≤
      ENNReal.ofReal (C * (ℓ : ℝ) ^ C * A ^ 4 * ((∏ j, B j) * ∏ j, B' j))

/-- Lemma 7.9 (i), first bound, §7.5, for one chain with four corrections: the sum over
the positions, with the weight `1 + |z_3|`, of the difference between the expectation and the sum
over the three pairings `ABAB`, `ABBA`, `AABB`. Proof: as for `Flow.FourPairs.Stmt`. The
operator-valued form allows functionals and data which depend on the positions. -/
def Flow.FourChain.Stmt : Prop :=
  ∃ C : ℕ, ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ (ℓ : ℕ)
    (A : ℝ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace), 1 ≤ ℓ → IsCorrection ℓ A D →
    ∀ (β : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (B : ℝ), 0 ≤ B →
    (∀ (x : Fin 2 → ℤ) (u : SourceSpace), ‖x‖ ≤ 4 * ℓ → (β x u).osc ≤ B * ‖u‖) →
    ∑' p : Fin 3 → Fin 2 → ℤ, ENNReal.ofReal ((1 + ‖latticePoint (p 2)‖) *
      ‖∫ b, chainAt (fun _ => centredAt μ D b) (fun _ => β) (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂μ -
        ∑ᶠ (c : Fin 4 → Bool) (_ : c 0 = false ∧ Fintype.card {i // c i = true} = 2),
          ∫ b, ∫ b', chainAt (pairedAt μ D b b' c) (fun _ => β)
            (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂μ ∂μ‖) ≤
      ENNReal.ofReal (C * (ℓ : ℝ) ^ C * A ^ 4 * B ^ 3)

end PlanarDrift
