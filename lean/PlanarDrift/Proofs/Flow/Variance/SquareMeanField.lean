module

public import PlanarDrift.Proofs.Flow.Unfold.Expansion
public import PlanarDrift.Proofs.Flow.Diffusivity.Reflect
public import PlanarDrift.Proofs.Flow.Clusters.ChainBound

/-! For `Flow.SquareMean.Stmt` (Step 1 of Proposition 7.14, §7.10): the expectation of the series
around the mean resolvent is `∑_y 𝖱̄(y) f`, where the source `f` is the sum over all chains with the
first point `0` of their expectations; and `f` is odd, by the reflection `x ↦ -x` (P3). -/

public section

open MeasureTheory Set

namespace PlanarDrift.SquareMean

open FlowCoup FlowSeries FlowUnfold
open FlowDiff (Cor Refl refl)

/-- The positions of a chain of any length with the first point `0`. -/
abbrev Rooted := Σ m : ℕ, Fin m → Pt

/-- The expectation of a chain with the first point `0`, applied to `x`. -/
@[expose] noncomputable def meanChain {ℓ : ℕ} (μ : Measure Drift) (D : Drift → Op ℓ) (R : Bond ℓ)
    (γ : ℝ) (x : LocalSpace ℓ) (a : Rooted) : SourceSpace :=
  γ ^ a.1 • (∫ b, chainAt (fun _ => centredAt μ D b) (fun _ => R)
    (Fin.cons 0 a.2 : Fin (a.1 + 1) → Pt) ∂μ) x

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {γ B A M C₀ q : ℝ} {R : Bond ℓ}
  {D : Drift → Op ℓ}

theorem integrable_chainAt (hc : Cor μ ℓ A D) {m : ℕ} (z : Fin (m + 1) → Pt) :
    Integrable (fun b => chainAt (fun _ => centredAt μ D b) (fun _ => R) z) μ := by
  refine FlowDiff.integrable_of_oscBd (N := (2 * A) ^ (m + 1) *
    ∏ j : Fin m, ‖R (z j.castSucc - z j.succ)‖) ?_ (hc.measurable_chainAt _ z) fun b => ?_
  · have := hc.two_nonneg
    positivity
  · exact FlowDiff.oscBd_chain hc.two_nonneg (fun j => hc.bound b _) (fun j => norm_nonneg _)
      fun j u => (FlowBonds.osc_le_norm _).trans ((R _).le_opNorm u)

/-- The size of the expectation of a chain. -/
theorem norm_meanChain_le (h : ∀ b, Small γ B (2 * A) M C₀ R (centredAt μ D b))
    (hc : Cor μ ℓ A D) (x : LocalSpace ℓ) (a : Rooted) :
    ‖meanChain μ D R γ x a‖ ≤ (2 * A) ^ (a.1 + 1) * B ^ a.1 *
      bondProd (Bg.weight 1 (1 / 10) M) (Fin.cons 0 a.2 : Fin (a.1 + 1) → Pt) * x.osc := by
  have s := h 0
  rw [meanChain, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg s.nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.nonneg s.le_one)).trans ?_
  rw [ContinuousLinearMap.integral_apply (integrable_chainAt hc _)]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun b =>
    norm_chainAt_le Flow.ChainBound.proof (h b).A_nonneg (h b).B_nonneg (h b).bond (h b).op
      (Fin.cons 0 a.2 : Fin (a.1 + 1) → Pt) x)

/-- The expectation of the series: the sum over the first point of a chain gives `∑_y 𝖱̄(y)`. -/
theorem integral_series (h : ∀ b, Small γ B (2 * A) M C₀ R (centredAt μ D b)) (hc : Cor μ ℓ A D)
    (hS : SumBound ℓ (Bg.weight 1 (1 / 10) M) q) (hq : 0 ≤ q) (hs : 2 * A * B * q ≤ 1 / 2)
    (x : LocalSpace ℓ) (hf : Summable (meanChain μ D R γ x)) :
    Integrable (fun b => seriesSum γ R (centredAt μ D b) (fun z' => centredAt μ D b z' x) 0) μ ∧
    ∫ b, seriesSum γ R (centredAt μ D b) (fun z' => centredAt μ D b z' x) 0 ∂μ =
      ∑' y, R y (∑' a, meanChain μ D R γ x a) := by
  have s := h 0
  have hB := s.B_nonneg
  have hA := s.A_nonneg
  set X : Chains → Drift → LocalSpace ℓ := fun a b =>
    γ ^ a.1 • R (0 - a.2 0) (chainAt (fun _ => centredAt μ D b) (fun _ => R) a.2 x) with hX
  set G : Chains → ℝ := fun a => B * Bg.weight 0 (1 / 10) M (0 - a.2 0) *
    ((2 * A) ^ (a.1 + 1) * B ^ a.1 * bondProd (Bg.weight 1 (1 / 10) M) a.2) * x.osc with hG
  have sG : Summable G := (summable_chains hS hq hA hB hs
    (φ := fun y => B * Bg.weight 0 (1 / 10) M (0 - y))
    (fun y => mul_nonneg hB (FlowCoup.weight_nonneg _ _ _ _))
    ((summable_weight s.one_le 0).mul_left B)).mul_right x.osc
  have bX (a b) : ‖X a b‖ ≤ G a := by
    rw [hX, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg s.nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.nonneg s.le_one)).trans ?_
    refine ((R (0 - a.2 0)).le_of_opNorm_le (s.bond.norm_le _) _).trans ?_
    exact (mul_le_mul_of_nonneg_left (norm_chainAt_le Flow.ChainBound.proof hA hB s.bond
      (h b).op a.2 x) (mul_nonneg hB (FlowCoup.weight_nonneg _ _ _ _))).trans_eq
        (by simp only [hG]; ring)
  have iX (a) : ∫ b, X a b ∂μ = γ ^ a.1 • R (0 - a.2 0)
      ((∫ b, chainAt (fun _ => centredAt μ D b) (fun _ => R) a.2 ∂μ) x) := by
    simp only [hX]
    rw [integral_smul]
    congr 1
    exact ((R (0 - a.2 0)).comp (ContinuousLinearMap.apply ℝ SourceSpace x)).integral_comp_comm
      (integrable_chainAt hc a.2)
  have mX (a) : AEStronglyMeasurable (X a) μ := by
    have h1 := (integrable_chainAt (R := R) hc a.2).aestronglyMeasurable
    exact (((R (0 - a.2 0)).comp
      (ContinuousLinearMap.apply ℝ SourceSpace x)).continuous.comp_aestronglyMeasurable
        h1).const_smul (γ ^ a.1)
  have hsum (b) := hasSum_seriesSum Flow.ChainBound.proof (h b) hS hq hs x 0
  have hI : HasSum (fun a => ∫ b, X a b ∂μ)
      (∫ b, seriesSum γ R (centredAt μ D b) (fun z' => centredAt μ D b z' x) 0 ∂μ) :=
    hasSum_integral_of_dominated_convergence (fun a _ => G a) mX
      (fun a => .of_forall fun b => bX a b) (.of_forall fun _ => sG) (integrable_const _)
      (.of_forall hsum)
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae
    (u := (Filter.atTop : Filter (Finset Chains))) (f := fun s b => ∑ a ∈ s, X a b)
    (fun s => Finset.aestronglyMeasurable_fun_sum s fun a _ => mX a) (.of_forall hsum))
    (∑' a, G a) (.of_forall fun b => ?_), ?_⟩
  · rw [← (hsum b).tsum_eq]
    exact tsum_of_norm_bounded sG.hasSum fun a => bX a b
  -- a chain is a chain which starts at `0` and a translation
  have e (a : Rooted) (w : Pt) : ∫ b, X (anchorAll (a, w)) b ∂μ =
      R (-w) (meanChain μ D R γ x a) := by
    have h1 := hc.integral_shift (fun _ => R) (Fin.cons 0 a.2 : Fin (a.1 + 1) → Pt) w
    rw [iX, meanChain, map_smul]
    change γ ^ a.1 • R (0 - (0 + w)) ((∫ b, chainAt (fun _ => centredAt μ D b) (fun _ => R)
      (fun j => (Fin.cons 0 a.2 : Fin (a.1 + 1) → Pt) j + w) ∂μ) x) = _
    rw [h1, zero_add, zero_sub]
  have h2 := ((Equiv.prodComm Pt Rooted).trans anchorAll).hasSum_iff.2 hI
  have h3 := h2.prod_fiberwise (g := fun w => R (-w) (∑' a, meanChain μ D R γ x a)) fun w =>
    (hf.hasSum.mapL (R (-w))).congr_fun fun a => e a w
  rw [← h3.tsum_eq]
  exact (Equiv.neg Pt).tsum_eq fun y => R y (∑' a, meanChain μ D R γ x a)

/-! ### The reflection -/

section

variable {Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {Ss : SourceSpace →L[ℝ] SourceSpace}

omit [IsProbabilityMeasure μ] in
theorem chain_refl : ∀ (m : ℕ) (E E' : Fin (m + 1) → Op ℓ)
    (β β' : Fin m → SourceSpace →L[ℝ] LocalSpace ℓ), (∀ j, (E j).comp Sd = Ss.comp (E' j)) →
    (∀ j, (β j).comp Ss = Sd.comp (β' j)) → (chain m E β).comp Sd = Ss.comp (chain m E' β')
  | 0, _, _, _, _, hE, _ => hE 0
  | m + 1, E, E', β, β', hE, hβ => by
      have h1 := chain_refl m (Fin.tail E) (Fin.tail E') (Fin.tail β) (Fin.tail β')
        (fun j => hE j.succ) fun j => hβ j.succ
      simp only [chain]
      rw [ContinuousLinearMap.comp_assoc, h1, ← ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc (E 0), hβ 0, ← ContinuousLinearMap.comp_assoc (E 0), hE 0]
      simp only [ContinuousLinearMap.comp_assoc]

/-- The expectation of a chain and the reflection. -/
theorem integral_chain_refl {Q : ℝ} (hμ : IsDriftLaw μ Q) (hc : Cor μ ℓ A D)
    (hr : ∀ b z, (centredAt μ D (Drift.conj refl b) z).comp Sd = Ss.comp (centredAt μ D b (-z)))
    (hR : ∀ x, (R x).comp Ss = Sd.comp (R (-x))) {m : ℕ} (z : Fin (m + 1) → Pt) :
    (∫ b, chainAt (fun _ => centredAt μ D b) (fun _ => R) z ∂μ).comp Sd =
      Ss.comp (∫ b, chainAt (fun _ => centredAt μ D b) (fun _ => R) (-z) ∂μ) := by
  obtain ⟨h1, h2⟩ := FlowDiff.integral_conj hμ (integrable_chainAt (R := R) hc z)
  rw [← h2, FlowDiff.integral_comp_right h1,
    FlowDiff.integral_comp_left (integrable_chainAt hc (-z))]
  refine integral_congr_ae (.of_forall fun b => ?_)
  refine chain_refl m _ _ _ _ (fun j => hr b (z j)) fun j => ?_
  rw [hR]
  congr 2
  simp only [Pi.neg_apply]
  abel

/-- The sum of the expectations of the chains is odd. -/
theorem sum_refl {Q : ℝ} (hμ : IsDriftLaw μ Q) (hc : Cor μ ℓ A D)
    (hr : ∀ b z, (centredAt μ D (Drift.conj refl b) z).comp Sd = Ss.comp (centredAt μ D b (-z)))
    (hR : ∀ x, (R x).comp Ss = Sd.comp (R (-x))) {x : LocalSpace ℓ} (hx : Sd x = -x)
    (hf : Summable (meanChain μ D R γ x)) :
    Ss (∑' a, meanChain μ D R γ x a) = -∑' a, meanChain μ D R γ x a := by
  let i : Rooted ≃ Rooted := Equiv.sigmaCongrRight fun m => Equiv.neg (Fin m → Pt)
  rw [Ss.map_tsum hf, ← tsum_neg, ← i.tsum_eq fun a => -meanChain μ D R γ x a]
  refine tsum_congr fun a => ?_
  have h1 := congrArg (fun S : Op ℓ => S x)
    (integral_chain_refl hμ hc hr hR (-(Fin.cons 0 a.2 : Fin (a.1 + 1) → Pt)))
  simp only [ContinuousLinearMap.comp_apply, hx, map_neg, neg_neg] at h1
  have h2 : (Fin.cons 0 (-a.2) : Fin (a.1 + 1) → Pt) = -(Fin.cons 0 a.2 : Fin (a.1 + 1) → Pt) := by
    funext j
    induction j using Fin.cases <;> simp
  change Ss (meanChain μ D R γ x a) = -(γ ^ a.1 • (∫ b, chainAt (fun _ => centredAt μ D b)
    (fun _ => R) (Fin.cons 0 (-a.2) : Fin (a.1 + 1) → Pt) ∂μ) x)
  rw [h2, meanChain, map_smul, ← h1, smul_neg]

end

end PlanarDrift.SquareMean
