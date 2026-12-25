module

public import PlanarDrift.Proofs.Flow.Unfold.Covariance
public import PlanarDrift.Proofs.Flow.Unfold.Expansion

/-! For `Flow.Unfold.Stmt` (§7.6): the sum over the cells `z` of the covariances of the
series, unfolded. All terms are indexed by the cell and two chains; by stationarity the first point
of the first chain may be `0`, and the sums over its position and over the cell turn the functionals
`θ ∫_{□_z} 𝖱̄` into `Ψ_0 = θ ∫ 𝖱̄`. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift.FlowUnfold

open FlowCoup FlowSeries

/-- The hypotheses: the corrections, the bond `R`, and the bounds of the sums. -/
structure Setting (μ : Measure Drift) (Q : ℝ) (ℓ : ℕ) (γ B A M C₀ q : ℝ) (R : Bond ℓ)
    (D : Drift → Op ℓ) : Prop where
  chainBound : Flow.ChainBound.Stmt
  isolated : Flow.Isolated.Stmt
  law : IsDriftLaw μ Q
  side : 1 ≤ ℓ
  corr : IsCorrection ℓ A D
  cor : IsCor μ ℓ A D
  small : ∀ b, Small γ B (2 * A) M C₀ R (centredAt μ D b)
  sums : SumBound ℓ (Bg.weight 1 (1 / 10) M) q
  q_nonneg : 0 ≤ q
  le_half : 2 * A * B * q ≤ 1 / 2

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ} {ℓ : ℕ} {γ B A M C₀ q : ℝ}
  {R : Bond ℓ} {D : Drift → Op ℓ}

/-- The covariance is invariant under translations. -/
theorem covE_shift (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) {m m' : ℕ} (k : Cfg ℓ m m')
    (z : Fin (m + 1) → Pt) (z' : Fin (m' + 1) → Pt) (x : Pt) :
    covE μ D k (fun i => z i + x) (fun i => z' i + x) = covE μ D k z z' := by
  rw [covE_eq H hc, covE_eq H hc, pairE_shift hc, pairE_shift hc]

/-- The term of a chain in the expansion of the value in the cell `z`. -/
noncomputable def cellTerm (μ : Measure Drift) (D : Drift → Op ℓ) (R : Bond ℓ) (γ : ℝ)
    (Φ : Pt → SourceSpace →L[ℝ] ℝ) (x : LocalSpace ℓ) (z : Pt) (a : Chains) (b : Drift) : ℝ :=
  γ ^ a.1 * Φ (z - a.2 0) (chainAt (fun _ => centredAt μ D b) (fun _ => R) a.2 x)

namespace Setting

variable (h : Setting μ Q ℓ γ B A M C₀ q R D)
include h

/-- The bound of a covariance, and its zeros. -/
theorem covQ_bound {m m' : ℕ} (ν ν' : SourceSpace →L[ℝ] ℝ) (x : LocalSpace ℓ) (p : Pos m m') :
    |covQ μ D ⟨ν, fun _ => R, x, ν', fun _ => R, x⟩ p| ≤ ‖ν‖ * ‖ν'‖ *
      (2 * x.osc ^ 2 * (2 * A) ^ (m + m' + 2) * B ^ (m + m') *
        (bondProd (Bg.weight 1 (1 / 10) M) p.fst * bondProd (Bg.weight 1 (1 / 10) M) p.2)) := by
  have s := h.small 0
  have hw (n : ℕ) (z : Fin (n + 1) → Pt) (j : Fin n) :
      0 ≤ B * Bg.weight 1 (1 / 10) M (z j.castSucc - z j.succ) :=
    mul_nonneg s.B_nonneg (FlowCoup.weight_nonneg _ _ _ _)
  refine (abs_covQ_le h.chainBound h.cor ⟨ν, fun _ => R, x, ν', fun _ => R, x⟩ p _ _
    (fun j u => s.bond.osc_le _ u) (hw m _) (fun j u => s.bond.osc_le _ u) (hw m' _)
    le_rfl le_rfl le_rfl le_rfl).trans_eq ?_
  rw [prod_bond, prod_bond]
  ring

/-- The covariances for all pairs of chains, without the functionals. -/
theorem exists_pairs_bound (x : LocalSpace ℓ) : ∃ F : Pairs → ℝ, Summable F ∧ (∀ p, 0 ≤ F p) ∧
    ∀ (ν ν' : SourceSpace →L[ℝ] ℝ) (p : Pairs),
      |covQ μ D ⟨ν, fun _ => R, x, ν', fun _ => R, x⟩ p.2| ≤ ‖ν‖ * ‖ν'‖ * F p := by
  have s := h.small 0
  have hA := s.A_nonneg
  have hB := s.B_nonneg
  obtain ⟨W, hW⟩ : ∃ W : Pairs → ℝ, W = fun p => 2 * x.osc ^ 2 * (2 * A) ^ (p.1.1 + p.1.2 + 2) *
      B ^ (p.1.1 + p.1.2) * (bondProd (Bg.weight 1 (1 / 10) M) p.2.fst *
        bondProd (Bg.weight 1 (1 / 10) M) p.2.2) := ⟨_, rfl⟩
  have hn (p : Pairs) : 0 ≤ W p := by
    rw [hW]
    exact mul_nonneg (by positivity) (mul_nonneg (bondProd_nonneg h.sums.weight _)
      (bondProd_nonneg h.sums.weight _))
  have hi (p : Pairs) : 0 ≤ {p : Pairs | IsLinked ℓ p.2.fst p.2.2}.indicator W p :=
    indicator_nonneg (fun p _ => hn p) p
  refine ⟨{p : Pairs | IsLinked ℓ p.2.fst p.2.2}.indicator W, summable_pairs h.sums h.q_nonneg hA
    hB h.le_half (c := 2 * x.osc ^ 2) (by positivity)
    (fun p hp => indicator_of_notMem (by exact hp) _)
    fun p => ?_, hi, fun ν ν' p => ?_⟩
  · rw [abs_of_nonneg (hi p)]
    refine (indicator_le_self' (fun p _ => hn p) p).trans_eq ?_
    rw [hW]
  · by_cases hp : IsLinked ℓ p.2.fst p.2.2
    · rw [indicator_of_mem (by exact hp), hW]
      exact h.covQ_bound ν ν' x p.2
    · rw [covQ_eq_zero h.isolated h.law h.side h.corr _ _ (Or.inr hp), abs_zero,
        indicator_of_notMem (by exact hp), mul_zero]

theorem summable_covQ (ν ν' : SourceSpace →L[ℝ] ℝ) (x : LocalSpace ℓ) (m m' : ℕ) :
    Summable (covQ (m := m) (m' := m') μ D ⟨ν, fun _ => R, x, ν', fun _ => R, x⟩) := by
  obtain ⟨F, hF, -, h1⟩ := h.exists_pairs_bound x
  exact Summable.of_norm_bounded ((hF.sigma_factor (m, m')).mul_left (‖ν‖ * ‖ν'‖))
    fun p => h1 ν ν' ⟨(m, m'), p⟩

omit [IsProbabilityMeasure μ] in
/-- The value of a functional on a chain is a bounded random variable. -/
theorem abs_chain_le (ν : SourceSpace →L[ℝ] ℝ) (x : LocalSpace ℓ) {m : ℕ} (z : Fin (m + 1) → Pt)
    (b : Drift) : |ν (chainAt (fun _ => centredAt μ D b) (fun _ => R) z x)| ≤
      ‖ν‖ * ((2 * A) ^ (m + 1) * B ^ m * bondProd (Bg.weight 1 (1 / 10) M) z * x.osc) :=
  (ν.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_chainAt_le h.chainBound
    (h.small b).A_nonneg (h.small b).B_nonneg (h.small b).bond (h.small b).op z x) (norm_nonneg _))

theorem chain_aesm (ν : SourceSpace →L[ℝ] ℝ) (x : LocalSpace ℓ) {m : ℕ} (z : Fin (m + 1) → Pt) :
    AEStronglyMeasurable
      (fun b => ν (chainAt (fun _ => centredAt μ D b) (fun _ => R) z x)) μ :=
  (chain_memLp h.chainBound h.cor ν (fun _ => R) z x 1).aestronglyMeasurable

omit [IsProbabilityMeasure μ] in
/-- The weight of a chain is positive. -/
theorem chain_weight_nonneg (x : LocalSpace ℓ) {m : ℕ} (z : Fin (m + 1) → Pt) :
    0 ≤ (2 * A) ^ (m + 1) * B ^ m * bondProd (Bg.weight 1 (1 / 10) M) z * x.osc :=
  mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (h.small 0).A_nonneg _)
    (pow_nonneg (h.small 0).B_nonneg _)) (bondProd_nonneg h.sums.weight z)) (FlowCoup.osc_nonneg x)

variable {Φ : Pt → SourceSpace →L[ℝ] ℝ} {f : Pt → ℝ}

omit [IsProbabilityMeasure μ] in
theorem abs_chain_le_of (hf : ∀ y, ‖Φ y‖ ≤ f y) (x : LocalSpace ℓ) (y : Pt) {m : ℕ}
    (z : Fin (m + 1) → Pt) (b : Drift) :
    |Φ y (chainAt (fun _ => centredAt μ D b) (fun _ => R) z x)| ≤ f y *
      ((2 * A) ^ (m + 1) * B ^ m * bondProd (Bg.weight 1 (1 / 10) M) z * x.osc) :=
  (h.abs_chain_le (Φ y) x z b).trans
    (mul_le_mul_of_nonneg_right (hf y) (h.chain_weight_nonneg x z))

/-- The covariance of the values in two cells is the sum over two chains. -/
theorem hasSum_cells (x : LocalSpace ℓ) (k : ℝ) (hf : ∀ y, ‖Φ y‖ ≤ f y) (sf : Summable f)
    {J : LocalSpace ℓ →L[ℝ] ℝ} (hΦ : ∀ y, Φ y = J.comp (R y)) (z : Pt) :
    HasSum (fun a : Chains × Chains => cov[cellTerm μ D R γ Φ x 0 a.1, cellTerm μ D R γ Φ x z a.2;
      μ]) cov[fun b => k + J (seriesSum γ R (centredAt μ D b) (fun z' => centredAt μ D b z' x) 0),
        fun b => k + J (seriesSum γ R (centredAt μ D b) (fun z' => centredAt μ D b z' x) z); μ]
    := by
  have s := h.small 0
  have f0 (y) : 0 ≤ f y := (norm_nonneg _).trans (hf y)
  have smaj (z : Pt) : Summable fun a : Chains => f (z - a.2 0) * ((2 * A) ^ (a.1 + 1) * B ^ a.1 *
      bondProd (Bg.weight 1 (1 / 10) M) a.2 * x.osc) :=
    ((summable_chains h.sums h.q_nonneg s.A_nonneg s.B_nonneg
      h.le_half (φ := fun y => f (z - y)) (fun y => f0 _)
      ((Equiv.subLeft z).summable_iff.2 sf)).mul_right x.osc).congr fun a => mul_assoc _ _ _
  have bX (z a b) : |cellTerm μ D R γ Φ x z a b| ≤ f (z - a.2 0) * ((2 * A) ^ (a.1 + 1) *
      B ^ a.1 * bondProd (Bg.weight 1 (1 / 10) M) a.2 * x.osc) := by
    rw [cellTerm, abs_mul, abs_of_nonneg (pow_nonneg s.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ s.nonneg s.le_one)).trans
      (h.abs_chain_le_of hf x _ a.2 b)
  have mX (z a) : AEStronglyMeasurable (cellTerm μ D R γ Φ x z a) μ :=
    (h.chain_aesm _ x a.2).const_mul _
  refine hasSum_cov k k (mX 0) (mX z) (bX 0) (bX z) (smaj 0) (smaj z) (fun b => ?_) fun b => ?_
  all_goals
    rw [add_sub_cancel_left]
    refine ((hasSum_seriesSum h.chainBound (h.small b) h.sums h.q_nonneg h.le_half x _).mapL
      J).congr_fun fun a => ?_
    rw [cellTerm, hΦ, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]

/-- The sum over the translations of the two chains turns `Φ` into `Ψ`. -/
theorem hasSum_translations (x : LocalSpace ℓ) {Ψ : SourceSpace →L[ℝ] ℝ} (hf : ∀ y, ‖Φ y‖ ≤ f y)
    (sf : Summable f) (hΨ : ∀ u, HasSum (fun y => Φ y u) (Ψ u)) {m m' : ℕ} (p : Pos m m') :
    HasSum (fun g : Pt × Pt => covQ μ D ⟨Φ (-g.1), fun _ => R, x, Φ g.2, fun _ => R, x⟩ p)
      (covQ μ D ⟨Ψ, fun _ => R, x, Ψ, fun _ => R, x⟩ p) := by
  have sfn : Summable fun y => f (-y) := (Equiv.neg Pt).summable_iff.2 sf
  exact hasSum_cov (μ := μ) 0 0
    (X := fun w b => Φ (-w) (chainAt (fun _ => centredAt μ D b) (fun _ => R) p.fst x))
    (Y := fun v b => Φ v (chainAt (fun _ => centredAt μ D b) (fun _ => R) p.2 x))
    (F := fun b => Ψ (chainAt (fun _ => centredAt μ D b) (fun _ => R) p.fst x))
    (G := fun b => Ψ (chainAt (fun _ => centredAt μ D b) (fun _ => R) p.2 x))
    (fun w => h.chain_aesm _ x _) (fun w => h.chain_aesm _ x _)
    (fun w b => h.abs_chain_le_of hf x (-w) p.fst b) (fun v b => h.abs_chain_le_of hf x v p.2 b)
    (sfn.mul_right _) (sf.mul_right _)
    (fun b => by
      rw [sub_zero]
      exact ((Equiv.neg Pt).hasSum_iff
        (f := fun y => Φ y (chainAt (fun _ => centredAt μ D b) (fun _ => R) p.fst x))).2 (hΨ _))
    fun b => by rw [sub_zero]; exact hΨ _

/-- A term of the expansion after the translation of the first point to `0`. -/
theorem cov_cellTerm (x : LocalSpace ℓ) (p : Pairs) (w v : Pt) :
    cov[cellTerm μ D R γ Φ x 0 (pairsEquiv (p, (w, v))).2.1,
      cellTerm μ D R γ Φ x (pairsEquiv (p, (w, v))).1 (pairsEquiv (p, (w, v))).2.2; μ] =
      γ ^ (p.1.1 + p.1.2) * covQ μ D ⟨Φ (-w), fun _ => R, x, Φ v, fun _ => R, x⟩ p.2 := by
  have e1 : (0 : Pt) - (p.2.fst 0 + w) = -w := by simp [Pos.fst]
  have e2 : v + (p.2.2 0 + w) - (p.2.2 0 + w) = v := by abel
  unfold cellTerm
  simp only [pairsEquiv, Equiv.coe_fn_mk]
  rw [covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc, ← pow_add, covQ,
    ← covE_shift h.chainBound h.cor _ _ _ w, covE]
  conv_rhs => rw [← e1, ← e2]
  rfl

/-- The unfolded sum. `Φ y` is the functional `θ ∫_{□_0} 𝖱̄` for a source at `-y`. -/
theorem unfold_sum (x : LocalSpace ℓ) (k : ℝ) {Ψ : SourceSpace →L[ℝ] ℝ} (hf : ∀ y, ‖Φ y‖ ≤ f y)
    (sf : Summable f) (hΨ : ∀ u, HasSum (fun y => Φ y u) (Ψ u)) {J : LocalSpace ℓ →L[ℝ] ℝ}
    (hΦ : ∀ y, Φ y = J.comp (R y)) :
    HasSum (fun m : ℕ × ℕ => γ ^ (m.1 + m.2) *
        ∑' p : Pos m.1 m.2, covQ μ D ⟨Ψ, fun _ => R, x, Ψ, fun _ => R, x⟩ p)
      (∑' z : Pt, cov[fun b => k + J (seriesSum γ R (centredAt μ D b)
          (fun z' => centredAt μ D b z' x) 0),
        fun b => k + J (seriesSum γ R (centredAt μ D b)
          (fun z' => centredAt μ D b z' x) z); μ]) := by
  have s := h.small 0
  have f0 (y) : 0 ≤ f y := (norm_nonneg _).trans (hf y)
  obtain ⟨G, hG⟩ : ∃ G : Pt × (Chains × Chains) → ℝ, ∀ g, G g =
    cov[cellTerm μ D R γ Φ x 0 g.2.1, cellTerm μ D R γ Φ x g.1 g.2.2; μ] := ⟨_, fun _ => rfl⟩
  have key (p : Pairs) (w v : Pt) : G (pairsEquiv (p, (w, v))) = γ ^ (p.1.1 + p.1.2) *
      covQ μ D ⟨Φ (-w), fun _ => R, x, Φ v, fun _ => R, x⟩ p.2 := by
    rw [hG, h.cov_cellTerm]
  obtain ⟨F, sF, F0, hF⟩ := h.exists_pairs_bound x
  have sfn : Summable fun y => f (-y) := (Equiv.neg Pt).summable_iff.2 sf
  have sG : Summable G := by
    refine pairsEquiv.summable_iff.1 (Summable.of_norm_bounded (sF.mul_of_nonneg
      (sfn.mul_of_nonneg sf (fun y => f0 _) f0) F0 fun y => mul_nonneg (f0 _) (f0 _))
      fun g => ?_)
    obtain ⟨p, w, v⟩ := g
    rw [Function.comp_apply, key, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg s.nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ s.nonneg s.le_one)).trans ?_
    refine (hF _ _ p).trans ?_
    rw [mul_comm (F p)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hf _) (hf _) (norm_nonneg _) (f0 _)) (F0 p)
  have h1 := sG.hasSum.prod_fiberwise fun z =>
    (h.hasSum_cells x k hf sf hΦ z).congr_fun fun a => hG (z, a)
  rw [h1.tsum_eq]
  have h2 := (pairsEquiv.hasSum_iff.2 sG.hasSum).prod_fiberwise fun p : Pairs =>
    ((h.hasSum_translations x hf sf hΨ p.2).mul_left (γ ^ (p.1.1 + p.1.2))).congr_fun
      fun g => key p g.1 g.2
  exact h2.sigma fun m => (h.summable_covQ Ψ Ψ x m.1 m.2).hasSum.mul_left (γ ^ (m.1 + m.2))

end Setting

end PlanarDrift.FlowUnfold
