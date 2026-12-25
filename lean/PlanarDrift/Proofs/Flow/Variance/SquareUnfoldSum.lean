module

public import PlanarDrift.Defs.FlowVariance
public import PlanarDrift.Proofs.Flow.Bonds.Weights
public import PlanarDrift.Proofs.Flow.Unfold.Sum
public import PlanarDrift.Proofs.Flow.Variance.BondProduct
public import PlanarDrift.Proofs.Flow.Variance.SquareUnfoldForm

/-! For `Flow.SquareUnfold.Stmt` (§7.10): the covariance of two series over the chains for the
form `F` of the integral over the cell `□_0`, unfolded. A pair of chains is a pair which starts at
`0` and a translation; by stationarity the translation acts on the outer bonds only, and the sum
over the translations turns `F` into `bondProduct`, the integral over the plane. -/

@[expose] public section

open MeasureTheory Set

namespace PlanarDrift.SquareUnfold

open FlowCoup FlowSeries FlowUnfold

/-- A pair of chains is a pair which starts at `0` and a translation, here with the sign `-1`. -/
def chainsEquiv : Pairs × Pt ≃ Chains × Chains where
  toFun q := (⟨q.1.1.1, fun i => q.1.2.fst i - q.2⟩, ⟨q.1.1.2, fun i => q.1.2.2 i - q.2⟩)
  invFun z := (⟨(z.1.1, z.2.1), (fun i => z.1.2 i.succ - z.1.2 0, fun i => z.2.2 i - z.1.2 0)⟩,
    -z.1.2 0)
  left_inv := by
    rintro ⟨⟨⟨m, m'⟩, ⟨p, p'⟩⟩, w⟩
    simp [Pos.fst]
  right_inv := by
    rintro ⟨⟨m, a⟩, ⟨m', a'⟩⟩
    have h := (anchor m).right_inv a
    refine Prod.ext (congrArg (Sigma.mk m) ?_) (congrArg (Sigma.mk m') (funext fun i => by simp))
    rw [← h]
    funext i
    simp [Pos.fst, anchor]

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ} {ℓ : ℕ} {γ B A M C₀ q : ℝ}
  {R : Bond ℓ} {D : Drift → Op ℓ}

/-- The value of a chain of centred corrections. -/
noncomputable def val (μ : Measure Drift) (D : Drift → Op ℓ) (R : Bond ℓ) (x : LocalSpace ℓ)
    (a : Chains) (b : Drift) : SourceSpace :=
  chainAt (fun _ => centredAt μ D b) (fun _ => R) a.2 x

/-- The form `F(𝖱(y)u, 𝖱(y-x)u')`, the contribution of the cell `y` to `bondProduct`. -/
noncomputable def cellForm (F : LocalSpace ℓ →L[ℝ] LocalSpace ℓ →L[ℝ] ℝ) (R : Bond ℓ) (x y : Pt) :
    SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ :=
  F.bilinearComp (R y) (R (y - x))

/-- The form `bondProduct` as a sum of bounded forms. -/
theorem exists_bondForm (hℓ : 1 ≤ ℓ) (hM : 1 ≤ M) (hB : 0 ≤ B) (hR : IsBond B (1 / 10) M R)
    {F : LocalSpace ℓ →L[ℝ] LocalSpace ℓ →L[ℝ] ℝ} (hF : ∀ w w', F w w' = cellProduct w w')
    (x : Pt) : ∃ (G : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ) (f : Pt → ℝ), Summable f ∧
      (∀ y, ‖cellForm F R x y‖ ≤ f y) ∧
      (∀ u u', HasSum (fun y => cellForm F R x y u u') (G u u')) ∧
      ∀ u u', G u u' = bondProduct R R x u u' := by
  have hw (y : Pt) : B * Bg.weight 0 (1 / 10) M y ≤ B :=
    mul_le_of_le_one_right hB (FlowBonds.weight_le_one (by norm_num) (by linarith) y)
  obtain ⟨c, hc⟩ := Bg.LatticeSum.proof (1 / 10) (by norm_num)
  have h0 : 0 ≤ ‖F‖ := ContinuousLinearMap.opNorm_nonneg F
  have hG (y : Pt) : ‖cellForm F R x y‖ ≤ ‖F‖ * (B * Bg.weight 0 (1 / 10) M y * B) := by
    have h1 : 0 ≤ B * Bg.weight 0 (1 / 10) M y := (norm_nonneg _).trans (hR.norm_le y)
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u u' => ?_
    have h2 : ‖R y u‖ ≤ B * Bg.weight 0 (1 / 10) M y * ‖u‖ :=
      (R y).le_of_opNorm_le (hR.norm_le y) u
    have h3 : ‖R (y - x) u'‖ ≤ B * ‖u'‖ :=
      (R (y - x)).le_of_opNorm_le ((hR.norm_le _).trans (hw _)) u'
    calc ‖F (R y u) (R (y - x) u')‖
        ≤ ‖F‖ * (B * Bg.weight 0 (1 / 10) M y * ‖u‖ * (B * ‖u'‖)) := norm_form_le le_rfl h2 h3
      _ = _ := by ring
  have sf : Summable fun y => ‖F‖ * (B * Bg.weight 0 (1 / 10) M y * B) :=
    (((hc M 0 hM).1.mul_left B).mul_right B).mul_left ‖F‖
  obtain ⟨c', hc'⟩ := Flow.BondProduct.proof
  obtain ⟨h1, G, h2, -⟩ := hc' ℓ M B B R R hℓ hM hR hR x
  refine ⟨G, fun y => ‖F‖ * (B * Bg.weight 0 (1 / 10) M y * B), sf, hG, fun u u' => ?_, h2⟩
  rw [h2]
  exact (h1 u u').hasSum.congr_fun fun y => hF _ _

omit [IsProbabilityMeasure μ] in
/-- The covariance with bonds and factors before the random sources. -/
theorem formCov_cell (F : LocalSpace ℓ →L[ℝ] LocalSpace ℓ →L[ℝ] ℝ) (R : Bond ℓ) (x y : Pt)
    {U V : Drift → SourceSpace} (iU : Integrable U μ) (iV : Integrable V μ) (a a' : ℝ) :
    formCov μ F (fun b => a • R y (U b)) (fun b => a' • R (y - x) (V b)) =
      a * a' * formCov μ (cellForm F R x y) U V := by
  have e1 : ∫ b, a • R y (U b) ∂μ = a • R y (∫ b, U b ∂μ) := by
    rw [integral_smul, (R y).integral_comp_comm iU]
  have e2 : ∫ b, a' • R (y - x) (V b) ∂μ = a' • R (y - x) (∫ b, V b ∂μ) := by
    rw [integral_smul, (R (y - x)).integral_comp_comm iV]
  have e3 (u u' : SourceSpace) : F (a • R y u) (a' • R (y - x) u') =
      a * a' * cellForm F R x y u u' := by
    simp only [cellForm, map_smul, smul_apply, smul_eq_mul, ContinuousLinearMap.bilinearComp_apply]
    ring
  unfold formCov
  simp only [e1, e2, e3, integral_const_mul]
  ring

/-- The covariance of two chains for `bondProduct`. -/
noncomputable def pairCov (μ : Measure Drift) (D : Drift → Op ℓ) (R : Bond ℓ) (x : LocalSpace ℓ)
    (p : Pairs) : ℝ :=
  productCov μ R (p.2.2 0) (val μ D R x ⟨p.1.1, p.2.fst⟩) (val μ D R x ⟨p.1.2, p.2.2⟩)

section

variable (h : Setting μ Q ℓ γ B A M C₀ q R D)
include h

omit [IsProbabilityMeasure μ] in
theorem val_aesm (x : LocalSpace ℓ) (a : Chains) : AEStronglyMeasurable (val μ D R x a) μ :=
  (apply_stronglyMeasurable (chain_stronglyMeasurable a.1 (fun b j => centredAt μ D b (a.2 j))
    (fun j => R (a.2 j.castSucc - a.2 j.succ)) fun j => h.cor.meas (a.2 j))
      x).aestronglyMeasurable

omit [IsProbabilityMeasure μ] in
theorem norm_val_le (x : LocalSpace ℓ) (a : Chains) (b : Drift) : ‖val μ D R x a b‖ ≤
    (2 * A) ^ (a.1 + 1) * B ^ a.1 * bondProd (Bg.weight 1 (1 / 10) M) a.2 * x.osc :=
  norm_chainAt_le h.chainBound (h.small b).A_nonneg (h.small b).B_nonneg (h.small b).bond
    (h.small b).op a.2 x

theorem val_integrable (x : LocalSpace ℓ) (a : Chains) : Integrable (val μ D R x a) μ :=
  Integrable.of_bound (val_aesm h x a) _ (.of_forall (norm_val_le h x a))

omit [IsProbabilityMeasure μ] in
/-- Stationarity: a translation of both chains does not change the covariance. -/
theorem formCov_shift (G : SourceSpace →L[ℝ] SourceSpace →L[ℝ] ℝ) (x : LocalSpace ℓ)
    (a a' : Chains) (y : Pt) :
    formCov μ G (val μ D R x ⟨a.1, fun i => a.2 i - y⟩) (val μ D R x ⟨a'.1, fun i => a'.2 i - y⟩) =
      formCov μ G (val μ D R x a) (val μ D R x a') := by
  have key (a : Chains) : ∀ᵐ b ∂μ, val μ D R x a (Drift.shift (latticePoint (-y)) b) =
      val μ D R x ⟨a.1, fun i => a.2 i - y⟩ b := by
    filter_upwards [(h.cor.shift (-y)).2] with b hb
    simp only [val, chainAt, hb, sub_sub_sub_cancel_right, ← sub_eq_add_neg]
  exact formCov_comp G ⟨(Drift.continuous_shift _).measurable, (h.cor.shift (-y)).1⟩
    (val_aesm h x a) (val_aesm h x a') (key a) (key a')

omit [IsProbabilityMeasure μ] in
/-- The bounds of the terms of the series over the chains are summable. -/
theorem summable_bound (x : LocalSpace ℓ) : Summable fun a : Chains =>
    B * Bg.weight 0 (1 / 10) M (0 - a.2 0) * ((2 * A) ^ (a.1 + 1) * B ^ a.1 *
      bondProd (Bg.weight 1 (1 / 10) M) a.2 * x.osc) := by
  have s := h.small 0
  exact ((summable_chains h.sums h.q_nonneg s.A_nonneg s.B_nonneg h.le_half
    (φ := fun y => B * Bg.weight 0 (1 / 10) M (0 - y))
    (fun y => mul_nonneg s.B_nonneg (FlowCoup.weight_nonneg _ _ _ _))
    ((summable_weight s.one_le 0).mul_left B)).mul_right x.osc).congr fun a => mul_assoc _ _ _

omit [IsProbabilityMeasure μ] in
theorem norm_term_le (x : LocalSpace ℓ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (a : Chains)
    (b : Drift) : ‖t ^ a.1 • R (0 - a.2 0) (val μ D R x a b)‖ ≤
      B * Bg.weight 0 (1 / 10) M (0 - a.2 0) * ((2 * A) ^ (a.1 + 1) * B ^ a.1 *
        bondProd (Bg.weight 1 (1 / 10) M) a.2 * x.osc) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg t0 _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ t0 t1)).trans ?_
  have h1 := (h.small 0).bond.norm_le (0 - a.2 0)
  exact ((R (0 - a.2 0)).le_opNorm _).trans (mul_le_mul h1 (norm_val_le h x a b) (norm_nonneg _)
    ((norm_nonneg _).trans h1))

omit [IsProbabilityMeasure μ] in
/-- The series is a bounded random datum. -/
theorem series_bound (x : LocalSpace ℓ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {V : Drift → LocalSpace ℓ}
    (hV : ∀ b, HasSum (fun a : Chains => t ^ a.1 • R (0 - a.2 0) (val μ D R x a b)) (V b)) :
    (∀ b, ‖V b‖ ≤ ∑' a : Chains, B * Bg.weight 0 (1 / 10) M (0 - a.2 0) *
      ((2 * A) ^ (a.1 + 1) * B ^ a.1 * bondProd (Bg.weight 1 (1 / 10) M) a.2 * x.osc)) ∧
      AEStronglyMeasurable V μ := by
  refine ⟨fun b => ?_, ?_⟩
  · rw [← (hV b).tsum_eq]
    exact tsum_of_norm_bounded (summable_bound h x).hasSum fun a => norm_term_le h x t0 t1 a b
  · exact aestronglyMeasurable_of_tendsto_ae (u := (Filter.atTop : Filter (Finset Chains)))
      (f := fun s b => ∑ a ∈ s, t ^ a.1 • R (0 - a.2 0) (val μ D R x a b))
      (fun s => Finset.aestronglyMeasurable_fun_sum s fun a _ =>
        (t ^ a.1 • R (0 - a.2 0)).continuous.comp_aestronglyMeasurable (val_aesm h x a))
      (.of_forall hV)

/-- The unfolded sum, for any factor `t` in `[0,1]`. -/
theorem hasSum_pairs {F : LocalSpace ℓ →L[ℝ] LocalSpace ℓ →L[ℝ] ℝ}
    (hF : ∀ w w', F w w' = cellProduct w w') (x : LocalSpace ℓ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {V : Drift → LocalSpace ℓ}
    (hV : ∀ b, HasSum (fun a : Chains => t ^ a.1 • R (0 - a.2 0) (val μ D R x a b)) (V b)) :
    HasSum (fun p : Pairs => t ^ (p.1.1 + p.1.2) * pairCov μ D R x p) (formCov μ F V V) := by
  have s := h.small 0
  have mX (a : Chains) : AEStronglyMeasurable
      (fun b => t ^ a.1 • R (0 - a.2 0) (val μ D R x a b)) μ :=
    (t ^ a.1 • R (0 - a.2 0)).continuous.comp_aestronglyMeasurable (val_aesm h x a)
  have h1 := hasSum_formCov F mX mX (norm_term_le h x t0 t1) (norm_term_le h x t0 t1)
    (summable_bound h x) (summable_bound h x) hV hV
  refine (chainsEquiv.hasSum_iff.2 h1).prod_fiberwise fun p => ?_
  obtain ⟨G, f, sf, hf, hG, hG'⟩ := exists_bondForm h.side s.one_le s.B_nonneg s.bond hF (p.2.2 0)
  have h2 := (hasSum_formCov_form hf sf hG (val_aesm h x ⟨p.1.1, p.2.fst⟩)
    (val_aesm h x ⟨p.1.2, p.2.2⟩) (norm_val_le h x _) (norm_val_le h x _)).mul_left
      (t ^ (p.1.1 + p.1.2))
  have e : formCov μ G (val μ D R x ⟨p.1.1, p.2.fst⟩) (val μ D R x ⟨p.1.2, p.2.2⟩) =
      pairCov μ D R x p := by
    simp only [formCov, hG', pairCov, productCov]
  rw [e] at h2
  refine h2.congr_fun fun y => ?_
  rw [← formCov_shift h _ x ⟨p.1.1, p.2.fst⟩ ⟨p.1.2, p.2.2⟩ y, pow_add,
    ← formCov_cell F R _ y (val_integrable h x _) (val_integrable h x _)]
  have e1 : (0 : Pt) - (p.2.fst 0 - y) = y := by simp [Pos.fst]
  have e2 : (0 : Pt) - (p.2.2 0 - y) = y - p.2.2 0 := by abel
  simp only [Function.comp_apply, chainsEquiv, Equiv.coe_fn_mk, e1, e2]

/-- The sums over the positions converge absolutely. -/
theorem summable_pairCov {F : LocalSpace ℓ →L[ℝ] LocalSpace ℓ →L[ℝ] ℝ}
    (hF : ∀ w w', F w w' = cellProduct w w') (x : LocalSpace ℓ) : Summable (pairCov μ D R x) := by
  have h1 := hasSum_pairs h hF x zero_le_one le_rfl fun b =>
    (Summable.of_norm_bounded (summable_bound h x) fun a =>
      norm_term_le h x zero_le_one le_rfl a b).hasSum
  simpa using h1.summable

end

end PlanarDrift.SquareUnfold
