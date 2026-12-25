module

public import PlanarDrift.Defs.Flow
public import PlanarDrift.Proofs.Flow.Units.Cell
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Proofs.Model.Covariance.CovInt

/-! The law of `b(s ·)`, for `Flow.Units` (§7.1, §7.2): it has finite range for every real
`s ≥ 1`, and for an integer `s ≥ 1` it satisfies (P1)–(P4) with `Q / s²`. The map `b ↦ b(s ·)` of
the space of drifts is invertible, so integrals for the new law are integrals for `μ` without a
condition on measurability. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowUnits

/-! ### Shifts and dilations of drifts -/

/-- The canonical representative of a shifted drift is the shifted representative, everywhere. -/
theorem shift_apply (z : Plane) (b : Drift) (x : Plane) : Drift.shift z b x = b (x + z) := by
  have h : (Drift.shift z b).average x = b.average (x + z) := by
    funext n
    have h1 : ((Drift.shift z b).toLp : Plane → Plane) =ᵐ[volume] fun y => b.toLp (y + z) :=
      (Drift.shift z b).value_ae_eq.symm.trans ((Drift.shift_ae_eq b z).trans
        ((measurePreserving_add_right volume z).quasiMeasurePreserving.ae b.value_ae_eq))
    have h2 := (measurePreserving_add_right volume z).setIntegral_preimage_emb
      (MeasurableEquiv.addRight z).measurableEmbedding (fun y => b.toLp y)
      (Metric.closedBall (x + z) (1 / ((n : ℝ) + 1)))
    have h3 : (fun y => y + z) ⁻¹' Metric.closedBall (x + z) (1 / ((n : ℝ) + 1)) =
        Metric.closedBall x (1 / ((n : ℝ) + 1)) := by
      ext y
      simp [Metric.mem_closedBall]
    rw [h3] at h2
    rw [Drift.average, Drift.average, setAverage_eq, setAverage_eq,
      integral_congr_ae (ae_restrict_of_ae h1), h2, measureReal_def, measureReal_def,
      Measure.addHaar_closedBall_center, Measure.addHaar_closedBall_center volume (x + z)]
  unfold Drift.value
  rw [h]

theorem ae_smul {p : Plane → Prop} (h : ∀ᵐ x, p x) {s : ℝ} (hs : s ≠ 0) :
    ∀ᵐ x : Plane, p (s • x) := by
  rw [ae_iff] at h ⊢
  have h1 := Measure.addHaar_preimage_smul (volume : Measure Plane) hs {x | ¬p x}
  rw [h, mul_zero] at h1
  exact h1

private theorem dilate_dilate {s t : ℝ} (hs : s ≠ 0) (hst : t * s = 1) (b : Drift) :
    Drift.dilate s (Drift.dilate t b) = b := by
  refine Drift.ext_ae ?_
  filter_upwards [Drift.dilate_ae_eq (Drift.dilate t b) s,
    ae_smul (Drift.dilate_ae_eq b t) hs] with x h1 h2
  rw [h1, h2, smul_smul, hst, one_smul]

/-- The map `b ↦ b(s ·)`, `s ≠ 0`, is an isomorphism of the space of drifts. -/
noncomputable def dilateEquiv (s : ℝ) (hs : s ≠ 0) : Drift ≃ᵐ Drift where
  toFun := Drift.dilate s
  invFun := Drift.dilate s⁻¹
  left_inv := dilate_dilate (inv_ne_zero hs) (mul_inv_cancel₀ hs)
  right_inv := dilate_dilate hs (inv_mul_cancel₀ hs)
  measurable_toFun := (Drift.continuous_dilate hs).measurable
  measurable_invFun := (Drift.continuous_dilate (inv_ne_zero hs)).measurable

private theorem shift_shift (z : Plane) (b : Drift) :
    Drift.shift z (Drift.shift (-z) b) = b :=
  Drift.ext_ae (.of_forall fun x => by rw [shift_apply, shift_apply, add_neg_cancel_right])

/-- The shifts are isomorphisms of the space of drifts. -/
noncomputable def shiftEquiv (z : Plane) : Drift ≃ᵐ Drift where
  toFun := Drift.shift z
  invFun := Drift.shift (-z)
  left_inv b := by
    have h := shift_shift (-z) b
    rwa [neg_neg] at h
  right_inv := shift_shift z
  measurable_toFun := (Drift.continuous_shift z).measurable
  measurable_invFun := (Drift.continuous_shift (-z)).measurable

theorem shiftEquiv_coe (z : Plane) : ⇑(shiftEquiv z) = Drift.shift z := by rfl

theorem cov_dilate (μ : Measure Drift) {s : ℝ} (hs : s ≠ 0) (X Y : Drift → ℝ) :
    cov[X, Y; μ.map (Drift.dilate s)] =
      cov[fun b => X (Drift.dilate s b), fun b => Y (Drift.dilate s b); μ] :=
  covariance_map_equiv X Y (dilateEquiv s hs)

theorem lintegral_dilate (μ : Measure Drift) {s : ℝ} (hs : s ≠ 0) (X : Drift → ℝ≥0∞) :
    ∫⁻ b, X b ∂(μ.map (Drift.dilate s)) = ∫⁻ b, X (Drift.dilate s b) ∂μ :=
  lintegral_map_equiv X (dilateEquiv s hs)

theorem lintegral_shift {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q) (k : Fin 2 → ℤ)
    (X : Drift → ℝ≥0∞) : ∫⁻ b, X (Drift.shift (latticePoint k) b) ∂μ = ∫⁻ b, X b ∂μ := by
  have h := lintegral_map_equiv (μ := μ) X (shiftEquiv (latticePoint k))
  rw [shiftEquiv_coe, hμ.stationary k] at h
  exact h.symm

theorem cov_shift {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q) (k : Fin 2 → ℤ)
    (X Y : Drift → ℝ) : cov[fun b => X (Drift.shift (latticePoint k) b),
      fun b => Y (Drift.shift (latticePoint k) b); μ] = cov[X, Y; μ] := by
  have h := covariance_map_equiv (μ := μ) X Y (shiftEquiv (latticePoint k))
  rw [shiftEquiv_coe, hμ.stationary k] at h
  exact h.symm

/-! ### Finite range -/

private theorem cut_dilate {s : ℝ} (hs : s ≠ 0) {U : Set Plane} (hU : MeasurableSet U)
    (b : Drift) : Drift.cut U (Drift.dilate s b) =
      Drift.dilate s (Drift.cut ((fun x => s⁻¹ • x) ⁻¹' U) b) := by
  have hW : MeasurableSet ((fun x : Plane => s⁻¹ • x) ⁻¹' U) :=
    hU.preimage (measurable_const_smul _)
  refine Drift.ext_ae ?_
  filter_upwards [Drift.cut_ae_eq (Drift.dilate s b) hU, Drift.dilate_ae_eq b s,
    Drift.dilate_ae_eq (Drift.cut ((fun x => s⁻¹ • x) ⁻¹' U) b) s,
    ae_smul (Drift.cut_ae_eq b hW) hs] with x h1 h2 h3 h4
  rw [h1, h3, h4]
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, h2, indicator_of_mem]
    rwa [mem_preimage, inv_smul_smul₀ hs]
  · rw [indicator_of_notMem hx, indicator_of_notMem]
    rwa [mem_preimage, inv_smul_smul₀ hs]

private theorem preimage_sigma {s : ℝ} (hs : s ≠ 0) {U : Set Plane} (hU : MeasurableSet U)
    {A : Set Drift} (hA : MeasurableSet[Drift.sigma U] A) :
    MeasurableSet[Drift.sigma ((fun x => s⁻¹ • x) ⁻¹' U)] (Drift.dilate s ⁻¹' A) := by
  obtain ⟨t, ht, rfl⟩ := hA
  refine ⟨Drift.dilate s ⁻¹' t, (Drift.continuous_dilate hs).measurable ht, ?_⟩
  ext b
  simp only [mem_preimage, cut_dilate hs hU]

/-- The law of `b(s ·)` has finite range, `s ≥ 1`. -/
theorem finiteRange_dilate {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q) {s : ℝ}
    (hs : 1 ≤ s) : FiniteRange (μ.map (Drift.dilate s)) := by
  have hs0 : 0 < s := one_pos.trans_le hs
  intro U V hU hV hd
  have hm : Measurable (Drift.dilate s) := (Drift.continuous_dilate hs0.ne').measurable
  have h := hμ.independent ((fun x => s⁻¹ • x) ⁻¹' U) ((fun x => s⁻¹ • x) ⁻¹' V)
    (hU.preimage (continuous_const_smul _)) (hV.preimage (continuous_const_smul _))
    fun x hx y hy => by
      have h1 := hd _ hx _ hy
      rw [dist_smul₀, Real.norm_of_nonneg (by positivity)] at h1
      exact h1.trans (mul_le_of_le_one_left dist_nonneg (inv_le_one_of_one_le₀ hs))
  rw [Indep_iff] at h ⊢
  intro A B hA hB
  have hA' := Drift.sigma_le hU.measurableSet A hA
  have hB' := Drift.sigma_le hV.measurableSet B hB
  rw [Measure.map_apply hm (hA'.inter hB'), Measure.map_apply hm hA', Measure.map_apply hm hB']
  exact h _ _ (preimage_sigma hs0.ne' hU.measurableSet hA)
    (preimage_sigma hs0.ne' hV.measurableSet hB)

/-! ### Covariances -/

/-- A field with periodic covariances: in units of `n` the integral has the factor `n⁻²`. -/
theorem integral_cov_smul {μ : Measure Drift} {F : Drift → Plane → Plane} {i j : Fin 2}
    (h : ∀ (k : Fin 2 → ℤ) (y y' : Plane), cov[fun b => F b (y + latticePoint k) i,
      fun b => F b (y' + latticePoint k) j; μ] = cov[fun b => F b y i, fun b => F b y' j; μ])
    {n : ℕ} (hn : 0 < n) :
    ∫ z : Plane, ∫ y in unitCell, cov[fun b => F b ((n : ℝ) • y) i,
      fun b => F b ((n : ℝ) • (y + z)) j; μ] = covIntegral μ F i j / (n : ℝ) ^ 2 := by
  have h1 (z : Plane) : ∫ y in unitCell, cov[fun b => F b ((n : ℝ) • y) i,
      fun b => F b ((n : ℝ) • (y + z)) j; μ] =
      ∫ y in unitCell, cov[fun b => F b y i, fun b => F b (y + (n : ℝ) • z) j; μ] := by
    have h2 := setIntegral_smul (g := fun y => cov[fun b => F b y i,
      fun b => F b (y + (n : ℝ) • z) j; μ]) (fun k y => by
        simp only [add_right_comm y (latticePoint k), h]) hn
    simpa only [smul_add] using h2
  simp only [h1]
  have h3 := Measure.integral_comp_smul_of_nonneg volume (fun z : Plane => ∫ y in unitCell,
    cov[fun b => F b y i, fun b => F b (y + z) j; μ]) (n : ℝ)
    (hR := Nat.cast_nonneg n)
  rw [h3, finrank_euclideanSpace_fin, smul_eq_mul, inv_mul_eq_div]
  rfl

private theorem measurable_dilate_value {s : ℝ} (hs : s ≠ 0) :
    Measurable fun q : Drift × Plane => Drift.dilate s q.1 q.2 := by
  have h := Drift.measurable_value.comp
    (((Drift.continuous_dilate hs).measurable.comp measurable_fst).prodMk
      (measurable_snd (α := Drift) (β := Plane)))
  simp only [Function.comp_def] at h
  exact h

private theorem ae_dilate_value (μ : Measure Drift) [SFinite μ] {s : ℝ} (hs : s ≠ 0) :
    ∀ᵐ y : Plane, ∀ᵐ b ∂μ, Drift.dilate s b y = b (s • y) := by
  have h1 : Measurable fun q : Drift × Plane => q.1 (s • q.2) := by
    have h := Drift.measurable_value.comp
      ((measurable_fst (α := Drift) (β := Plane)).prodMk (measurable_snd.const_smul s))
    simp only [Function.comp_def] at h
    exact h
  exact (Measure.ae_ae_comm (p := fun (b : Drift) (y : Plane) => Drift.dilate s b y = b (s • y))
    (measurableSet_eq_fun (measurable_dilate_value hs) h1)).1
    (.of_forall fun b => Drift.dilate_ae_eq b s)

private theorem covIntegral_dilate {μ : Measure Drift} [SFinite μ] {Q : ℝ}
    (hμ : IsDriftLaw μ Q) {n : ℕ} (hn : 0 < n) (i j : Fin 2) :
    covIntegral (μ.map (Drift.dilate n)) (fun b x => b x) i j =
      covIntegral μ (fun b x => b x) i j / (n : ℝ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← integral_cov_smul (F := fun b x => b x) (fun k y y' => by
    have h := cov_shift hμ k (fun b => b y i) fun b => b y' j
    simpa only [shift_apply] using h) hn]
  have h0 := ae_dilate_value μ hn'
  refine integral_congr_ae (.of_forall fun z => integral_congr_ae ?_)
  have h1 : ∀ᵐ y : Plane, ∀ᵐ b ∂μ, Drift.dilate (n : ℝ) b (y + z) = b ((n : ℝ) • (y + z)) :=
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae h0
  filter_upwards [ae_restrict_of_ae h0, ae_restrict_of_ae h1] with y hy hy'
  rw [cov_dilate μ hn']
  exact CovFields.covariance_congr_ae (hy.mono fun b h => by simp only [h])
    (hy'.mono fun b h => by simp only [h])

/-! ### The properties (P1)–(P4) -/

private theorem shift_dilate (n : ℕ) (z : Fin 2 → ℤ) (b : Drift) :
    Drift.shift (latticePoint z) (Drift.dilate n b) =
      Drift.dilate n (Drift.shift (latticePoint ((n : ℤ) • z)) b) := by
  have h : latticePoint ((n : ℤ) • z) = (n : ℝ) • latticePoint z := by
    ext i
    simp [latticePoint]
  refine Drift.ext_ae ?_
  filter_upwards [Drift.dilate_ae_eq (Drift.shift (latticePoint ((n : ℤ) • z)) b) n,
    (measurePreserving_add_right volume (latticePoint z)).quasiMeasurePreserving.ae
      (Drift.dilate_ae_eq b n)] with x h1 h2
  rw [h1, shift_apply, shift_apply, h2, h, smul_add]

private theorem conj_dilate {s : ℝ} (hs : s ≠ 0) (O : Plane ≃ₗᵢ[ℝ] Plane) (b : Drift) :
    Drift.conj O (Drift.dilate s b) = Drift.dilate s (Drift.conj O b) := by
  refine Drift.ext_ae ?_
  filter_upwards [Drift.conj_ae_eq (Drift.dilate s b) O, Drift.dilate_ae_eq (Drift.conj O b) s,
    O.measurePreserving.quasiMeasurePreserving.ae (Drift.dilate_ae_eq b s),
    ae_smul (Drift.conj_ae_eq b O) hs] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- For an integer `n ≥ 1` the law of `b(n ·)` satisfies (P1)–(P4) with `Q / n²`, §7.2. -/
theorem isDriftLaw_dilate {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}
    (hμ : IsDriftLaw μ Q) {n : ℕ} (hn : 0 < n) :
    IsDriftLaw (μ.map (Drift.dilate n)) (Q / (n : ℝ) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm : Measurable (Drift.dilate (n : ℝ)) := (Drift.continuous_dilate hn').measurable
  refine ⟨fun z => ?_, finiteRange_dilate hμ (by exact_mod_cast hn), fun O hO => ?_,
    fun i j => ?_, div_pos hμ.nondegenerate (by positivity)⟩
  · have hz := (Drift.continuous_shift (latticePoint ((n : ℤ) • z))).measurable
    rw [Measure.map_map (Drift.continuous_shift _).measurable hm]
    conv_rhs => rw [← hμ.stationary ((n : ℤ) • z), Measure.map_map hm hz]
    exact congrArg (μ.map ·) (funext fun b => shift_dilate n z b)
  · have hc := (Drift.continuous_conj O).measurable
    rw [Measure.map_map hc hm]
    conv_rhs => rw [← hμ.isotropic O hO, Measure.map_map hm hc]
    exact congrArg (μ.map ·) (funext fun b => conj_dilate hn' O b)
  · rw [covIntegral_dilate hμ hn, hμ.covariance i j]
    split_ifs <;> simp

end PlanarDrift.FlowUnits
