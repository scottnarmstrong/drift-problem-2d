module

public import PlanarDrift.Proofs.Excess.Mean.Dual
public import PlanarDrift.Proofs.Excess.Mean.Symmetry
public import PlanarDrift.Proofs.Excess.Mean.SecondMoment
public import PlanarDrift.Proofs.Model.Covariance.Running

/-! `Excess.MeanEnergy`, (12.24), §12.4:
`⟨ρ|∇Φ|²⟩ = σ - ½⟨(1+ρ)ξ²⟩/r²` for `|p| = 1`.

The second moment in the direction `p` is that in the direction `Jp` by (P3) and (P1), and the two
add to the running diffusivity. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ExcMean

/-- The second moment in the direction `q`, for one drift and one starting point. -/
noncomputable def dirMoment (η r : ℝ) (q : Plane) (b : Drift) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (⟪q, y - x⟫ ^ 2) ∂(resolventLaw η b r x)

lemma measurable_dirMoment (hM : Model.Measurable.Stmt.{0}) {η r : ℝ} (hr : 0 < r) (q : Plane) :
    Measurable fun a : Drift × Plane => dirMoment η r q a.1 a.2 := by
  have h : Measurable fun s : Drift × Plane × Plane =>
      ENNReal.ofReal (⟪q, s.2.2 - s.2.1⟫ ^ 2) :=
    ((Measurable.inner (𝕜 := ℝ) measurable_const
      ((measurable_snd.comp measurable_snd).sub
        (measurable_fst.comp measurable_snd))).pow_const 2).ennreal_ofReal
  exact measurable_lintegral_law hM hr h

/-- The second moment in the direction `q`, averaged over the cell and the drift. -/
noncomputable def meanMoment (μ : Measure Drift) (η r : ℝ) (q : Plane) : ℝ≥0∞ :=
  ∫⁻ b, (∫⁻ x in unitCell, dirMoment η r q b x) ∂μ

lemma dirMoment_conj (hA : Resolvent.Affine.Stmt) {η r : ℝ} (hr : 0 < r) (b : Drift)
    (O : Plane ≃ₗᵢ[ℝ] Plane) (q x : Plane) :
    dirMoment η r (O q) b (O x) = dirMoment η r q (Drift.conj O b) x := by
  have hm : Measurable fun y : Plane => ENNReal.ofReal (⟪O q, y - O x⟫ ^ 2) :=
    ((Measurable.inner (𝕜 := ℝ) measurable_const (measurable_id.sub_const _)).pow_const
      2).ennreal_ofReal
  rw [dirMoment, dirMoment, resolventLaw_conj hA hr b O x, lintegral_map hm O.continuous.measurable]
  refine lintegral_congr fun y => ?_
  simp only [← map_sub, O.inner_map_map]

lemma dirMoment_shift (hA : Resolvent.Affine.Stmt) {η r : ℝ} (hr : 0 < r) (b : Drift)
    (z q x : Plane) : dirMoment η r q b (x + z) = dirMoment η r q (Drift.shift z b) x := by
  have haff := (hA η r 1 b (fun y => b (z + y)) (LinearIsometryEquiv.refl ℝ Plane) z hr
    one_pos (Drift.measurable_coe b) (Drift.norm_value_le b)
    (by funext y; simp [LinearIsometryEquiv.eq_symm_apply])).2 x
  simp only [LinearIsometryEquiv.coe_refl, id_eq, one_smul, one_mul, div_one] at haff
  have hc : (Drift.shift z b : Plane → Plane) =ᵐ[volume] fun y => b (z + y) := by
    refine (Drift.shift_ae_eq b z).trans (ae_of_all _ fun y => ?_)
    simp only [add_comm y z]
  have hm : Measurable fun y : Plane => ENNReal.ofReal (⟪q, y - (z + x)⟫ ^ 2) :=
    ((Measurable.inner (𝕜 := ℝ) measurable_const (measurable_id.sub_const _)).pow_const
      2).ennreal_ofReal
  rw [dirMoment, dirMoment, resolventLaw_congr hc, add_comm x z, haff,
    lintegral_map hm (measurable_const_add z)]
  refine lintegral_congr fun y => ?_
  simp only [add_sub_add_left_eq_sub]

attribute [local irreducible] dirMoment

lemma measurable_dirMoment_fiber (hM : Model.Measurable.Stmt.{0}) {η r : ℝ} (hr : 0 < r)
    (q : Plane) (b : Drift) : Measurable (dirMoment η r q b) :=
  (measurable_dirMoment hM hr q).comp (measurable_prodMk_left (x := b))

lemma measurable_dirMoment_drift (hM : Model.Measurable.Stmt.{0}) {η r : ℝ} (hr : 0 < r)
    (q x : Plane) : Measurable fun b => dirMoment η r q b x :=
  (measurable_dirMoment hM hr q).comp (measurable_prodMk_right (y := x))

/-- (P3) with (P1): a symmetry of the square does not change the second moment, up to the
direction. -/
lemma meanMoment_iso (hM : Model.Measurable.Stmt.{0}) (hA : Resolvent.Affine.Stmt)
    {μ : Measure Drift} [IsProbabilityMeasure μ] {Q η r : ℝ} (hQ : IsDriftLaw μ Q) (hr : 0 < r)
    (O : Plane ≃ₗᵢ[ℝ] Plane) (hO : O '' openSquare 0 2 = openSquare 0 2) (k : Fin 2 → ℤ)
    (hcell : MeasurePreserving (fun x => O x + latticePoint k) cellMeasure cellMeasure)
    (q : Plane) : meanMoment μ η r q = meanMoment μ η r (O q) := by
  have hm := fun v : Plane => measurable_dirMoment hM (η := η) hr v
  -- the mean over the drift is periodic
  set F : Plane → ℝ≥0∞ := fun x => ∫⁻ b, dirMoment η r (O q) b x ∂μ with hF
  have hFm : Measurable F := Measurable.lintegral_prod_left'
    (f := fun a : Drift × Plane => dirMoment η r (O q) a.1 a.2) (hm (O q))
  have hper : ∀ x, F (x + latticePoint k) = F x := by
    intro x
    simp only [hF, dirMoment_shift hA hr]
    have hsm : Measurable (Drift.shift (latticePoint k)) :=
      (Drift.continuous_shift _).measurable
    have h := lintegral_map (μ := μ) (measurable_dirMoment_drift hM (η := η) hr (O q) x) hsm
    rw [hQ.stationary k] at h
    exact h.symm
  have hcm : Measurable (Drift.conj O) := (Drift.continuous_conj O).measurable
  have h1 : meanMoment μ η r q = ∫⁻ b, (∫⁻ x, dirMoment η r q (Drift.conj O b) x ∂cellMeasure)
      ∂μ := by
    have hg : Measurable fun b => ∫⁻ x, dirMoment η r q b x ∂cellMeasure :=
      Measurable.lintegral_prod_right' (f := fun a : Drift × Plane => dirMoment η r q a.1 a.2)
        (hm q)
    have h := lintegral_map (μ := μ) hg hcm
    rw [hQ.isotropic O hO] at h
    rw [meanMoment, ← cellMeasure_def]
    exact h
  have h2 : meanMoment μ η r q = ∫⁻ x, F (O x) ∂cellMeasure := by
    rw [h1, lintegral_lintegral_swap (μ := μ) (ν := cellMeasure)
      (f := fun b x => dirMoment η r q (Drift.conj O b) x)
      ((hm q).comp ((hcm.comp measurable_fst).prodMk measurable_snd)).aemeasurable]
    refine lintegral_congr fun x => ?_
    simp only [hF, dirMoment_conj hA hr]
  have h3 : meanMoment μ η r (O q) = ∫⁻ x, F x ∂cellMeasure := by
    rw [meanMoment, ← cellMeasure_def]
    exact lintegral_lintegral_swap (μ := μ) (ν := cellMeasure)
      (f := fun b x => dirMoment η r (O q) b x) (hm (O q)).aemeasurable
  rw [h2, h3]
  have h4 := hcell.lintegral_comp hFm
  rw [← h4]
  exact lintegral_congr fun x => (hper (O x)).symm

lemma sq_inner_add_rot (p v : Plane) (hp : ‖p‖ = 1) :
    ⟪p, v⟫ ^ 2 + ⟪rot p, v⟫ ^ 2 = ‖v‖ ^ 2 := by
  have h1 : ‖p‖ ^ 2 = 1 := by rw [hp, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at h1 ⊢
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, rot] at h1 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * h1

/-- The two directions add to the running diffusivity. -/
lemma meanMoment_add (hM : Model.Measurable.Stmt.{0}) {μ : Measure Drift}
    {η r : ℝ} (hr : 0 < r) (p : Plane) (hp : ‖p‖ = 1) :
    meanMoment μ η r p + meanMoment μ η r (rot p) =
      ∫⁻ b, (∫⁻ x in unitCell, ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x)) ∂μ := by
  have hm := fun v : Plane => measurable_dirMoment hM (η := η) hr v
  have hpt : ∀ (b : Drift) (x : Plane), ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x) =
      dirMoment η r p b x + dirMoment η r (rot p) b x := by
    intro b x
    have hmi : ∀ v : Plane, Measurable fun y : Plane => ENNReal.ofReal (⟪v, y - x⟫ ^ 2) :=
      fun v => ((Measurable.inner (𝕜 := ℝ) measurable_const (measurable_id.sub_const _)).pow_const
        2).ennreal_ofReal
    unfold dirMoment
    rw [← lintegral_add_left (hmi p)]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), sq_inner_add_rot p _ hp,
      ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hmx : ∀ b, Measurable fun x => dirMoment η r p b x :=
    measurable_dirMoment_fiber hM hr p
  simp only [hpt, meanMoment]
  rw [← lintegral_add_left (show Measurable fun b => ∫⁻ x in unitCell, dirMoment η r p b x from
    Measurable.lintegral_prod_right' (ν := volume.restrict unitCell)
      (f := fun a : Drift × Plane => dirMoment η r p a.1 a.2) (hm p))]
  exact lintegral_congr fun b => (lintegral_add_left (hmx b) _).symm

end ExcMean

open ExcMean

theorem Excess.MeanEnergy.proof : Excess.MeanEnergy.Stmt := by
  have hSM : Excess.SecondMoment.Stmt :=
    Excess.SecondMoment.proof
  have hMD : Excess.MeanDual.Stmt :=
    Excess.MeanDual.proof
  have hreg : Excess.MeanShiftRegular.Stmt :=
    Excess.MeanShiftRegular.proof
  have hM : Model.Measurable.Stmt.{0} :=
    measurable_kernels
  have hC : Model.Continuous.Stmt :=
    continuous_fields_drift
  have hA : Resolvent.Affine.Stmt :=
    Resolvent.Affine.proof
  have hL : Resolvent.Law.Stmt :=
    Resolvent.Law.proof
  have hD : Gauge.Density.Stmt :=
    Gauge.Density.proof
  have hR : Gauge.Residual.Stmt :=
    Gauge.Residual.proof
  intro μ _ Q hQ η r hη hr p hp
  obtain ⟨⟨K, hK⟩, -, hmeas, -⟩ := hreg η r hη hr
  obtain ⟨Kg, hKg1, hKg⟩ := gauge_bounds hD hR hη.le hr
  obtain ⟨hρm, -, -⟩ := gauge_measurable hC hη.le hr
  obtain ⟨hξm, hGm⟩ := hmeas p
  set ξ : Drift → Plane → ℝ := fun b y => meanShift η b r p y with hξ
  set G : Drift → Plane → Plane := fun b y => positionGrad η b r p y with hG
  set ρ : Drift → Plane → ℝ := fun b y => density η b r y with hρ
  have hρm' : Measurable (Function.uncurry ρ) := hρm
  have hξm' : Measurable (Function.uncurry ξ) := hξm
  have hGm' : Measurable (Function.uncurry G) := hGm
  have hK0 : 0 ≤ K := by
    have h := (abs_nonneg _).trans ((hK 0 p).2 0).1
    rwa [hp, mul_one] at h
  have hξb : ∀ b y, |ξ b y| ≤ K := fun b y => by
    have h := ((hK b p).2 y).1
    rwa [hp, mul_one] at h
  have hGb : ∀ b y, ‖G b y‖ ≤ K := fun b y => by
    have h := ((hK b p).2 y).2
    rwa [hp, mul_one] at h
  have hρ0 : ∀ b y, 0 ≤ ρ b y := fun b y => GaugeLemmas.density_nonneg _ _ _ _
  have hρb : ∀ b y, ρ b y ≤ Kg := fun b y => (hKg b y).2.1
  have hξ2 : ∀ b y, ξ b y ^ 2 ≤ K ^ 2 := fun b y => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hξb b y) 2
  have hG2 : ∀ b y, ‖G b y‖ ^ 2 ≤ K ^ 2 := fun b y =>
    pow_le_pow_left₀ (norm_nonneg _) (hGb b y) 2
  set f : Drift → Plane → ℝ := fun b y => ξ b y ^ 2 + 2 * r ^ 2 * ‖G b y‖ ^ 2 with hf
  have hfm : Measurable (Function.uncurry f) :=
    (hξm'.pow_const 2).add ((hGm'.norm.pow_const 2).const_mul _)
  have hf0 : ∀ b y, 0 ≤ f b y := fun b y => by positivity
  have hfb : ∀ b y, f b y ≤ K ^ 2 + 2 * r ^ 2 * K ^ 2 := fun b y =>
    add_le_add (hξ2 b y) (mul_le_mul_of_nonneg_left (hG2 b y) (by positivity))
  -- stationarity
  have hst : IsStationary fun b y => ENNReal.ofReal (f b y) := by
    intro b z
    refine ae_of_all _ fun x => ?_
    have h1 : meanShift η (Drift.shift (latticePoint z) b) r p x =
        meanShift η b r p (x + latticePoint z) := (hreg η r hη hr).2.2.2 b p _ x
    have h2 := positionGrad_shift hreg hη hr b p (latticePoint z) x
    simp only [hf, hξ, hG, h1, h2]
  have hdual := hMD μ Q hQ η r hη hr (fun b y => ENNReal.ofReal (f b y)) hfm.ennreal_ofReal hst
  -- the second moment for one drift and point
  have hsecond : ∀ (b : Drift) (x : Plane), dirMoment η r p b x = ENNReal.ofReal (ξ b x ^ 2) +
      ∫⁻ y, ENNReal.ofReal (f b y) ∂(resolventLaw η b r x) := by
    intro b x
    have hprob := (law_integrable hL hη.le hr b x).1
    obtain ⟨M, -, hMs⟩ := law_sq hL hη.le hr
    have i1 : Integrable (fun y => ⟪p, y - x⟫ ^ 2) (resolventLaw η b r x) := by
      refine Integrable.mono' (hMs b x).1
        (((continuous_const.inner (continuous_id.sub continuous_const)).pow
          2).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have h := abs_real_inner_le_norm p (y - x)
      rwa [hp, one_mul] at h
    have i2 : Integrable (f b) (resolventLaw η b r x) :=
      Integrable.of_bound (hfm.comp measurable_prodMk_left).aestronglyMeasurable
        (K ^ 2 + 2 * r ^ 2 * K ^ 2) (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (hf0 b y)]; exact hfb b y)
    have h := hSM η r b p hη hr x
    unfold dirMoment
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun y => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ (hf0 b)),
      ← ENNReal.ofReal_add (sq_nonneg _) (integral_nonneg (hf0 b)), h]
  -- the mean second moment
  have hξsm : Measurable (Function.uncurry fun b y => ξ b y ^ 2) := hξm'.pow_const 2
  set ρf : Drift → Plane → ℝ := fun b y => ρ b y * f b y with hρf
  have hρfm : Measurable (Function.uncurry ρf) := hρm'.mul hfm
  have hρf0 : ∀ b y, 0 ≤ ρf b y := fun b y => mul_nonneg (hρ0 b y) (hf0 b y)
  have hρfb : ∀ b y, ρf b y ≤ Kg * (K ^ 2 + 2 * r ^ 2 * K ^ 2) := fun b y =>
    mul_le_mul (hρb b y) (hfb b y) (hf0 b y) (by linarith)
  have hval : meanMoment μ η r p = ENNReal.ofReal (stationaryMean μ (fun b y => ξ b y ^ 2)) +
      ENNReal.ofReal (stationaryMean μ ρf) := by
    rw [← lintegral_cell_eq_ofReal hξsm (K ^ 2) (fun b y => sq_nonneg _) hξ2,
      ← lintegral_cell_eq_ofReal hρfm _ hρf0 hρfb]
    have e1 : ∫⁻ b, (∫⁻ x in unitCell, ∫⁻ y, ENNReal.ofReal (f b y)
          ∂(resolventLaw η b r x)) ∂μ =
        ∫⁻ b, (∫⁻ x in unitCell, ENNReal.ofReal (ρf b x)) ∂μ := by
      refine hdual.trans (lintegral_congr fun b => lintegral_congr fun x => ?_)
      rw [← ENNReal.ofReal_mul (hρ0 b x)]
    rw [← e1, meanMoment]
    have hmx : ∀ b, Measurable fun x => ENNReal.ofReal (ξ b x ^ 2) := fun b =>
      (hξsm.comp measurable_prodMk_left).ennreal_ofReal
    rw [← lintegral_add_left (show Measurable fun b => ∫⁻ x in unitCell,
        ENNReal.ofReal (ξ b x ^ 2) from Measurable.lintegral_prod_right'
      (ν := volume.restrict unitCell)
      (f := fun a : Drift × Plane => ENNReal.ofReal (ξ a.1 a.2 ^ 2)) hξsm.ennreal_ofReal)]
    refine lintegral_congr fun b => ?_
    rw [← lintegral_add_left (hmx b)]
    exact lintegral_congr fun x => hsecond b x
  have hrot : meanMoment μ η r p = meanMoment μ η r (rot p) := by
    have h := meanMoment_iso (η := η) hM hA hQ hr quarter quarter_square ![1, 0] quarter_cell p
    rwa [quarter_apply] at h
  have hadd := meanMoment_add hM (μ := μ) (η := η) hr p hp
  rw [← hrot] at hadd
  -- integrals over the product
  have hint : ∀ (F : Drift → Plane → ℝ) (C : ℝ), Measurable (Function.uncurry F) →
      (∀ b y, 0 ≤ F b y) → (∀ b y, F b y ≤ C) →
      Integrable (Function.uncurry F) (μ.prod cellMeasure) := fun F C hm h0 hb =>
    integrable_prod_of_bound hm.stronglyMeasurable C
      (fun b y => by rw [Real.norm_of_nonneg (h0 b y)]; exact hb b y) cellMeasure
  have j1 := hint (fun b y => ξ b y ^ 2) _ hξsm (fun _ _ => sq_nonneg _) hξ2
  have j2 := hint (fun b y => ρ b y * ξ b y ^ 2) (Kg * K ^ 2)
    (show Measurable (Function.uncurry fun b y => ρ b y * ξ b y ^ 2) from hρm'.mul hξsm)
    (fun b y => mul_nonneg (hρ0 b y) (sq_nonneg _))
    (fun b y => mul_le_mul (hρb b y) (hξ2 b y) (sq_nonneg _) (by linarith))
  have j3 := hint (fun b y => ρ b y * ‖G b y‖ ^ 2) (Kg * K ^ 2)
    (show Measurable (Function.uncurry fun b y => ρ b y * ‖G b y‖ ^ 2) from
      hρm'.mul (hGm'.norm.pow_const 2))
    (fun b y => mul_nonneg (hρ0 b y) (sq_nonneg _))
    (fun b y => mul_le_mul (hρb b y) (hG2 b y) (sq_nonneg _) (by linarith))
  have hsplit : stationaryMean μ ρf = stationaryMean μ (fun b y => ρ b y * ξ b y ^ 2) +
      2 * r ^ 2 * stationaryMean μ (fun b y => ρ b y * ‖G b y‖ ^ 2) := by
    rw [stationaryMean_eq_prod (hint ρf _ hρfm hρf0 hρfb), stationaryMean_eq_prod j2,
      stationaryMean_eq_prod j3, ← integral_const_mul]
    have j2' : Integrable (fun a : Drift × Plane => ρ a.1 a.2 * ξ a.1 a.2 ^ 2)
        (μ.prod cellMeasure) := j2
    have j3' : Integrable (fun a : Drift × Plane => 2 * r ^ 2 * (ρ a.1 a.2 * ‖G a.1 a.2‖ ^ 2))
        (μ.prod cellMeasure) := Integrable.const_mul j3 _
    rw [← integral_add j2' j3']
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [hρf, hf]
    ring
  have hn0 : ∀ F : Drift → Plane → ℝ, (∀ b y, 0 ≤ F b y) → 0 ≤ stationaryMean μ F :=
    fun F h => integral_nonneg fun b => integral_nonneg fun y => h b y
  have hσ : stationaryMean μ (fun b y => ξ b y ^ 2) + stationaryMean μ ρf =
      2 * r ^ 2 * runningDiffusivity μ η r := by
    rw [runningDiffusivity, ← hadd, hval, ← ENNReal.ofReal_add (hn0 _ fun _ _ => sq_nonneg _)
        (hn0 _ hρf0), ← ENNReal.ofReal_add
      (add_nonneg (hn0 _ fun _ _ => sq_nonneg _) (hn0 _ hρf0))
      (add_nonneg (hn0 _ fun _ _ => sq_nonneg _) (hn0 _ hρf0)),
      ENNReal.toReal_ofReal (by
        have h1 := hn0 (fun b y => ξ b y ^ 2) fun _ _ => sq_nonneg _
        have h2 := hn0 ρf hρf0
        linarith)]
    field_simp
    ring
  have hdiv : ∀ F : Drift → Plane → ℝ, stationaryMean μ (fun b y => F b y / r ^ 2) =
      stationaryMean μ F / r ^ 2 := fun F => by
    simp only [stationaryMean, integral_div]
  have e1 : stationaryMean μ (fun b x => (meanShift η b r p x / r) ^ 2) =
      stationaryMean μ (fun b y => ξ b y ^ 2) / r ^ 2 := by
    rw [← hdiv]; simp only [hξ, div_pow]
  have e2 : stationaryMean μ (fun b x => density η b r x * (meanShift η b r p x / r) ^ 2) =
      stationaryMean μ (fun b y => ρ b y * ξ b y ^ 2) / r ^ 2 := by
    rw [← hdiv]; simp only [hξ, hρ, div_pow, mul_div_assoc]
  change stationaryMean μ (fun b y => ρ b y * ‖G b y‖ ^ 2) = _
  rw [e1, e2]
  have h2 : r ^ 2 ≠ 0 := by positivity
  rw [hsplit] at hσ
  field_simp
  linear_combination hσ

end PlanarDrift
