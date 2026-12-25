module

public import PlanarDrift.Proofs.Density.Suprema.AverageBasic
public import PlanarDrift.Proofs.Density.Suprema.Measurable
public import PlanarDrift.Proofs.Closing.Model1

/-! `x.s910.M` (§10.3): proof of `Density.AverageBound.Stmt`. The set `{𝖬_r(z) ≤ t}` of drifts
is closed: a solution of the family for the limit drift is the limit in `H¹` of the solutions with
the same data for the converging drifts (`Killed.Data`), and by Sobolev's inequality in `L⁴`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensitySup

/-! ### Shifts -/

theorem square_preimage_shift (z y : Plane) (l : ℝ) :
    (fun x : Plane => x + y) ⁻¹' openSquare (z + y) l = openSquare z l := by
  ext x
  exact forall_congr' fun i => by simp

theorem setIntegral_shift (G : Plane → ℝ) (z y : Plane) (l : ℝ) :
    ∫ x in openSquare (z + y) l, G x = ∫ x in openSquare z l, G (x + y) := by
  rw [← square_preimage_shift z y l]
  exact ((measurePreserving_add_right volume y).setIntegral_preimage_emb
    (measurableEmbedding_addRight y) G _).symm

theorem avgNorm_shift (q : ℝ≥0∞) (f : Plane → ℝ) (z y : Plane) (l : ℝ) :
    avgNorm q (z + y) l (fun x => f (x - y)) = avgNorm q z l f := by
  have hm := measurePreserving_add_right (volume : Measure Plane) y
  have he : MeasurableEmbedding fun x : Plane => x + y := measurableEmbedding_addRight y
  have h1 : (squareMeasure z l).map (fun x => x + y) = squareMeasure (z + y) l := by
    rw [squareMeasure, squareMeasure, Measure.map_smul _ he.measurable.aemeasurable,
      ← square_preimage_shift z y l, ← he.restrict_map, hm.map_eq, hm.measure_preimage_emb he]
  rw [avgNorm, avgNorm, ← h1, he.eLpNorm_map_measure]
  congr 1
  funext x
  simp

/-- Fields which agree almost everywhere have the same numbers, for every `r`. -/
theorem averageBounds_congr_ae (η r : ℝ) {b b' : Plane → Plane} (z : Plane)
    (h : b' =ᵐ[volume] b) : averageBounds η b' r z = averageBounds η b r z := by
  have key : ∀ (c c' : Plane → Plane), c' =ᵐ[volume] c →
      averageBounds η c r z ⊆ averageBounds η c' r z := fun c c' hc M hM =>
    ⟨hM.1, fun ψ θ lam u p hψ hθ hu => by
      refine le_trans (le_of_eq ?_) (hM.2 ψ θ lam u p hψ hθ
        (familySol_congr (ae_restrict_of_ae hc.symm) hu))
      congr 2
      refine integral_congr_ae ?_
      filter_upwards [hc] with x hx
      rw [hx]⟩
  exact Subset.antisymm (key _ _ h.symm) (key _ _ h)

theorem averageBounds_shift (η r : ℝ) (b : Plane → Plane) (z y : Plane) :
    averageBounds η b r (z + y) ⊆ averageBounds η (fun x => b (x + y)) r z := by
  refine fun M hM => ⟨hM.1, fun ψ θ lam u p hψ hθ hu => ?_⟩
  have hfam : IsFamilySol η b r (z + y) θ lam (fun x => u (x - y)) (fun x => p (x - y)) := by
    refine ⟨?_, fun φ hφ => ?_⟩
    · have h1 := hu.isH1.comp_affine (-y) one_ne_zero
      simp only [one_smul, neg_add_eq_sub] at h1
      have h2 : (fun x : Plane => x - y) ⁻¹' openSquare z (3 * r) = openSquare (z + y) (3 * r) := by
        ext x
        exact forall_congr' fun i => by
          simp only [PiLp.sub_apply, PiLp.add_apply]
          rw [sub_right_comm, sub_sub]
      rwa [h2] at h1
    · have ht : IsTest (openSquare z (3 * r)) (fun x => φ (x + y)) := by
        have h1 := Spaces.isTest_comp_affine (z := y) hφ (one_ne_zero (α := ℝ))
        have e1 : ∀ x : Plane, y + (1 : ℝ) • x = x + y := fun x => by rw [one_smul, add_comm]
        simp only [e1] at h1
        rwa [square_preimage_shift] at h1
      have hg : ∀ x, ∇ (fun x => φ (x + y)) x = ∇ φ (x + y) := fun x => by
        have h1 := gradient_comp_affine (hφ.contDiff.differentiable (by simp)) y 1 x
        simp only [one_smul, add_comm y] at h1
        exact h1
      have h1 := hu.eqn _ ht
      rw [setIntegral_shift, setIntegral_shift, ← h1]
      simp only [hg, add_sub_cancel_right]
  refine le_trans (le_of_eq ?_) ((hM.2 ψ θ lam _ _ hψ hθ hfam).trans (le_of_eq ?_))
  · rw [← integral_add_right_eq_self (μ := volume) (fun x => ⟪ψ (r⁻¹ • (x - (z + y))),
      (η * u (x - y)) • b x⟫) y]
    simp only [add_sub_cancel_right, add_sub_add_right_eq_sub]
  · rw [avgNorm_shift 4 u z y]

theorem averageBound_shift (η r : ℝ) (b : Plane → Plane) (z y : Plane) :
    averageBound η (fun x => b (x + y)) r z = averageBound η b r (z + y) := by
  have h := averageBounds_shift η r (fun x => b (x + y)) (z + y) (-y)
  simp only [add_neg_cancel_right, neg_add_cancel_right] at h
  rw [averageBound, averageBound, Subset.antisymm h (averageBounds_shift η r b z y)]

/-! ### The density -/

theorem density_family (hG : Gauge.Density.Stmt) {η r S : ℝ} {b : Plane → Plane} (z : Plane)
    (hη : 0 < η) (hr : 0 < r) (hrS : r ≤ S) (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ∃ p, IsFamilySol η b r z ((r / S) ^ 2) 1 (density η b S) p := by
  have hS : 0 < S := hr.trans_le hrS
  obtain ⟨C, -, hC⟩ := hG (η * S)
  obtain ⟨-, -, p, hp, heq⟩ := hC η S b hη.le hS le_rfl hbm hb
  refine ⟨p, hp z (3 * r) (subset_univ _), fun φ hφ => ?_⟩
  have h1 := heq φ (hφ.mono (subset_univ _))
  have e : (r / S) ^ 2 / r ^ 2 = (S ^ 2)⁻¹ := by field_simp
  have e2 : (r / S) ^ 2 * 1 / r ^ 2 = (S ^ 2)⁻¹ := by rw [mul_one, e]
  rw [e, e2, ← integral_const_mul]
  rw [setIntegral_univ, setIntegral_univ] at h1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ.eq_zero_of_notMem hx, hφ.gradient_eq_zero_of_notMem hx]; simp,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ.eq_zero_of_notMem hx, mul_zero], ← h1]
  simp only [mul_assoc]

/-! ### Closed sublevel sets -/

theorem tendsto_eLpNorm_four {z : Plane} {l : ℝ} (hl : 0 < l) {v : ℕ → Plane → ℝ}
    {q : ℕ → Plane → Plane} (hv : ∀ n, IsH1 (openSquare z l) (v n) (q n))
    (h : Tendsto (fun n => eLpNorm (v n) 2 (volume.restrict (openSquare z l)) +
      eLpNorm (q n) 2 (volume.restrict (openSquare z l))) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (v n) 4 (volume.restrict (openSquare z l))) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (v n) 1 (volume.restrict (openSquare z l))) atTop (𝓝 0) := by
  set μ := volume.restrict (openSquare z l) with hμ
  have hfin : IsFiniteMeasure μ := Spaces.isFiniteMeasure_openSquare z l
  have h2 : Tendsto (fun n => eLpNorm (v n) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => le_self_add
  have h3 : Tendsto (fun n => eLpNorm (q n) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => le_add_self
  set K : ℝ≥0∞ := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hK
  have hKt : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h1 : Tendsto (fun n => eLpNorm (v n) 1 μ) atTop (𝓝 0) := by
    have h4 := ENNReal.Tendsto.mul_const h2 (Or.inr hKt)
    rw [zero_mul] at h4
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
        (hv n).memLp.aestronglyMeasurable
  refine ⟨?_, h1⟩
  obtain ⟨C, hC⟩ := Bg.H1Lp.proof 4 (by norm_num)
  have hC' := fun n => hC z l (v n) (q n) hl (hv n)
  simp only [show ENNReal.ofReal 4 = 4 by simp] at hC'
  -- the means
  set c : ℝ≥0∞ := (volume (openSquare z l))⁻¹ with hc
  have hct : c ≠ ∞ := ENNReal.inv_ne_top.2 (Spaces.volume_openSquare_ne_zero _ hl)
  have hm : ∀ n, ‖⨍ x in openSquare z l, v n x‖ₑ ≤ c * eLpNorm (v n) 1 μ := fun n => by
    rw [setAverage_eq', eLpNorm_one_eq_lintegral_enorm (hv n).memLp.aestronglyMeasurable]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    rw [lintegral_smul_measure, smul_eq_mul]
  set K' : ℝ≥0∞ := μ univ ^ (1 / (4 : ℝ≥0∞).toReal) with hK'
  have hKt' : K' ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by simp) (measure_ne_top _ _)
  have h5 : Tendsto (fun n => ENNReal.ofReal (C * l ^ (2 / 4 : ℝ)) * eLpNorm (q n) 2 μ +
      c * eLpNorm (v n) 1 μ * K') atTop (𝓝 0) := by
    have a1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C * l ^ (2 / 4 : ℝ))) h3
      (Or.inr ENNReal.ofReal_ne_top)
    have a2 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul (a := c) h1 (Or.inr hct))
      (Or.inr hKt')
    simpa using a1.add a2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le)
    fun n => ?_
  have e : v n = (fun x => v n x - ⨍ y in openSquare z l, v n y) +
      fun _ => ⨍ y in openSquare z l, v n y := by
    funext x
    simp
  calc eLpNorm (v n) 4 μ ≤ eLpNorm (fun x => v n x - ⨍ y in openSquare z l, v n y) 4 μ +
        eLpNorm (fun _ : Plane => ⨍ y in openSquare z l, v n y) 4 μ := by
        conv_lhs => rw [e]
        exact eLpNorm_add_le (by norm_num)
    _ ≤ _ := by
        refine add_le_add (hC' n) ?_
        rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
        gcongr
        exact hm n

/-- The solutions of the family are the solutions with their own boundary values. -/
theorem isDataSol_iff {η r θ lam : ℝ} {b : Plane → Plane} {z : Plane} {u h : Plane → ℝ}
    {p Dh : Plane → Plane} (hb : IsH10 (openSquare z (3 * r)) (fun x => u x - h x)
      (fun x => p x - Dh x)) :
    IsDataSol (openSquare z (3 * r)) η 0 (θ / r ^ 2) b (fun _ => θ * lam / r ^ 2) 0 h Dh u p ↔
      IsFamilySol η b r z θ lam u p := by
  have e : ∀ φ : Plane → ℝ,
      (∫ x in openSquare z (3 * r), (⟪p x + (η * u x) • b x, ∇ φ x⟫ +
        (0 * ⟪b x, p x⟫ + θ / r ^ 2 * u x) * φ x) =
          ∫ x in openSquare z (3 * r), (θ * lam / r ^ 2 * φ x - ⟪(0 : Plane → Plane) x, ∇ φ x⟫)) ↔
      ∫ x in openSquare z (3 * r), (⟪p x + (η * u x) • b x, ∇ φ x⟫ +
        θ / r ^ 2 * (u x * φ x)) = θ * lam / r ^ 2 * ∫ x in openSquare z (3 * r), φ x := fun φ => by
    simp only [zero_mul, zero_add, Pi.zero_apply, inner_zero_left, sub_zero, mul_assoc,
      integral_const_mul]
  exact ⟨fun H => ⟨H.isH1, fun φ hφ => (e φ).1 (H.eqn φ hφ)⟩,
    fun H => ⟨H.isH1, hb, fun φ hφ => (e φ).2 (H.eqn φ hφ)⟩⟩

theorem isClosed_averageBound_le (hD : Killed.Data.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    (z : Plane) (t : ℝ) : IsClosed {b : Drift | averageBound η b r z ≤ t} := by
  refine IsSeqClosed.isClosed fun bs b hbs hlim => ?_
  have hbn : ∀ n, t ∈ averageBounds η (bs n) r z := fun n =>
    (averageBound_le_iff z hη hr (bs n).norm_value_le).1 (hbs n)
  refine (averageBound_le_iff z hη hr b.norm_value_le).2 ⟨(hbn 0).1, fun ψ θ lam u p hψ hθ hu => ?_⟩
  have h3 : 0 < 3 * r := by linarith
  set U := openSquare z (3 * r) with hU
  have hUo : IsOpen U := Norms.isOpen_openSquare z _
  have hUb : Bornology.IsBounded U := Spaces.isBounded_openSquare z _
  set μ := volume.restrict U with hμ
  have hfin : IsFiniteMeasure μ := Spaces.isFiniteMeasure_openSquare z (3 * r)
  have hψm : AEStronglyMeasurable (fun y => ψ (r⁻¹ • (y - z))) μ :=
    (hψ.contDiff.continuous.comp (by fun_prop)).aestronglyMeasurable
  -- a subsequence of the drifts converges almost everywhere
  obtain ⟨k, -, hae⟩ := exists_subseq_ae hlim (ys := fun _ => 0) (y := 0) tendsto_const_nhds
    hUo.measurableSet hUb
  simp only [add_zero] at hae
  -- the solutions with the same data
  obtain ⟨⟨K, hK⟩, hconv⟩ := hD U η 0 (θ / r ^ 2) hUo hUb (by have := hθ.1; positivity)
    (Or.inr rfl)
  have hf : MemLp (fun _ : Plane => θ * lam / r ^ 2) 2 μ := memLp_const _
  have hex := fun n => hK (bs (k n)) (bs (k n)).measurable_coe (bs (k n)).norm_value_le _ 0 u p hf
    MemLp.zero hu.isH1
  choose un pn hun _ _ using hex
  have hself : IsDataSol U η 0 (θ / r ^ 2) b (fun _ => θ * lam / r ^ 2) 0 u p u p :=
    (isDataSol_iff (by simp only [sub_self]; exact IsH10.zero)).2 hu
  have hT := hconv (fun n => bs (k n)) b
    (fun n => ⟨(bs (k n)).measurable_coe, (bs (k n)).norm_value_le⟩) b.measurable_coe
    b.norm_value_le hae _ 0 u p hf MemLp.zero hu.isH1 un pn u p hun hself
  have hvH : ∀ n, IsH1 U (fun x => un n x - u x) (fun x => pn n x - p x) := fun n =>
    (hun n).isH1.sub hu.isH1
  obtain ⟨h4, h1⟩ := tendsto_eLpNorm_four h3 hvH hT
  have hineq := fun n => (hbn (k n)).2 ψ θ lam (un n) (pn n) hψ hθ
    ((isDataSol_iff (hun n).boundary).1 (hun n))
  -- the right side
  set c : ℝ≥0∞ := (volume U)⁻¹ with hc
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 (Spaces.volume_openSquare_ne_top z _)
  have hct : c ≠ ∞ := ENNReal.inv_ne_top.2 (Spaces.volume_openSquare_ne_zero _ h3)
  have hδ : Tendsto (fun n => avgNorm 4 z (3 * r) (fun x => un n x - u x)) atTop (𝓝 0) := by
    have e : ∀ n, avgNorm 4 z (3 * r) (fun x => un n x - u x) =
        c ^ (1 / (4 : ℝ≥0∞)).toReal * eLpNorm (fun x => un n x - u x) 4 μ := fun n => by
      rw [avgNorm, squareMeasure, eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul]
    simp only [e]
    have := ENNReal.Tendsto.const_mul (a := c ^ (1 / (4 : ℝ≥0∞)).toReal) h4
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hct))
    rwa [mul_zero] at this
  have hNu := avgNorm_four_ne_top h3 hu.isH1
  have hR : Tendsto (fun n => t * ((avgNorm 4 z (3 * r) u +
      avgNorm 4 z (3 * r) (fun x => un n x - u x)).toReal + |lam|)) atTop
      (𝓝 (t * ((avgNorm 4 z (3 * r) u).toReal + |lam|))) := by
    have a1 := (tendsto_const_nhds (x := avgNorm 4 z (3 * r) u)).add hδ
    rw [add_zero] at a1
    exact (((ENNReal.tendsto_toReal hNu).comp a1).add_const _).const_mul t
  -- the left side
  have hbd : ∀ (c' : Drift) (v : Plane → ℝ) (y : Plane),
      ‖⟪ψ (r⁻¹ • (y - z)), (η * v y) • c' y⟫‖ ≤ η * ‖v y‖ := fun c' v y => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul, norm_mul, Real.norm_eq_abs η, abs_of_nonneg hη]
    calc ‖ψ (r⁻¹ • (y - z))‖ * (η * ‖v y‖ * ‖c' y‖) ≤ 1 * (η * ‖v y‖ * 1) := by
          gcongr
          · exact norm_psi_le hψ _
          · exact c'.norm_value_le y
      _ = _ := by ring
  have hmeas : ∀ (c' : Drift) (v : Plane → ℝ), AEStronglyMeasurable v μ →
      AEStronglyMeasurable (fun y => ⟪ψ (r⁻¹ • (y - z)), (η * v y) • c' y⟫) μ := fun c' v hv =>
    hψm.inner ((aestronglyMeasurable_const.mul hv).smul c'.measurable_coe.aestronglyMeasurable)
  have hint : ∀ (c' : Drift) (v : Plane → ℝ), Integrable v μ →
      Integrable (fun y => ⟪ψ (r⁻¹ • (y - z)), (η * v y) • c' y⟫) μ := fun c' v hv =>
    (hv.norm.const_mul η).mono' (hmeas c' v hv.aestronglyMeasurable) (ae_of_all _ (hbd c' v))
  have hui : Integrable u μ := hu.isH1.memLp.integrable one_le_two
  have hvi : ∀ n, Integrable (fun x => un n x - u x) μ := fun n =>
    (hvH n).memLp.integrable one_le_two
  have hJ : Tendsto (fun n => ∫ y in U, ⟪ψ (r⁻¹ • (y - z)), (η * u y) • bs (k n) y⟫) atTop
      (𝓝 (∫ y in U, ⟪ψ (r⁻¹ • (y - z)), (η * u y) • b y⟫)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => η * ‖u y‖)
      (fun n => hmeas _ _ hui.aestronglyMeasurable) (hui.norm.const_mul η)
      (fun n => ae_of_all _ (hbd _ u)) ?_
    filter_upwards [hae] with y hy
    exact tendsto_const_nhds.inner (hy.const_smul _)
  have hE : Tendsto (fun n => ∫ y in U, ⟪ψ (r⁻¹ • (y - z)),
      (η * (un n y - u y)) • bs (k n) y⟫) atTop (𝓝 0) := by
    have a1 : Tendsto (fun n => η * (eLpNorm (fun x => un n x - u x) 1 μ).toReal) atTop (𝓝 0) := by
      have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).const_mul η
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) a1
    refine (norm_integral_le_of_norm_le ((hvi n).norm.const_mul η)
      (ae_of_all _ (hbd (bs (k n)) _))).trans_eq ?_
    rw [integral_const_mul, integral_norm_eq_lintegral_enorm (hvi n).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm (hvi n).aestronglyMeasurable]
  have hL : Tendsto (fun n => ∫ y, ⟪ψ (r⁻¹ • (y - z)), (η * un n y) • bs (k n) y⟫) atTop
      (𝓝 (∫ y, ⟪ψ (r⁻¹ • (y - z)), (η * u y) • b y⟫)) := by
    have a1 := hJ.add hE
    rw [add_zero] at a1
    rw [pairing_eq hψ hr z]
    refine a1.congr fun n => ?_
    rw [pairing_eq hψ hr z, ← integral_add (hint _ _ hui) (hint _ _ (hvi n))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [← inner_add_right, ← add_smul]
    congr 2
    ring
  refine le_of_tendsto_of_tendsto' ((hL.abs).const_mul r⁻¹) hR fun n => (hineq n).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (hbn 0).1
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hNu, avgNorm_four_ne_top h3 (hvH n)⟩) ?_
  have e : un n = u + fun x => un n x - u x := by
    funext x
    simp
  rw [avgNorm]
  conv_lhs => rw [e]
  exact eLpNorm_add_le (by norm_num)

end DensitySup

open DensitySup

/-- `x.s910.M`, the numbers `𝖬_r(z)`. -/
theorem Density.AverageBound.proof_of (hD : Killed.Data.Stmt) :
    Density.AverageBound.Stmt := by
  refine ⟨⟨9, fun η r b z hη hr _ hb => ⟨averageBound_mem z hη hr hb,
    (averageBound_le_iff z hη hr hb).2 (mem_averageBounds_trivial z hη hr hb)⟩⟩,
    fun η r S b z hη hr hrS hbm hb => density_family Gauge.Density.proof z hη hr hrS hbm hb,
    fun η r z hη hr => Drift.measurable_sigma (measurable_of_Iic fun t =>
      (isClosed_averageBound_le hD hη hr z t).measurableSet) fun b => ?_, fun η r b z y => ?_⟩
  · refine averageBound_congr hr ?_
    filter_upwards [ae_restrict_of_ae (Drift.cut_ae_eq b
      (Norms.isOpen_openSquare z (3 * r)).measurableSet),
      ae_restrict_mem (Norms.isOpen_openSquare z (3 * r)).measurableSet] with x h1 h2
    rw [h1, indicator_of_mem h2]
  · rw [averageBound, averageBounds_congr_ae η r z (Drift.shift_ae_eq b y)]
    exact averageBound_shift η r b z y

end PlanarDrift
