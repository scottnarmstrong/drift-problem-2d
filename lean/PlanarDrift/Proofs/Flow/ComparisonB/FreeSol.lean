module

public import PlanarDrift.Proofs.Bg.Harnack.Main
public import PlanarDrift.Proofs.Flow.ComparisonB.FreeConv
public import PlanarDrift.Proofs.Model.KilledA.Solves
public import PlanarDrift.Proofs.Closing.Model2

/-! For `Flow.Difference.Stmt`, §7.7: `𝖧f` is in `H¹` of every square and solves
`(1-σΔ)𝖧f = f` there, for a function `f` with a finite integral of `e^{-c|x|} f²`. For bounded `f`
this is `Killed.Difference.Stmt` with `Killed.Solves.Stmt`; then truncation. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowClose

open KilledB

variable {U : Set Plane} {η θ : ℝ} {b : Plane → Plane} {f g u v : Plane → ℝ} {p q : Plane → Plane}

/-- The sum of two solutions. -/
theorem weakSol_add (hU : IsOpen U) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hu : IsH1 U u p) (hv : IsH1 U v q) (hf : MemLp f 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) (h1 : IsWeakDriftSol U η b θ f u p)
    (h2 : IsWeakDriftSol U η b θ g v q) :
    IsWeakDriftSol U η b θ (fun x => f x + g x) (fun x => u x + v x) (fun x => p x + q x) := by
  intro φ hφ
  have e := integral_add
    (integrableOn_lhs (η := η) (θ := θ) hU hb hb1 (isH1Loc_of_isH1 hu) hφ)
    (integrableOn_lhs (η := η) (θ := θ) hU hb hb1 (isH1Loc_of_isH1 hv) hφ)
  rw [h1 φ hφ, h2 φ hφ, ← integral_add
    (integrableOn_rhs (fun K _ hK => hf.mono_measure (Measure.restrict_mono hK le_rfl)) hφ)
    (integrableOn_rhs (fun K _ hK => hg.mono_measure (Measure.restrict_mono hK le_rfl)) hφ)] at e
  simp only [add_mul (f _)]
  rw [← e]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_add_left, inner_add_right]
  ring

/-- Constants solve `(θ+𝓛)m = θm`. -/
theorem weakSol_const (m : ℝ) : IsWeakDriftSol U η b θ (fun _ => θ * m) (fun _ => m) 0 := by
  intro φ _
  simp

theorem weakSol_congr_rhs (h : IsWeakDriftSol U η b θ f u p) (e : ∀ x, f x = g x) :
    IsWeakDriftSol U η b θ g u p := by
  rwa [← funext e]

/-- The equation with the mass one. -/
theorem weakSol_mass (hU : IsOpen U) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hu : IsH1 U u p)
    (hf : MemLp f 2 (volume.restrict U)) (h : IsWeakDriftSol U η b θ f u p) (θ' : ℝ) :
    IsWeakDriftSol U η b θ' (fun x => f x + (θ' - θ) * u x) u p := by
  intro φ hφ
  have i1 := integrableOn_lhs (η := η) (θ := θ) hU hb hb1 (isH1Loc_of_isH1 hu) hφ
  have i2 := integrableOn_rhs (U := U) (φ := φ) (f := fun x => (θ' - θ) * u x)
    (fun K _ hK => (hu.memLp.const_mul _).mono_measure (Measure.restrict_mono hK le_rfl)) hφ
  have i3 := integrableOn_rhs (U := U) (φ := φ) (f := f)
    (fun K _ hK => hf.mono_measure (Measure.restrict_mono hK le_rfl)) hφ
  simp only [add_mul (f _)]
  rw [integral_add i3 i2, ← h φ hφ, ← integral_add i1 i2]
  exact integral_congr_ae (.of_forall fun x => by ring)

/-- `𝖯^U f` is in `H¹(U)`, and it solves the equation. -/
theorem exists_killed_sol (hU : IsOpen U) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (η : ℝ)
    {r : ℝ} (hr : 0 < r) (hf : MemLp f 2 (volume.restrict U)) :
    ContinuousOn (killedMean U η b r f) U ∧ ∃ p, IsH1 U (killedMean U η b r f) p ∧
      IsWeakDriftSol U η b (r ^ 2)⁻¹ (fun x => (r ^ 2)⁻¹ * f x) (killedMean U η b r f) p := by
  obtain ⟨-, -, h1, p, h2, h3, -⟩ := Killed.Solves.proof U η (r ^ 2)⁻¹ b hU
    (.inl (by positivity)) hb hb1 f hf
  rw [funext (killedMean_eq U η b r f)]
  exact ⟨continuousOn_const.mul h1, _, h2.toIsH1.const_smul _, weakSol_const_mul _ h3⟩

theorem freeMean_univ (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {r : ℝ} (hr : 0 < r)
    (f : Plane → ℝ) (x : Plane) : killedMean univ 0 b r f x = resolventMean 0 b r f x := by
  rw [killedMean, (Killed.Order.proof univ univ 0 r b isOpen_univ isOpen_univ subset_rfl hr hb
    hb1).1 x, resolventMean]

theorem aesm_freeMean (b : Plane → Plane) (r : ℝ) (hf : Measurable f) :
    StronglyMeasurable (resolventMean 0 b r f) := by
  rw [funext (freeMean_eq b r f)]
  refine StronglyMeasurable.integral_prod_right' (f := fun p : Plane × Plane =>
    (r ^ 2)⁻¹ * yukawa (r ^ 2)⁻¹ (p.1 - p.2) * f p.2) ?_
  exact ((((Res.measurable_yukawa _).comp (measurable_fst.sub measurable_snd)).const_mul _).mul
    (hf.comp measurable_snd)).stronglyMeasurable

private noncomputable def cutVal (f : Plane → ℝ) (n : ℕ) : Plane → ℝ :=
  {x | |f x| ≤ n}.indicator f

private theorem measurable_cutVal (hf : Measurable f) (n : ℕ) : Measurable (cutVal f n) :=
  hf.indicator (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const)

private theorem abs_cutVal_le (f : Plane → ℝ) (n : ℕ) (x : Plane) : |cutVal f n x| ≤ n := by
  by_cases h : |f x| ≤ n
  · rwa [cutVal, indicator_of_mem (by exact h)]
  · rw [cutVal, indicator_of_notMem (by exact h), abs_zero]; positivity

private theorem enorm_cutVal_sub_le (f : Plane → ℝ) (n : ℕ) (x : Plane) :
    ‖cutVal f n x - f x‖ₑ ≤ ‖f x‖ₑ := by
  by_cases h : |f x| ≤ n
  · rw [cutVal, indicator_of_mem (by exact h)]; simp
  · rw [cutVal, indicator_of_notMem (by exact h), zero_sub, enorm_neg]

private theorem tendsto_cutVal (hf : Measurable f) {W : Plane → ℝ≥0∞} (hW : Measurable W)
    (h : ∫⁻ y, W y * ‖f y‖ₑ ^ 2 ≠ ∞) :
    Tendsto (fun n => ∫⁻ y, W y * ‖cutVal f n y - f y‖ₑ ^ 2) atTop (𝓝 0) := by
  have := tendsto_lintegral_of_dominated_convergence
    (F := fun n y => W y * ‖cutVal f n y - f y‖ₑ ^ 2)
    (f := fun _ => 0) (fun y => W y * ‖f y‖ₑ ^ 2)
    (fun n => hW.mul (((measurable_cutVal hf n).sub hf).enorm.pow_const 2))
    (fun n => .of_forall fun y => by
      simp only
      gcongr
      exact enorm_cutVal_sub_le f n y) h (.of_forall fun y => ?_)
  · simpa using this
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge |f y|
  filter_upwards [eventually_ge_atTop N] with n hn
  have : |f y| ≤ n := hN.trans (by exact_mod_cast hn)
  rw [cutVal, indicator_of_mem (by exact this)]; simp

private theorem closure_square_subset {l l' : ℝ} (h : l < l') :
    closure (openSquare (0 : Plane) l) ⊆ openSquare 0 l' := by
  have hc : IsClosed {x : Plane | ∀ i, |x i| ≤ l / 2} := by
    rw [show {x : Plane | ∀ i, |x i| ≤ l / 2} = ⋂ i, {x : Plane | |x i| ≤ l / 2} by ext; simp]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have h1 : openSquare (0 : Plane) l ⊆ {x : Plane | ∀ i, |x i| ≤ l / 2} := fun x hx i => by
    simpa using (hx i).le
  intro x hx i
  have h2 : |x i| ≤ l / 2 := closure_minimal h1 hc hx i
  simp only [PiLp.zero_apply, sub_zero]
  linarith

private theorem measurable_lintegral_law (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {r : ℝ}
    (hr : 0 < r) (hf : Measurable f) :
    Measurable fun x => ∫⁻ y, ‖f y‖ₑ ∂resolventLaw 0 b r x := by
  obtain ⟨C, c, -, H⟩ := Resolvent.Law.proof 0
  exact (Measure.measurable_lintegral hf.enorm).comp (H 0 r b le_rfl hr (by simp) hb hb1).1

private theorem enorm_mean_sub_le {κ κ' : Measure Plane} (h : κ' ≤ κ) (hf : Measurable f)
    (hg : Measurable g) (hgf : ∀ x, ‖g x‖ₑ ≤ ‖f x‖ₑ) (hfin : ∫⁻ y, ‖f y‖ₑ ∂κ ≠ ∞) :
    ‖(∫ y, g y ∂κ') - ∫ y, f y ∂κ'‖ₑ ≤ ∫⁻ y, ‖g y - f y‖ₑ ∂κ := by
  have h1 : Integrable f κ' := ⟨hf.aestronglyMeasurable,
    ((lintegral_mono' h le_rfl).trans_lt (lt_top_iff_ne_top.2 hfin))⟩
  have h2 : Integrable g κ' := h1.mono hg.aestronglyMeasurable (.of_forall fun x => by
    have := hgf x
    rwa [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at this)
  rw [← integral_sub h2 h1]
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono' h le_rfl)

private theorem enorm_cutVal_le (f : Plane → ℝ) (n : ℕ) (x : Plane) : ‖cutVal f n x‖ₑ ≤ ‖f x‖ₑ := by
  by_cases h : |f x| ≤ n
  · rw [cutVal, indicator_of_mem (by exact h)]
  · rw [cutVal, indicator_of_notMem (by exact h)]; simp

/-- `𝖧f` solves the equation in every square. -/
theorem exists_free_sol (hD : Killed.Data.Stmt) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (σ c l : ℝ)
    (b : Plane → Plane) (f : Plane → ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ c → c ≤ c₀ →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → Measurable f →
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(c * ‖y‖))) * ‖f y‖ₑ ^ 2 ≠ ∞ →
    ∃ q, IsH1 (openSquare 0 l) (resolventMean 0 b (√σ) f) q ∧
      IsWeakDriftSol (openSquare 0 l) 0 b σ⁻¹ (fun x => σ⁻¹ * f x)
        (resolventMean 0 b (√σ) f) q := by
  obtain ⟨C, c₀, hC, hc₀, H⟩ := exists_weighted
  refine ⟨c₀, hc₀, fun σ c l b f hσ hc hcc hb hb1 hf hfin => ?_⟩
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hr : 0 < √σ := Real.sqrt_pos.2 hσ0
  have hr2 : (√σ ^ 2)⁻¹ = σ⁻¹ := by rw [Real.sq_sqrt hσ0.le]
  set r := √σ with hrd
  set V := openSquare (0 : Plane) (l + 1) with hV
  have hVo : IsOpen V := LocalSpace.isOpen_square 0 _
  have hVm : MeasurableSet V := hVo.measurableSet
  have hUV : closure (openSquare (0 : Plane) l) ⊆ V := closure_square_subset (by linarith)
  have hfV : MemLp f 2 (volume.restrict V) :=
    memLp_two_of_lintegral hf.aestronglyMeasurable (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (lintegral_square_le hc f))
  have sol : ∀ F : Plane → ℝ, MemLp F 2 (volume.restrict V) →
      ContinuousOn (killedMean V 0 b r F) V ∧ ∃ p, IsH1 V (killedMean V 0 b r F) p ∧
        IsWeakDriftSol V 0 b σ⁻¹ (fun x => σ⁻¹ * F x) (killedMean V 0 b r F) p := fun F hF =>
    hr2 ▸ exists_killed_sol hVo hb hb1 0 hr hF
  set w : Plane → ℝ := fun x => resolventMean 0 b r f x - killedMean V 0 b r f x with hw
  set ws : ℕ → Plane → ℝ := fun n x =>
    resolventMean 0 b r (cutVal f n) x - killedMean V 0 b r (cutVal f n) x with hws
  have hdiff := fun n => (Killed.Difference.proof_of Killed.Solves.proof hD Resolvent.Law.proof
    V univ 0 r b hVo isOpen_univ (subset_univ _) hr hb hb1 (cutVal f n) n 0
    (measurable_cutVal hf n).aestronglyMeasurable
    (.of_forall fun x => by simpa using abs_cutVal_le f n x)).2
  simp only [freeMean_univ hb hb1 hr, hr2] at hdiff
  choose ps h1 h2 using hdiff
  -- the limit
  have hae : ∀ᵐ x ∂volume.restrict V, ∫⁻ y, ‖f y‖ₑ ∂resolventLaw 0 b r x ≠ ∞ := by
    have h3 := H σ c (l + 1) b f hσ hc hcc hf.aestronglyMeasurable
    have h4 := ae_lt_top' (μ := volume.restrict V)
      (f := fun x => (∫⁻ y, ‖f y‖ₑ ∂resolventLaw 0 b r x) ^ 2) ?_
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h3)
    · filter_upwards [h4] with x hx h'
      rw [h'] at hx
      simp at hx
    · exact ((measurable_lintegral_law hb hb1 hr hf).pow_const 2).aemeasurable
  have hwm : AEStronglyMeasurable w (volume.restrict V) :=
    (aesm_freeMean b r hf).aestronglyMeasurable.sub ((sol f hfV).1.aestronglyMeasurable hVm)
  have hcV : ∀ n, MemLp (cutVal f n) 2 (volume.restrict V) := fun n =>
    hfV.mono (measurable_cutVal hf n).aestronglyMeasurable (.of_forall fun x => by
      have := enorm_cutVal_le f n x
      rwa [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at this)
  have hwsm : ∀ n, AEStronglyMeasurable (ws n) (volume.restrict V) := fun n =>
    (aesm_freeMean b r (measurable_cutVal hf n)).aestronglyMeasurable.sub
      ((sol _ (hcV n)).1.aestronglyMeasurable hVm)
  set a : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (C * Real.exp (c * (l + 1))) *
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(c * ‖y‖))) * ‖cutVal f n y - f y‖ₑ ^ 2 with ha
  have ha0 : Tendsto (fun n => 2 ^ 2 * a n) atTop (𝓝 0) := by
    have h3 := tendsto_cutVal hf (W := fun y => ENNReal.ofReal (Real.exp (-(c * ‖y‖))))
      (by fun_prop) hfin
    have h4 := ENNReal.Tendsto.const_mul (a := 2 ^ 2) (ENNReal.Tendsto.const_mul
      (a := ENNReal.ofReal (C * Real.exp (c * (l + 1)))) h3 (.inr ENNReal.ofReal_ne_top))
      (.inr (by norm_num))
    simpa using h4
  have hle : ∀ n, ∫⁻ x in V, ‖ws n x - w x‖ₑ ^ 2 ≤ 2 ^ 2 * a n := fun n => by
    have h3 := H σ c (l + 1) b (fun y => cutVal f n y - f y) hσ hc hcc
      ((measurable_cutVal hf n).sub hf).aestronglyMeasurable
    refine le_trans (lintegral_mono_ae ?_) ((lintegral_const_mul' _ _ (by norm_num)).trans_le
      (mul_le_mul_right h3 _))
    filter_upwards [hae] with x hx
    rw [← mul_pow, two_mul]
    refine pow_le_pow_left' ?_ 2
    have e : ws n x - w x = (resolventMean 0 b r (cutVal f n) x - resolventMean 0 b r f x) -
        (killedMean V 0 b r (cutVal f n) x - killedMean V 0 b r f x) := by
      simp only [hws, hw]; ring
    rw [e]
    refine (enorm_sub_le).trans (add_le_add ?_ ?_)
    · exact enorm_mean_sub_le le_rfl hf (measurable_cutVal hf n) (enorm_cutVal_le f n) hx
    · exact enorm_mean_sub_le (killedLaw_le_resolventLaw V r x) hf (measurable_cutVal hf n)
        (enorm_cutVal_le f n) hx
  obtain ⟨p, hp1, hp2⟩ := exists_weakSol_of_tendsto (h := w) hD hVo (by positivity) hb hb1 h1 h2
    fun W hW _ hWV => by
      have hWV' : W ⊆ V := subset_closure.trans hWV
      have h3 : Tendsto (fun n => (2 ^ 2 * a n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        simpa using ha0.ennrpow_const (1 / 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
        (fun _ => zero_le) fun n => ?_
      have h4 : eLpNorm (fun x => ws n x - w x) 2 (volume.restrict W) ^ 2 ≤ 2 ^ 2 * a n := by
        have hm : AEStronglyMeasurable (fun x => ws n x - w x) (volume.restrict W) :=
          ((hwsm n).sub hwm).mono_measure (Measure.restrict_mono hWV' le_rfl)
        rw [Spaces.eLpNorm_two_sq hm]
        exact (lintegral_mono_set hWV').trans (hle n)
      calc _ = (eLpNorm (fun x => ws n x - w x) 2 (volume.restrict W) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num; rfl
        _ ≤ _ := ENNReal.rpow_le_rpow h4 (by norm_num)
  -- the sum
  have hUo := LocalSpace.isOpen_square 0 l
  have hUV' := subset_closure.trans hUV
  obtain ⟨-, q, hq1, hq2⟩ := sol f hfV
  have k1 : IsH1 (openSquare 0 l) w p := HarnackProof.isH1_of_isH1Loc hVo hUo
    ((Spaces.isBounded_openSquare 0 l)) hUV hp1
  have k2 := hq1.mono hUo hUV'
  have k3 := weakSol_add hUo hb hb1 k1 k2 MemLp.zero
    ((hfV.mono_measure (Measure.restrict_mono hUV' le_rfl)).const_mul σ⁻¹)
    (weakSol_mono hUV' hp2) (weakSol_mono hUV' hq2)
  have e : (fun x => w x + killedMean V 0 b r f x) = resolventMean 0 b r f :=
    funext fun x => by simp [hw]
  have k4 := LocalSpace.isH1_add k1 k2
  rw [show w + killedMean V 0 b r f = resolventMean 0 b r f from e] at k4
  rw [e] at k3
  exact ⟨p + q, k4, weakSol_congr_rhs k3 fun x => by simp⟩

end PlanarDrift.FlowClose
