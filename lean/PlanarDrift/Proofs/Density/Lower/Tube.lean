module

public import PlanarDrift.Proofs.Density.Lower.GoodBarrier
public import PlanarDrift.Proofs.Density.Lower.Occupation
public import PlanarDrift.Proofs.Closing.Dirichlet2
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Model2

/-! `Density.LowerTube.Stmt`, Lemma 10.2 (ii), §10.1: a chain of disks along the axis of
the rectangle. The centres have the distance `s/4` here and not `s/2`, so that a closed disk with
radius `s/2` lies in the disk with radius `s` before it. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensLower

variable {η d c : ℝ} {b : Plane → Plane} {x : Plane}

/-- The centres of the chain, `x + (3/4 + i/64) d e₁`, `0 ≤ i ≤ 208`. -/
noncomputable def chainPoint (d : ℝ) (x : Plane) (i : ℕ) : Plane :=
  x + EuclideanSpace.single 0 ((3 / 4 + i / 64) * d)

theorem chainPoint_zero (d : ℝ) (x : Plane) :
    ball (chainPoint d x 0) (4 * (d / 16)) = tubeTarget d x := by
  rw [chainPoint, tubeTarget]; congr 1
  · norm_num
  · ring

theorem chainPoint_last (d : ℝ) (x : Plane) :
    ball (chainPoint d x 208) (d / 16) = tubeStart d x := by
  rw [chainPoint, tubeStart]; congr 3; push_cast; ring

theorem dist_chainPoint (hd : 0 < d) (x : Plane) (i : ℕ) :
    dist (chainPoint d x (i + 1)) (chainPoint d x i) = d / 64 := by
  rw [chainPoint, chainPoint, dist_eq_norm, add_sub_add_left_eq_sub, ← PiLp.single_sub,
    PiLp.norm_single]
  rw [show (3 / 4 + ((i + 1 : ℕ) : ℝ) / 64) * d - (3 / 4 + (i : ℝ) / 64) * d = d / 64 by
    push_cast; ring, Real.norm_of_nonneg (by positivity)]

theorem ball_chainPoint_subset (hd : 0 < d) (x : Plane) {i : ℕ} (hi : i ≤ 208) :
    ball (chainPoint d x i) (2 * (d / 16)) ⊆ tubeDomain d x := by
  have h1 : (i : ℝ) ≤ 208 := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  exact ball_subset_tubeDomain x (by nlinarith) (by nlinarith) (by linarith)

/-- `𝖦 1_K` in `U`. -/
theorem tubeTime_eq (η : ℝ) (b : Plane → Plane) (d : ℝ) (x y : Plane) : tubeTime η b d x y =
    (d ^ 2)⁻¹ * killedSol (tubeDomain d x) η b 0 ((tubeTarget d x).indicator 1) y := by
  rw [tubeTime, KilledB.killedSol_indicator (s := tubeTarget d x) isOpen_ball.measurableSet]

/-- The chain of §10.1. -/
theorem chain_le (hM : Good.MaxPrinciple.Stmt) (hS : Killed.Solves.Stmt) (hη : 0 ≤ η) (hd : 0 < d)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hc : 0 < c)
    (hD : DiskBarrier η b (chainPoint d x 0) (d / 16) c)
    (hR : ∀ i ≤ 208, RingBarrier η b (chainPoint d x i) (d / 16)) :
    ∀ y ∈ tubeStart d x, c / 256 * (1 / 10) ^ 208 ≤ tubeTime η b d x y := by
  have hs : 0 < d / 16 := by positivity
  obtain ⟨-, -, hvc, q, hq, he, -⟩ := hS (tubeDomain d x) η 0 b (isOpen_tubeDomain d x)
    (Or.inr ⟨le_rfl, isBounded_tubeDomain hd x⟩) hb hb1 _
    (KilledB.memLp_indicator_one (s := tubeTarget d x) isOpen_ball.measurableSet isBounded_ball _)
  set v := killedSol (tubeDomain d x) η b 0 ((tubeTarget d x).indicator 1) with hv
  have hi0 : ∀ y, 0 ≤ (tubeTarget d x).indicator (1 : Plane → ℝ) y :=
    indicator_nonneg fun _ _ => zero_le_one
  have hsup : IsSuper (tubeDomain d x) η b v q := by
    refine ⟨isOpen_tubeDomain d x, hq.toIsH1, hvc, fun y => integral_nonneg hi0,
      fun φ hφ hφ0 => ?_⟩
    rw [driftForm_eq_of_weakSol he hφ]
    exact integral_nonneg fun y => mul_nonneg (hi0 y) (hφ0 y)
  have hB0 : ball (chainPoint d x 0) (4 * (d / 16)) ⊆ tubeDomain d x := by
    rw [chainPoint_zero]; exact tubeTarget_subset hd x
  have h0 : ∀ y ∈ ball (chainPoint d x 0) (d / 16), c * (d / 16) ^ 2 ≤ v y := by
    refine hsup.disk hM hη hb hb1 hs hB0 (fun φ hφ hφ0 => ?_) hD
    rw [driftForm_eq_of_weakSol he (hφ.mono hB0), setIntegral_eq_integral_of_forall_compl_eq_zero
      fun y hy => hφ.eq_zero_of_notMem hy, setIntegral_eq_integral_of_forall_compl_eq_zero
      fun y hy => by rw [(hφ.mono hB0).eq_zero_of_notMem hy, mul_zero]]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)).le
    by_cases hy : y ∈ tubeTarget d x
    · simp [hy]
    · have : φ y = 0 := hφ.eq_zero_of_notMem (by rwa [chainPoint_zero])
      simp [this]
  have key : ∀ i ≤ 208, ∀ y ∈ ball (chainPoint d x i) (d / 16),
      c * (d / 16) ^ 2 * (1 / 10) ^ i ≤ v y := by
    intro i
    induction i with
    | zero => intro _ y hy; rw [pow_zero, mul_one]; exact h0 y hy
    | succ i ih =>
      intro hi y hy
      have h1 := hsup.step hM hη hb hb1 hs (ball_chainPoint_subset hd x hi)
        (by positivity : 0 < c * (d / 16) ^ 2 * (1 / 10) ^ i) (fun y hy => ih (by omega) y ?_)
        (hR (i + 1) hi) y hy
      · refine le_trans (le_of_eq ?_) h1
        rw [pow_succ]; ring
      · refine closedBall_subset_ball' ?_ hy
        rw [dist_chainPoint hd]
        linarith
  intro y hy
  have h1 := key 208 le_rfl y (by rwa [chainPoint_last])
  rw [tubeTime_eq, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h1
  ring

theorem tubeTime_eq_toReal (η : ℝ) (b : Plane → Plane) (d : ℝ) (x y : Plane) :
    tubeTime η b d x y =
      (d ^ 2)⁻¹ * (∫⁻ z in tubeTarget d x, killedDensity (tubeDomain d x) η b 0 y z).toReal := by
  have h : killedGreen (tubeDomain d x) η b 0 y (tubeTarget d x) =
      ∫⁻ z in tubeTarget d x, killedDensity (tubeDomain d x) η b 0 y z :=
    withDensity_apply _ isOpen_ball.measurableSet
  rw [tubeTime, Measure.real, h]

theorem measurable_kernel (hMe : Model.Measurable.Stmt.{0}) (hd : 0 < d) (x : Plane) :
    Measurable fun q : Drift × Plane × Plane =>
      killedDensity (tubeDomain d x) η q.1 0 q.2.1 q.2.2 := by
  have h0 : Measurable (Function.uncurry fun (b : Drift) (z : Plane) => b z) :=
    Drift.measurable_value
  have h1 := (hMe Drift (fun b => b) η 0 h0 fun b => b.norm_value_le).2
  have h2 := h1 (tubeDomain d x) (isOpen_tubeDomain d x)
  have h3 := h2 (Or.inr ⟨rfl, isBounded_tubeDomain hd x⟩)
  exact h3

theorem measurable_kernel_apply (y : Plane) (h1 : Measurable fun q : Drift × Plane × Plane =>
      killedDensity (tubeDomain d x) η q.1 0 q.2.1 q.2.2) :
    Measurable (Function.uncurry fun (b : Drift) (z : Plane) =>
      killedDensity (tubeDomain d x) η b 0 y z) := by
  have h3 : Measurable fun q : Drift × Plane => (q.1, y, q.2) := by fun_prop
  have h4 := h1.comp h3
  exact h4

theorem measurable_tubeTime (hMe : Model.Measurable.Stmt.{0}) (hd : 0 < d) (x y : Plane) :
    Measurable fun b : Drift => tubeTime η b d x y := by
  have h2 := (measurable_kernel_apply y (measurable_kernel (η := η) hMe hd x)).lintegral_prod_right
    (ν := volume.restrict (tubeTarget d x))
  have e : (fun b : Drift => tubeTime η b d x y) = fun b : Drift => (d ^ 2)⁻¹ *
      (∫⁻ z in tubeTarget d x, killedDensity (tubeDomain d x) η b 0 y z).toReal :=
    funext fun b => tubeTime_eq_toReal η b d x y
  rw [e]
  exact h2.ennreal_toReal.const_mul _

theorem tubeTime_cut (hL : Killed.Local.Stmt) (hd : 0 < d) (x y : Plane) (b : Drift) :
    tubeTime η (Drift.cut (tubeDomain d x) b) d x y = tubeTime η b d x y := by
  have hUo := isOpen_tubeDomain d x
  have h0 : ∀ᵐ z ∂volume.restrict (tubeDomain d x), Drift.cut (tubeDomain d x) b z = b z := by
    filter_upwards [ae_restrict_of_ae (Drift.cut_ae_eq b hUo.measurableSet),
      ae_restrict_mem hUo.measurableSet] with z hz hzU
    rw [hz, indicator_of_mem hzU]
  have h1 := (hL (tubeDomain d x) η 0 (Drift.cut (tubeDomain d x) b) b hUo
    (Or.inr ⟨le_rfl, isBounded_tubeDomain hd x⟩) (Drift.measurable_coe _) (Drift.norm_value_le _)
    b.measurable_coe b.norm_value_le h0).1 y
  rw [tubeTime, tubeTime, h1]

/-- §10.1, the measurability: the event is determined by the drift in the rectangle. -/
theorem measurableSet_tubeEvent (hS : Killed.Solves.Stmt) (hL : Killed.Local.Stmt)
    (hMe : Model.Measurable.Stmt.{0}) (γ : ℝ) (hd : 0 < d) (x : Plane) :
    MeasurableSet[Drift.sigma (tubeDomain d x)] (tubeEvent η γ d x) := by
  have hUo := isOpen_tubeDomain d x
  have hUb := isBounded_tubeDomain hd x
  have hKm : MeasurableSet (tubeTarget d x) := isOpen_ball.measurableSet
  have hy : ∀ y, Measurable[Drift.sigma (tubeDomain d x)] fun b : Drift => tubeTime η b d x y :=
    fun y => Drift.measurable_sigma (measurable_tubeTime hMe hd x y) (tubeTime_cut hL hd x y)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Plane
  have e : tubeEvent η γ d x =
      ⋂ y ∈ D ∩ tubeStart d x, {b : Drift | γ ≤ tubeTime η b d x y} := by
    ext b
    simp only [mem_iInter]
    refine ⟨fun h y hy => h y hy.2, fun h y hy => ?_⟩
    have hvc := (hS (tubeDomain d x) η 0 b hUo (Or.inr ⟨le_rfl, hUb⟩) b.measurable_coe
      b.norm_value_le _ (KilledB.memLp_indicator_one hKm isBounded_ball _)).2.2.1
    have hc : ContinuousOn (tubeTime η b d x) (tubeStart d x) := by
      rw [funext (tubeTime_eq η b d x)]
      exact (hvc.mono (tubeStart_subset hd x)).const_smul (d ^ 2)⁻¹
    have hcl : y ∈ closure (D ∩ tubeStart d x) := by
      rw [inter_comm]; exact hDd.open_subset_closure_inter isOpen_ball hy
    have hw : ContinuousWithinAt (tubeTime η b d x) (D ∩ tubeStart d x) y :=
      (hc y hy).mono inter_subset_right
    have hne : (nhdsWithin y (D ∩ tubeStart d x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact ge_of_tendsto hw (by filter_upwards [self_mem_nhdsWithin] with z hz using h z hz)
  rw [e]
  refine @MeasurableSet.biInter _ _ (Drift.sigma (tubeDomain d x)) _ _
    (hDc.mono inter_subset_left) fun y _ => hy y measurableSet_Ici

end DensLower

open DensLower in
/-- Lemma 10.2 (ii), §10.1, §10.1. -/
theorem Density.LowerTube.proof_of (hP : Good.Probability.Stmt) : Density.LowerTube.Stmt := by
  have hS := Killed.Solves.proof
  have hM := Good.MaxPrinciple.proof
  obtain ⟨δ₁, c₁, hδ₁, hc₁, hT⟩ := Good.ExitTime.proof
  obtain ⟨δ₂, hδ₂, hR⟩ := Good.ExitRing.proof
  obtain ⟨C, hC, hP⟩ := hP
  set c := min 1 c₁ with hc
  have hc0 : 0 < c := lt_min one_pos hc₁
  refine ⟨c / 256 * (1 / 10) ^ 208, 1, by positivity, one_pos, le_rfl, ?_, ?_,
    fun η d x _ hd => measurableSet_tubeEvent hS Killed.Local.proof Model.Measurable.proof _ hd x⟩
  · intro η d b x hη hd hηd hb hb1
    have hs : 0 < d / 16 := by positivity
    have h1 : η * (d / 16) ≤ 1 / 2 := by linarith
    exact chain_le hM hS hη hd hb hb1 hc0
      ((diskBarrier_of_small hη hs h1 hb hb1 _).mono (min_le_left _ _))
      fun i _ => ringBarrier_of_small hη hs (h1.trans (by norm_num)) hb hb1 _
  · intro μ _ Q hμ
    have hQ := hμ.nondegenerate
    obtain ⟨P₀, hP⟩ := hP μ Q hμ
    refine ⟨209 * C, P₀, fun Cst P hCst hPP => ?_⟩
    obtain ⟨η₁, hη₁, hP⟩ := hP Cst P hCst hPP
    set δ' := min (min δ₁ δ₂) 1 with hδ'
    have hδ0 : 0 < δ' := by positivity
    obtain ⟨η₂, hη₂, hs⟩ := exists_eta_of_eventually ((eventually_log_pow_mul_rpow_le
      (C * Cst * √P) 1 (by norm_num : (1 / 4 : ℝ) < 1 / 2)).and
        (eventually_const_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 4) hδ0)) hQ
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη R hR1 hI d hd x => ?_⟩
    have hη1 : η ∈ Ioc 0 η₁ := ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
    have hη2 : η ∈ Ioc 0 η₂ := ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
    have hd0 : 0 < d := one_pos.trans_le hd.1
    have hs0 : 0 < d / 16 := by positivity
    have hg := coupling_pos hη.1 hQ d
    obtain ⟨g1, g2⟩ := hs η hη2 d
    set g := coupling η Q d with hgdef
    set δ := C * Cst * (d / d) ^ (9 / 8 : ℝ) * √(P * g) * Real.log g⁻¹ with hδ
    have hδle : δ ≤ δ' := by
      refine le_trans (le_of_eq ?_) (g1.trans ((one_mul _).symm.le.trans g2))
      rw [hδ, div_self hd0.ne', Real.one_rpow, Real.sqrt_mul' _ hg.le, Real.sqrt_eq_rpow g]
      ring
    have hsub : (tubeEvent η (c / 256 * (1 / 10) ^ 208) d x)ᶜ ⊆ ⋃ i ∈ Finset.range 209,
        {b | ¬IsGoodSquare η (runningDiffusivity μ η d) d δ b (chainPoint d x i) d} := by
      intro b hb
      by_contra h
      simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_not, Finset.mem_range] at h
      refine hb (chain_le hM hS hη.1.le hd0 b.measurable_coe b.norm_value_le hc0
        (DiskBarrier.mono (c := c₁) (diskBarrier_of_good hS fun τ p => ?_) (min_le_right _ _))
        fun i hi => ringBarrier_of_good hS hs0 fun u h' p q => ?_)
      · exact hT η _ d δ b _ d (d / 16) (h 0 (by norm_num))
          (hδle.trans ((min_le_left _ _).trans (min_le_left _ _))) (by linarith) le_rfl τ p
      · exact hR η _ d δ b _ d (d / 16) (h i (by omega))
          (hδle.trans ((min_le_left _ _).trans (min_le_right _ _))) (by linarith) le_rfl u h' p q
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun i _ => hP η hη1 R hR1 hI d d δ (chainPoint d x i) hd le_rfl hδ
      (hδle.trans (min_le_right _ _))).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_self hd0.ne', one_pow, mul_one,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast; ring

end PlanarDrift
