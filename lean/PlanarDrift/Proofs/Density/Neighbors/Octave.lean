module

public import PlanarDrift.Proofs.Bg.Basic.Disk
public import PlanarDrift.Proofs.Density.Neighbors.Averages
public import PlanarDrift.Proofs.Density.Neighbors.Chains

/-! One octave in the proof of Lemma 9.4, §9.2: `M̄_t(y; w) - M̄_{2t}(y; w)` is bounded by
one random variable, an average of chains with 17 steps of length `t/16`, which is determined by the
drift in the annulus `{t/6 < |x - y| < 5t/2}`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.NeighborChain

/-- The uniform measure on the four quarters of a square. -/
noncomputable def quarterMeasure : Measure (Fin 2 → Fin 2) := (4 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure quarterMeasure := ⟨by
  rw [quarterMeasure, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_pi, Fintype.card_fin, Fin.prod_const]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

lemma integral_quarterMeasure (g : (Fin 2 → Fin 2) → ℝ) :
    ∫ k, g k ∂quarterMeasure = 1 / 4 * ∑ k, g k := by
  rw [quarterMeasure, integral_smul_measure, integral_count, ENNReal.toReal_inv, smul_eq_mul]
  norm_num

/-- The step of the chains from `t x` to the centres of the quarters of the square with centre
`2 t x` and side `t/8`, in units of `t/16`. -/
noncomputable def octaveStep (q : Plane × (Fin 2 → Fin 2)) : Plane :=
  (ball (0 : Plane) 1 ×ˢ univ).indicator
    (fun q => (16 / 17 : ℝ) • (q.1 + (1 / 16 : ℝ) • quarter q.2)) q

lemma octaveStep_eq {q : Plane × (Fin 2 → Fin 2)} (hq : ‖q.1‖ < 1) :
    octaveStep q = (16 / 17 : ℝ) • (q.1 + (1 / 16 : ℝ) • quarter q.2) := by
  have h : q ∈ ball (0 : Plane) 1 ×ˢ (univ : Set (Fin 2 → Fin 2)) :=
    ⟨by simpa using hq, mem_univ _⟩
  exact indicator_of_mem h _

lemma measurable_octaveStep : Measurable octaveStep := by
  have h : Measurable fun q : Plane × (Fin 2 → Fin 2) => (1 / 16 : ℝ) • quarter q.2 :=
    ((measurable_of_countable quarter).comp measurable_snd).const_smul (1 / 16 : ℝ)
  exact ((measurable_fst.add h).const_smul (16 / 17 : ℝ)).indicator
    (isOpen_ball.measurableSet.prod .univ)

lemma abs_octaveStep_le (q : Plane × (Fin 2 → Fin 2)) (i : Fin 2) : |octaveStep q i| ≤ 1 := by
  by_cases hq : ‖q.1‖ < 1
  · have h1 : |q.1 i| ≤ ‖q.1‖ := PiLp.norm_apply_le q.1 i
    have h2 := abs_quarter_le q.2 i
    rw [octaveStep_eq hq]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [octaveStep, indicator_of_notMem fun h => hq (by simpa using h.1)]
    simp

lemma norm_quarter_le (k : Fin 2 → Fin 2) : ‖quarter k‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_two]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (abs_quarter_le k 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_quarter_le k 1) 2
  simp only [Real.norm_eq_abs]
  exact ⟨zero_le_one, by linarith⟩

/-- The disks of the chains lie in the annulus, §9.2. -/
lemma ball_octave_subset {t : ℝ} (ht : 0 < t) (y : Plane) {q : Plane × (Fin 2 → Fin 2)}
    (hq : 1 / 2 < ‖q.1‖ ∧ ‖q.1‖ < 1) {i : ℕ} (hi : i < 17) :
    ball (y + t • q.1 + ((i : ℝ) * (t / 16)) • octaveStep q) (5 * (t / 16)) ⊆
      annulus y (t / 6) (5 / 2 * t) := by
  intro z hz
  have hi' : (i : ℝ) ≤ 16 := by exact_mod_cast Nat.le_of_lt_succ hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  obtain ⟨a, ha⟩ : ∃ a : Plane, a = (t * (1 + (i : ℝ) / 17)) • q.1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Plane, e = (t * ((i : ℝ) / 17) / 16) • quarter q.2 := ⟨_, rfl⟩
  have e1 : y + t • q.1 + ((i : ℝ) * (t / 16)) • octaveStep q = y + (a + e) := by
    rw [octaveStep_eq hq.2, ha, he]; module
  have hθ : (i : ℝ) / 17 ≤ 16 / 17 := by linarith
  have hθ0 : 0 ≤ (i : ℝ) / 17 := by positivity
  obtain ⟨θ, hθe⟩ : ∃ θ : ℝ, θ = (i : ℝ) / 17 := ⟨_, rfl⟩
  rw [← hθe] at ha he hθ hθ0
  have hna : ‖a‖ = t * (1 + θ) * ‖q.1‖ := by
    rw [ha, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hne : ‖e‖ ≤ t * θ / 16 := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (norm_quarter_le _)
  have hlo : t * (1 + θ) * (1 / 2) ≤ ‖a‖ := by rw [hna]; gcongr; exact hq.1.le
  have hhi : ‖a‖ ≤ t * (1 + θ) := by
    rw [hna]; exact mul_le_of_le_one_right (by positivity) hq.2.le
  have h1 : ‖a + e‖ ≤ ‖a‖ + ‖e‖ := norm_add_le _ _
  have h2 : ‖a‖ - ‖e‖ ≤ ‖a + e‖ := by
    have := norm_sub_norm_le a (-e)
    rwa [norm_neg, sub_neg_eq_add] at this
  have hd : dist (y + (a + e)) y = ‖a + e‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  rw [e1, mem_ball] at hz
  have t1 := dist_triangle z (y + (a + e)) y
  have t2 := dist_triangle (y + (a + e)) z y
  rw [dist_comm (y + (a + e)) z] at t2
  rw [hd] at t1 t2
  have m1 : 0 ≤ t * θ := by positivity
  have m2 : t * θ ≤ t * (16 / 17) := by gcongr
  exact ⟨by linarith, by linarith⟩

/-- The random variable `D̄` of one octave, §9.2. -/
noncomputable def octaveSup (η : ℝ) (b : Plane → Plane) (t : ℝ) (y : Plane) : ℝ :=
  chainAvg η b (t / 16) 17 (ringMeasure.prod quarterMeasure) (fun q => y + t • q.1) octaveStep

section

variable {η t : ℝ}

lemma measurable_start (t : ℝ) (y : Plane) :
    Measurable fun q : Plane × (Fin 2 → Fin 2) => y + t • q.1 :=
  (measurable_fst.const_smul t).const_add y

lemma ae_start (hG : Density.Ring.Stmt) :
    ∀ᵐ q ∂ringMeasure.prod quarterMeasure, 1 / 2 < ‖q.1‖ ∧ ‖q.1‖ < 1 := by
  have := isProbabilityMeasure_ring hG
  exact Measure.quasiMeasurePreserving_fst.ae (ae_ringMeasure hG)

lemma octaveSup_nonneg (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η) (ht : 0 < t) (b : Drift)
    (y : Plane) : 0 ≤ octaveSup η b t y :=
  chainAvg_nonneg hS hη (by linarith) abs_octaveStep_le b

lemma measurable_octaveSup (hG : Density.Ring.Stmt) (hS : Density.NeighborSup.Stmt)
    (hη : 0 ≤ η) (ht : 0 < t) (y : Plane) : Measurable fun b : Drift => octaveSup η b t y := by
  have := isProbabilityMeasure_ring hG
  exact measurable_chainAvg hS hη (by linarith) (measurable_start t y) measurable_octaveStep
    abs_octaveStep_le

lemma octaveSup_cut (hG : Density.Ring.Stmt) (hS : Density.NeighborSup.Stmt) (hη : 0 ≤ η)
    (ht : 0 < t) (y : Plane) (b : Drift) :
    octaveSup η (Drift.cut (annulus y (t / 6) (5 / 2 * t)) b) t y = octaveSup η b t y :=
  chainAvg_cut hS hη (by linarith) abs_octaveStep_le (isOpen_annulus _ _ _)
    ((ae_start hG).mono fun _ hq _ hi => ball_octave_subset ht y hq hi) b

lemma lintegral_exp_octaveSup_le (hG : Density.Ring.Stmt) (hS : Density.NeighborSup.Stmt)
    {μ : Measure Drift} [IsProbabilityMeasure μ] {C₀ α T β : ℝ} (hη : 0 ≤ η) (ht : 0 < t)
    (htT : t / 16 ≤ T) (hβ : 0 < β) (hβα : 17 * β ≤ α) (hN : NeighborBound μ η C₀ α T)
    (y : Plane) : ∫⁻ b : Drift, ENNReal.ofReal (Real.exp (β * octaveSup η b t y)) ∂μ ≤
      ENNReal.ofReal (Real.exp (C₀ * (17 * β))) := by
  have := isProbabilityMeasure_ring hG
  have h := lintegral_exp_chainAvg_le (n := 17) (ν := ringMeasure.prod quarterMeasure) hS hη
    (by linarith) htT (measurable_start t y) measurable_octaveStep abs_octaveStep_le (by norm_num)
    hβ (by push_cast; exact hβα) hN
  rw [Nat.cast_ofNat] at h
  exact h

/-- The bound of one octave, §9.2. -/
lemma abs_ringLogMean_sub_le (hG : Density.Ring.Stmt) (hS : Density.NeighborSup.Stmt)
    (hR : Density.SolutionRules.Stmt) (hη : 0 ≤ η) (ht : 0 < t) (b : Drift) (y : Plane)
    {w : Plane → ℝ} (hw : w ∈ posSols η b (annulus y (t / 6) (5 / 2 * t))) :
    |ringLogMean t y w - ringLogMean (2 * t) y w| ≤ octaveSup η b t y := by
  have := isProbabilityMeasure_ring hG
  have hr : 0 < t / 16 := by linarith
  obtain ⟨p, hp⟩ := hw.1
  have hdc : Continuous fun z : Plane => dist z y := by fun_prop
  have hKc : IsCompact {z : Plane | 3 / 8 * t ≤ dist z y ∧ dist z y ≤ 17 / 8 * t} :=
    (isCompact_closedBall y (17 / 8 * t)).of_isClosed_subset
      ((isClosed_le continuous_const hdc).inter (isClosed_le hdc continuous_const))
        fun z hz => hz.2
  obtain ⟨f, B, hf, hB, hfw⟩ := exists_log hp.continuousOn hw.2 hKc
    fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hP2 : Measurable fun q : Plane × (Fin 2 → Fin 2) =>
      y + (2 * t) • q.1 + (t / 16) • quarter q.2 :=
    (measurable_start (2 * t) y).add
      (((measurable_of_countable quarter).comp measurable_snd).const_smul (t / 16))
  have i1 := integrable_average (ringMeasure.prod quarterMeasure) hf hB hr (measurable_start t y)
  have i2 := integrable_average (ringMeasure.prod quarterMeasure) hf hB hr hP2
  have e1 : ringLogMean t y w = ∫ q, (⨍ z in openSquare (y + t • q.1) (t / 16), f z)
      ∂(ringMeasure.prod quarterMeasure) := by
    rw [ringLogMean_eq hG ht y hfw fun z h h' => ⟨by linarith, by linarith⟩, integral_prod _ i1]
    simp
  have e2 : ringLogMean (2 * t) y w =
      ∫ q, (⨍ z in openSquare (y + (2 * t) • q.1 + (t / 16) • quarter q.2) (t / 16), f z)
        ∂(ringMeasure.prod quarterMeasure) := by
    rw [ringLogMean_eq hG (by linarith) y hfw fun z h h' => ⟨by linarith, by linarith⟩,
      integral_prod _ i2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [integral_quarterMeasure, show 2 * t / 16 = 2 * (t / 16) by ring, average_two hf hB _ hr]
  rw [e1, e2]
  refine abs_integral_sub_le hS hR hη hr (measurable_start t y) measurable_octaveStep
    abs_octaveStep_le b (isOpen_annulus _ _ _) hw ?_ i1 i2 ?_ ?_
  · exact (ae_start hG).mono fun _ hq _ hi => ball_octave_subset ht y hq hi
  · filter_upwards [ae_start hG] with q hq
    refine (hfw _ _ fun z hz => ?_).symm
    have h := dist_mem_of_square ht hq hz
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · filter_upwards [ae_start hG] with q hq
    have e : y + t • q.1 + (((17 : ℕ) : ℝ) * (t / 16)) • octaveStep q =
        y + (2 * t) • q.1 + (t / 16) • quarter q.2 := by
      rw [octaveStep_eq hq.2, Nat.cast_ofNat]; module
    rw [e]
    refine (hfw _ _ fun z hz => ?_).symm
    have h1 := square_subset_ball _ hr hz
    have h2 : dist (y + (2 * t) • q.1 + (t / 16) • quarter q.2) (y + (2 * t) • q.1) ≤ t / 16 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (norm_quarter_le _)
    have h3 : dist (y + (2 * t) • q.1) y = 2 * t * ‖q.1‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    rw [mem_ball] at h1
    have t1 := dist_triangle4 z (y + (2 * t) • q.1 + (t / 16) • quarter q.2) (y + (2 * t) • q.1) y
    have t2 := dist_triangle4 (y + (2 * t) • q.1) (y + (2 * t) • q.1 + (t / 16) • quarter q.2) z y
    rw [dist_comm (y + (2 * t) • q.1) (y + (2 * t) • q.1 + (t / 16) • quarter q.2),
      dist_comm (y + (2 * t) • q.1 + (t / 16) • quarter q.2) z] at t2
    have m1 : 2 * t * (1 / 2) ≤ 2 * t * ‖q.1‖ := by gcongr; exact hq.1.le
    have m2 : 2 * t * ‖q.1‖ ≤ 2 * t * 1 := by gcongr; exact hq.2.le
    exact ⟨by linarith, by linarith⟩

end

end PlanarDrift.NeighborChain
