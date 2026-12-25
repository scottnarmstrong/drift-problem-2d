module

public import PlanarDrift.Proofs.Density.Suprema.Affine
public import PlanarDrift.Proofs.Model.SetupMaps

/-! `x.s910.Theta`, §10.1: the normalized norm of the Harnack ratio in `L⁴` of a disk. Proof of
`Density.Theta.Stmt` from `Density.HarnackRatio.Stmt`. Jensen's inequality enters as the inequality
between a convex function and its tangent. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace DensitySup

section Jensen

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ}

private theorem pow_four_integral_le (hf : Integrable f P) (hf4 : Integrable (fun x => f x ^ 4) P)
    (h0 : ∀ᵐ x ∂P, 0 ≤ f x) : (∫ x, f x ∂P) ^ 4 ≤ ∫ x, f x ^ 4 ∂P := by
  set m := ∫ x, f x ∂P with hm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae h0
  have h1 : ∫ x, (4 * m ^ 3 * f x - 3 * m ^ 4) ∂P ≤ ∫ x, f x ^ 4 ∂P := by
    refine integral_mono_ae ((hf.const_mul _).sub (integrable_const _)) hf4 ?_
    filter_upwards with x
    have : f x ^ 4 - (4 * m ^ 3 * f x - 3 * m ^ 4) =
        (f x - m) ^ 2 * ((f x + m) ^ 2 + 2 * m ^ 2) := by ring
    nlinarith [mul_nonneg (sq_nonneg (f x - m)) (add_nonneg (sq_nonneg (f x + m))
      (mul_nonneg zero_le_two (sq_nonneg m)))]
  rw [integral_sub (hf.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul, ← hm] at h1
  nlinarith

private theorem inv_integral_le (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ᵐ x ∂P, 0 < f x ∧ g x = (f x)⁻¹) (hm : 0 < ∫ x, f x ∂P) :
    (∫ x, f x ∂P)⁻¹ ≤ ∫ x, g x ∂P := by
  set m := ∫ x, f x ∂P with hm'
  have h1 : ∫ x, (2 * m⁻¹ - m⁻¹ ^ 2 * f x) ∂P ≤ ∫ x, g x ∂P := by
    refine integral_mono_ae ((integrable_const _).sub (hf.const_mul _)) hg ?_
    filter_upwards [h] with x ⟨hx, hgx⟩
    rw [hgx]
    have : (f x)⁻¹ - (2 * m⁻¹ - m⁻¹ ^ 2 * f x) = f x * ((f x)⁻¹ - m⁻¹) ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg hx.le (sq_nonneg ((f x)⁻¹ - m⁻¹))]
  rw [integral_sub (integrable_const _) (hf.const_mul _), integral_const_mul (m⁻¹ ^ 2) f,
    integral_const, probReal_univ, one_smul, ← hm'] at h1
  have : m⁻¹ ^ 2 * m = m⁻¹ := by field_simp
  linarith

end Jensen

/-- The uniform probability measure on a disk. -/
noncomputable def diskLaw (x : Plane) (d : ℝ) : Measure Plane :=
  (volume (ball x d))⁻¹ • volume.restrict (ball x d)

theorem isProbabilityMeasure_diskLaw (x : Plane) {d : ℝ} (hd : 0 < d) :
    IsProbabilityMeasure (diskLaw x d) := by
  refine ⟨?_⟩
  rw [diskLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos volume x hd).ne' measure_ball_lt_top.ne

theorem average_eq_diskLaw (x : Plane) (d : ℝ) (f : Plane → ℝ) :
    ⨍ y in ball x d, f y = ∫ y, f y ∂diskLaw x d := by
  rw [setAverage_eq', diskLaw]

theorem ae_diskLaw {x : Plane} {d : ℝ} {p : Plane → Prop} (h : ∀ y ∈ ball x d, p y) :
    ∀ᵐ y ∂diskLaw x d, p y :=
  Measure.ae_smul_measure ((ae_restrict_mem measurableSet_ball).mono h) _

theorem integrable_diskLaw {x : Plane} {d : ℝ} (hd : 0 < d) {f : Plane → ℝ}
    (hf : IntegrableOn f (ball x d)) : Integrable f (diskLaw x d) :=
  Integrable.smul_measure hf (ENNReal.inv_ne_top.2 (measure_ball_pos volume x hd).ne')

/-- The Harnack ratio around a point, measurable in the drift and the displacement. -/
theorem measurable_harnack_indicator (hH : Density.HarnackRatio.Stmt) {η d : ℝ} (hη : 0 ≤ η)
    (hd : 0 < d) (x : Plane) : Measurable fun q : Drift × Plane =>
      (closedBall x d).indicator (fun y => harnackRatio η q.1 d x y) q.2 := by
  have h := (hH.2.2.2 η d hη hd).2
  have hs : MeasurableSet {q : Drift × Plane | q.2 ∈ closedBall x d} :=
    measurable_snd measurableSet_closedBall
  refine measurable_of_measurable_union_cover _ _ hs hs.compl (by simp) ?_ ?_
  · have hm : Measurable fun a : {q : Drift × Plane | q.2 ∈ closedBall x d} =>
        (((⟨a.1.2 - x, by
          have h1 : a.1.2 ∈ closedBall x d := a.2
          rwa [mem_closedBall_zero_iff, ← dist_eq_norm]⟩ : closedBall (0 : Plane) d), x),
          a.1.1) := by
      refine Measurable.prodMk (Measurable.prodMk (Measurable.subtype_mk ?_) measurable_const) ?_
      · exact (measurable_snd.comp measurable_subtype_coe).sub_const x
      · exact measurable_fst.comp measurable_subtype_coe
    convert h.comp hm using 1
    funext a
    have h1 : a.1.2 ∈ closedBall x d := a.2
    simp only [Function.comp_apply]
    rw [indicator_of_mem h1, add_sub_cancel]
  · convert measurable_const (a := (0 : ℝ)) using 1
    funext a
    exact indicator_of_notMem (show a.1.2 ∉ closedBall x d from a.2) _

theorem integrableOn_harnack (hH : Density.HarnackRatio.Stmt) {η d : ℝ} (hη : 0 ≤ η) (hd : 0 < d)
    {b : Plane → Plane} (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) (x : Plane) :
    IntegrableOn (fun y => harnackRatio η b d x y ^ 4) (ball x d) := by
  obtain ⟨C, hC⟩ := hH.2.1 (η * d)
  have he : ∀ y, harnackRatio η b d x y = harnackRatio η (Drift.ofField b) d x y := fun y => by
    have h : (Drift.ofField b : Plane → Plane) =ᵐ[volume] b :=
      Drift.ofField_ae_eq hbm.aestronglyMeasurable (ae_of_all _ hb)
    rw [harnackRatio, harnackRatio, posSols_congr (ae_restrict_of_ae h)]
  have hm : AEStronglyMeasurable (fun y => harnackRatio η b d x y ^ 4)
      (volume.restrict (ball x d)) := by
    have h1 := ((measurable_harnack_indicator hH hη hd x).comp
      (measurable_prodMk_left (x := Drift.ofField b))).pow_const 4
    refine h1.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Function.comp_apply, indicator_of_mem (ball_subset_closedBall hy), he]
  have hfin : IsFiniteMeasure (volume.restrict (ball x d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine Integrable.of_bound hm (C ^ 4) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hxy : dist x y ≤ d := by
    rw [dist_comm]
    exact (mem_ball.1 hy).le
  have h1 := (hH.1 η d b x y hη hd hbm hb hxy).1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by linarith) (hC η d b x y hη hd le_rfl hbm hb hxy) 4

end DensitySup

open DensitySup

/-- `x.s910.Theta`: lower and upper bounds of `Θ_d`, (10.1), (10.2). -/
theorem Density.Theta.proof_of (hH : Density.HarnackRatio.Stmt) : Density.Theta.Stmt := by
  have hr4 : ∀ {a : ℝ}, 0 ≤ a → (a ^ (1 / 4 : ℝ)) ^ 4 = a := fun {a} ha => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  have hdist : ∀ {x y : Plane} {d : ℝ}, y ∈ ball x d → dist x y ≤ d := fun hy => by
    rw [dist_comm]
    exact (mem_ball.1 hy).le
  refine ⟨fun η d b x hη hd hbm hb => ?_, ?_, fun η d x hη hd => ?_⟩
  · have hP := isProbabilityMeasure_diskLaw x hd
    have hI := integrableOn_harnack hH hη hd hbm hb x
    have h1 : 1 ≤ ⨍ y in ball x d, harnackRatio η b d x y ^ 4 := by
      rw [average_eq_diskLaw]
      have : ∫ _, (1 : ℝ) ∂diskLaw x d = 1 := by simp
      rw [← this]
      refine integral_mono_ae (integrable_const _) (integrable_diskLaw hd hI) (ae_diskLaw ?_)
      exact fun y hy => one_le_pow₀ (hH.1 η d b x y hη hd hbm hb (hdist hy)).1
    have hθ1 : 1 ≤ theta η b d x := Real.one_le_rpow h1 (by norm_num)
    have hθ4 : theta η b d x ^ 4 = ⨍ y in ball x d, harnackRatio η b d x y ^ 4 :=
      hr4 (by linarith)
    refine ⟨hθ1, fun w hw => ?_⟩
    have hsub : closedBall x d ⊆ ball x (3 * d) := closedBall_subset_ball (by linarith)
    have hxm : x ∈ ball x (3 * d) := mem_ball_self (by linarith)
    have hx0 := hw.2 x hxm
    have hc : ContinuousOn w (closedBall x d) := by
      obtain ⟨⟨p, hp⟩, -⟩ := hw
      exact hp.continuousOn.mono hsub
    have hpos : ∀ y ∈ closedBall x d, 0 < w y := fun y hy => hw.2 y (hsub hy)
    have hK := isCompact_closedBall x d
    have hint : ∀ {f : Plane → ℝ}, ContinuousOn f (closedBall x d) → IntegrableOn f (ball x d) :=
      fun hf => (hf.integrableOn_compact hK).mono_set ball_subset_closedBall
    have c1 : ContinuousOn (fun y => w y / w x) (closedBall x d) := hc.div_const _
    have c2 : ContinuousOn (fun y => w x / w y) (closedBall x d) :=
      continuousOn_const.div hc fun y hy => (hpos y hy).ne'
    have hb1 : ⨍ y in ball x d, (w y / w x) ^ 4 ≤ theta η b d x ^ 4 := by
      rw [hθ4, average_eq_diskLaw, average_eq_diskLaw]
      refine integral_mono_ae (integrable_diskLaw hd (hint (c1.pow 4))) (integrable_diskLaw hd hI)
        (ae_diskLaw fun y hy => ?_)
      have hy0 := hpos y (ball_subset_closedBall hy)
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hx0).2
        ((hH.1 η d b x y hη hd hbm hb (hdist hy)).2 w hw).2) 4
    have hb2 : ⨍ y in ball x d, (w x / w y) ^ 4 ≤ theta η b d x ^ 4 := by
      rw [hθ4, average_eq_diskLaw, average_eq_diskLaw]
      refine integral_mono_ae (integrable_diskLaw hd (hint (c2.pow 4))) (integrable_diskLaw hd hI)
        (ae_diskLaw fun y hy => ?_)
      have hy0 := hpos y (ball_subset_closedBall hy)
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hy0).2
        ((hH.1 η d b x y hη hd hbm hb (hdist hy)).2 w hw).1) 4
    have i1 := integrable_diskLaw hd (hint c1)
    have i2 := integrable_diskLaw hd (hint c2)
    have hθ0 : 0 ≤ theta η b d x := by linarith
    have m1 : ∫ y, w y / w x ∂diskLaw x d ≤ theta η b d x := by
      refine le_of_pow_le_pow_left₀ four_ne_zero hθ0 (le_trans (pow_four_integral_le i1
        (integrable_diskLaw hd (hint (c1.pow 4))) (ae_diskLaw fun y hy => ?_)) ?_)
      · exact (div_pos (hpos y (ball_subset_closedBall hy)) hx0).le
      · rwa [← average_eq_diskLaw]
    have m2 : ∫ y, w x / w y ∂diskLaw x d ≤ theta η b d x := by
      refine le_of_pow_le_pow_left₀ four_ne_zero hθ0 (le_trans (pow_four_integral_le i2
        (integrable_diskLaw hd (hint (c2.pow 4))) (ae_diskLaw fun y hy => ?_)) ?_)
      · exact (div_pos hx0 (hpos y (ball_subset_closedBall hy))).le
      · rwa [← average_eq_diskLaw]
    have hmpos : 0 < ∫ y, w y / w x ∂diskLaw x d := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_diskLaw fun y hy => (div_pos (hpos y (ball_subset_closedBall hy)) hx0).le) i1]
      refine lt_of_lt_of_le ?_ (measure_mono (s := ball x d) fun y hy =>
        (div_pos (hpos y (ball_subset_closedBall hy)) hx0).ne')
      have : diskLaw x d (ball x d) = 1 := (prob_compl_eq_zero_iff measurableSet_ball).1
        (ae_diskLaw fun y hy => hy)
      rw [this]
      exact one_pos
    have m3 := (inv_integral_le i1 i2 (ae_diskLaw fun y hy =>
      ⟨div_pos (hpos y (ball_subset_closedBall hy)) hx0, (inv_div _ _).symm⟩) hmpos).trans m2
    have e : ⨍ y in ball x d, w y = w x * ∫ y, w y / w x ∂diskLaw x d := by
      rw [average_eq_diskLaw, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => (mul_div_cancel₀ _ hx0.ne').symm)
    refine ⟨⟨hint (c1.pow 4), hb1⟩, ⟨hint (c2.pow 4), hb2⟩, ?_, ?_⟩
    · rw [e, inv_mul_le_iff₀ (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_right m1 hx0.le
    · rw [e, mul_left_comm]
      refine le_mul_of_one_le_right hx0.le ?_
      rwa [inv_le_iff_one_le_mul₀ hmpos] at m3
  · obtain ⟨C, hC⟩ := hH.2.1 1
    refine ⟨max C 1, fun η d b x hη hd hA hbm hb => ?_⟩
    have hP := isProbabilityMeasure_diskLaw x hd
    have hm : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
    have h1 : ⨍ y in ball x d, harnackRatio η b d x y ^ 4 ≤ max C 1 ^ 4 := by
      rw [average_eq_diskLaw]
      have : ∫ _, max C 1 ^ 4 ∂diskLaw x d = max C 1 ^ 4 := by simp
      rw [← this]
      refine integral_mono_ae (integrable_diskLaw hd (integrableOn_harnack hH hη hd hbm hb x))
        (integrable_const _) (ae_diskLaw fun y hy => ?_)
      have h2 := (hH.1 η d b x y hη hd hbm hb (hdist hy)).1
      exact pow_le_pow_left₀ (by linarith) ((hC η d b x y hη hd hA hbm hb (hdist hy)).trans
        (le_max_left _ _)) 4
    have h0 : 0 ≤ ⨍ y in ball x d, harnackRatio η b d x y ^ 4 := by
      rw [average_eq_diskLaw]
      exact integral_nonneg fun y => by positivity
    refine le_of_pow_le_pow_left₀ four_ne_zero hm ?_
    rwa [theta, hr4 h0]
  · have hP := isProbabilityMeasure_diskLaw x hd
    have h1 : StronglyMeasurable (Function.uncurry fun (b : Drift) (y : Plane) =>
        (closedBall x d).indicator (fun y => harnackRatio η b d x y) y ^ 4) :=
      ((measurable_harnack_indicator hH hη hd x).pow_const 4).stronglyMeasurable
    have h2 := (h1.integral_prod_right (ν := diskLaw x d)).measurable.pow_const (1 / 4 : ℝ)
    convert h2 using 1
    funext b
    rw [theta, average_eq_diskLaw]
    congr 1
    refine integral_congr_ae (ae_diskLaw fun y hy => ?_)
    simp only
    rw [indicator_of_mem (ball_subset_closedBall hy)]

end PlanarDrift
