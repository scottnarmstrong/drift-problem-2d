module

public import PlanarDrift.Proofs.Model.Resolvent.Identify

/-! Target `Resolvent.Equation` (§7.3): the resolvent equation as an identity of measures. It is
proved for the indicators of measurable sets, by the uniqueness of the solution. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace Res

variable {η r s : ℝ} {b : Plane → Plane}

/-- `P_r f = P_s(τ f + (1-τ)P_r f)` with `τ = s²/r²`, for bounded `f` and any two lengths. -/
theorem resolventMean_change (hη : 0 ≤ η) (hr : 0 < r) (hs : 0 < s) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {f : Plane → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) (x : Plane) :
    (∀ y, |resolventMean η b r f y| ≤ 1) ∧ Continuous (resolventMean η b r f) ∧
    resolventMean η b r f x = s ^ 2 / r ^ 2 * resolventMean η b s f x +
      (1 - s ^ 2 / r ^ 2) * resolventMean η b s (resolventMean η b r f) x := by
  have hDr := IsData.of_length hη hr hb hb1
  have hDs := IsData.of_length hη hs hb hb1
  have hP := isProbabilityMeasure_resolventLaw hs hDs x
  have h1 : ∀ y, |resolventMean η b r f y| ≤ 1 := fun y => by
    have := isProbabilityMeasure_resolventLaw hr hDr y
    have h := norm_integral_le_of_norm_le_const (μ := resolventLaw η b r y) (f := f) (C := 1)
      (.of_forall hf1)
    rwa [probReal_univ, mul_one] at h
  obtain ⟨C, c, hc, hS⟩ := Resolvent.Solves.proof (η * r)
  obtain ⟨-, u1, -, u3⟩ := hS η r b hη hr le_rfl hb hb1 f 0 1 hf.aestronglyMeasurable
    (.of_forall fun y => (hf1 y).trans
      (by rw [one_mul]; exact Real.one_le_exp (by positivity)))
  obtain ⟨κ, hκ, -, hU⟩ := exists_identify hη hs hb hb1
  set u := resolventMean η b r f with hu
  set τ := s ^ 2 / r ^ 2 with hτ
  refine ⟨h1, u1.continuous, ?_⟩
  have hum := u1.continuous.measurable
  have key := hU (fun y => τ * f y + (1 - τ) * u y) u (1 + |τ| + |1 - τ|)
    ((hf.const_mul τ).add (hum.const_mul _)).aestronglyMeasurable u1
    (.of_forall fun y => ?_) (fun y => ?_) (weak_of_squares fun l _ => ?_)
  · have h2 := congrFun key x
    have i1 : Integrable f (resolventLaw η b s x) :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall hf1)
    have i2 : Integrable u (resolventLaw η b s x) :=
      Integrable.of_bound hum.aestronglyMeasurable 1 (.of_forall h1)
    rw [h2, resolventMean, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul]
    rfl
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity)))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul_of_nonneg_left (hf1 y) (abs_nonneg τ)
    have a2 := mul_le_mul_of_nonneg_left (h1 y) (abs_nonneg (1 - τ))
    linarith
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity)))
    linarith [h1 y, abs_nonneg τ, abs_nonneg (1 - τ)]
  · have hfl := (memLp_square_of_growth (B := 1) hf.aestronglyMeasurable zero_le_one le_rfl
      (.of_forall fun y => by simpa using hf1 y) l).const_mul (r ^ 2)⁻¹
    have h0 : IsWeakDriftSol (openSquare 0 l) η b (s ^ 2)⁻¹ 0 0 0 := fun φ _ => by simp
    have h2 := weak_sub (θ := (r ^ 2)⁻¹) (θ' := (s ^ 2)⁻¹) hb hb1
      (isH1_square (isH1Loc_of_contDiff u1) 0 l) IsH1.zero hfl MemLp.zero (weak_restrict u3) h0
    rw [sub_zero, sub_zero] at h2
    refine fun φ hφ => (h2 φ hφ).trans (integral_congr_ae (.of_forall fun y => ?_))
    simp only [Pi.zero_apply, hτ]
    field_simp
    ring

theorem resolventLaw_apply (hη : 0 ≤ η) (hr : 0 < r) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {E : Set Plane} (hE : MeasurableSet E) (x : Plane) :
    resolventLaw η b r x E =
      ENNReal.ofReal (resolventMean η b r (E.indicator (1 : Plane → ℝ)) x) := by
  have := isProbabilityMeasure_resolventLaw hr (IsData.of_length hη hr hb hb1) x
  rw [resolventMean, integral_indicator_one hE, ofReal_measureReal]

theorem resolventMean_indicator_nonneg (E : Set Plane) (x : Plane) :
    0 ≤ resolventMean η b r (E.indicator (1 : Plane → ℝ)) x :=
  integral_nonneg fun y => indicator_nonneg (fun _ _ => zero_le_one' ℝ) y

theorem bind_apply_indicator (hη : 0 ≤ η) (hr : 0 < r) (hs : 0 < s) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {E : Set Plane} (hE : MeasurableSet E) (x : Plane) :
    (resolventLaw η b s x).bind (resolventLaw η b r) E =
      ENNReal.ofReal (resolventMean η b s
        (resolventMean η b r (E.indicator (1 : Plane → ℝ))) x) := by
  have hm : Measurable (resolventLaw η b r) := by
    obtain ⟨C, c, -, h⟩ := Resolvent.Law.proof (η * r)
    exact (h η r b hη hr le_rfl hb hb1).1
  have hP := isProbabilityMeasure_resolventLaw hs (IsData.of_length hη hs hb hb1) x
  have h1 : ∀ y, |E.indicator (1 : Plane → ℝ) y| ≤ 1 := fun y => by
    by_cases hy : y ∈ E <;> simp [hy]
  obtain ⟨u1, u2, -⟩ := resolventMean_change hη hr hs hb hb1 (measurable_one.indicator hE) h1 x
  rw [Measure.bind_apply hE hm.aemeasurable, resolventMean, ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound u2.measurable.aestronglyMeasurable 1 (.of_forall u1))
    (.of_forall fun y => resolventMean_indicator_nonneg E y)]
  exact lintegral_congr fun y => resolventLaw_apply hη hr hb hb1 hE y

end Res

/-- `u.model.res.all`, the resolvent equation, §7.3. -/
theorem Resolvent.Equation.proof : Resolvent.Equation.Stmt := by
  intro η r s b hη hs hsr hb hb1 x
  have hr : 0 < r := hs.trans_le hsr
  have t0 : 0 ≤ s ^ 2 / r ^ 2 := by positivity
  have t1 : 0 ≤ 1 - s ^ 2 / r ^ 2 := by
    rw [sub_nonneg]
    exact (div_le_one₀ (by positivity)).2 (by gcongr)
  have h1 : ∀ (E : Set Plane) (y : Plane), |E.indicator (1 : Plane → ℝ) y| ≤ 1 := fun E y => by
    by_cases hy : y ∈ E <;> simp [hy]
  have pos : ∀ (a c : ℝ) (E : Set Plane),
      0 ≤ resolventMean η b a (resolventMean η b c (E.indicator (1 : Plane → ℝ))) x := fun a c E =>
    integral_nonneg fun y => Res.resolventMean_indicator_nonneg E y
  constructor
  · ext E hE
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Res.bind_apply_indicator hη hr hs hb hb1 hE, Res.resolventLaw_apply hη hr hb hb1 hE,
      Res.resolventLaw_apply hη hs hb hb1 hE, ← ENNReal.ofReal_mul t0, ← ENNReal.ofReal_mul t1,
      ← ENNReal.ofReal_add (mul_nonneg t0 (Res.resolventMean_indicator_nonneg E x))
        (mul_nonneg t1 (pos s r E)),
      (Res.resolventMean_change hη hr hs hb hb1 (measurable_one.indicator hE) (h1 E) x).2.2]
  · ext E hE
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Res.bind_apply_indicator hη hs hr hb hb1 hE, Res.resolventLaw_apply hη hr hb hb1 hE,
      Res.resolventLaw_apply hη hs hb hb1 hE, ← ENNReal.ofReal_mul t0, ← ENNReal.ofReal_mul t1,
      ← ENNReal.ofReal_add (mul_nonneg t0 (Res.resolventMean_indicator_nonneg E x))
        (mul_nonneg t1 (pos r s E))]
    congr 1
    have h := (Res.resolventMean_change hη hs hr hb hb1 (measurable_one.indicator hE) (h1 E) x).2.2
    rw [h]
    field_simp
    ring

end PlanarDrift
