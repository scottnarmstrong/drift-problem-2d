module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-! The integrals over the time which bound the kernel of `(θ-Δ)⁻¹` and its derivatives, for
`Bg.YukawaDeriv` (§5.1, §7.6, §10.4). -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift.Kernels

theorem integral_exp_neg_mul_Ioi {θ : ℝ} (hθ : 0 < θ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) = θ⁻¹ := by
  have := integral_exp_mul_Ioi (a := -θ) (by linarith) 0
  simp only [neg_mul] at this
  rw [this]; simp

theorem integrableOn_exp_neg_mul_Ioi {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(θ * t))) (Ioi 0) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -θ) (by linarith) 0

theorem exists_rpow_mul_exp_le {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c) :
    ∃ M, 0 < M ∧ ∀ t : ℝ, 0 < t → t ^ (-p) * Real.exp (-(c / t)) ≤ M := by
  set k := ⌈p⌉₊
  refine ⟨k.factorial / c ^ k + 1, by positivity, fun t ht => ?_⟩
  have hk : (0 : ℝ) ≤ k.factorial / c ^ k := by positivity
  have he : Real.exp (-(c / t)) ≤ 1 := Real.exp_le_one_iff.2 (by simp; positivity)
  rcases le_total t 1 with h | h
  · have h1 := Real.pow_div_factorial_le_exp (c / t) (by positivity) k
    have h2 : t ^ (-p) ≤ (t ^ k)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg ht.le]
      exact Real.rpow_le_rpow_of_exponent_ge ht h (neg_le_neg (Nat.le_ceil p))
    calc _ ≤ (t ^ k)⁻¹ * Real.exp (-(c / t)) := by gcongr
      _ = k.factorial / c ^ k * ((c / t) ^ k / k.factorial * Real.exp (-(c / t))) := by
        rw [div_pow]; field_simp
      _ ≤ k.factorial / c ^ k * (Real.exp (c / t) * Real.exp (-(c / t))) := by gcongr
      _ = k.factorial / c ^ k := by rw [← Real.exp_add]; simp
      _ ≤ _ := by linarith
  · have h2 : t ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)
    have h3 : 0 ≤ t ^ (-p) := by positivity
    have : t ^ (-p) * Real.exp (-(c / t)) ≤ 1 :=
      (mul_le_mul h2 he (Real.exp_pos _).le zero_le_one).trans (one_mul _).le
    linarith

theorem continuousOn_rpow_mul_exp (p c : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ (-p) * Real.exp (-(c / t))) (Ioi 0) := by
  intro t ht
  have ht' : t ≠ 0 := (mem_Ioi.1 ht).ne'
  exact ((Real.continuousAt_rpow_const t (-p) (Or.inl ht')).mul
    (continuousAt_const.div continuousAt_id ht').neg.rexp).continuousWithinAt

theorem integrableOn_rpow_mul_exp {p c : ℝ} (hp : 1 < p) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ (-p) * Real.exp (-(c / t))) (Ioi 0) := by
  obtain ⟨M, -, hM⟩ := exists_rpow_mul_exp_le (by linarith : 0 ≤ p) hc
  have hm := (continuousOn_rpow_mul_exp p c)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := M) (by simp)
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have := ht.1
    rw [Real.norm_of_nonneg (by positivity)]
    exact hM t ht.1
  · refine (integrableOn_Ioi_rpow_of_lt (a := -p) (by linarith) one_pos).mono'
      ((hm.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h0 : 0 < t := one_pos.trans ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by simp; positivity))

theorem integral_rpow_mul_exp_scale (p c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (-p) * Real.exp (-(c * r ^ 2 / t)) =
      r ^ (2 - 2 * p) * ∫ t in Ioi (0 : ℝ), t ^ (-p) * Real.exp (-(c / t)) := by
  have h := integral_comp_mul_left_Ioi
    (fun t => t ^ (-p) * Real.exp (-(c * r ^ 2 / t))) 0 (b := r ^ 2) (by positivity)
  rw [mul_zero] at h
  have e : ∫ t in Ioi (0 : ℝ), (r ^ 2 * t) ^ (-p) * Real.exp (-(c * r ^ 2 / (r ^ 2 * t))) =
      r ^ (-(2 * p)) * ∫ t in Ioi (0 : ℝ), t ^ (-p) * Real.exp (-(c / t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [Real.mul_rpow (by positivity) ht.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
      mul_assoc]
    congr 2
    · push_cast; ring
    · congr 2; field_simp
  rw [e, smul_eq_mul] at h
  have h2 : r ^ (2 - 2 * p) = r ^ 2 * r ^ (-(2 * p)) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_two]
  rw [h2, mul_assoc, h]
  field_simp

/-- The inequality between the arithmetic and geometric means, for the exponents. -/
theorem sqrt_mul_le {θ t r a b : ℝ} (hθ : 0 < θ) (ht : 0 < t) (ha : 0 ≤ a)
    (hab : 1 / 16 ≤ a * b) : √θ * r / 2 ≤ a * (θ * t) + b * r ^ 2 / t := by
  have h1 : √θ ^ 2 = θ := Real.sq_sqrt hθ.le
  have hb : 0 < b := by
    by_contra h
    have := mul_nonneg ha (neg_nonneg.2 (not_lt.1 h)); nlinarith
  have ha' : 0 < a := by
    rcases ha.eq_or_lt with h | h
    · rw [← h] at hab; norm_num at hab
    · exact h
  have h2 : a * (θ * t) + b * r ^ 2 / t - √θ * r / 2 =
      ((a * √θ * t - r / 4) ^ 2 + (a * b - 1 / 16) * r ^ 2) / (a * t) := by
    rw [← h1, Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp
    ring
  have h3 : 0 ≤ ((a * √θ * t - r / 4) ^ 2 + (a * b - 1 / 16) * r ^ 2) / (a * t) := by
    have := sub_nonneg.2 hab
    positivity
  linarith

/-- The time integral with a power, `n ≥ 1`. -/
theorem exists_integral_power_le {p : ℝ} (hp : 1 < p) : ∃ C, 0 < C ∧ ∀ θ r : ℝ, 0 < θ → 0 < r →
    IntegrableOn (fun t : ℝ => Real.exp (-(θ * t)) * (t ^ (-p) * Real.exp (-(r ^ 2 / (8 * t)))))
      (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) * (t ^ (-p) * Real.exp (-(r ^ 2 / (8 * t)))) ≤
      C * r ^ (2 - 2 * p) * Real.exp (-(√θ * r / 2)) := by
  refine ⟨(∫ t in Ioi (0 : ℝ), t ^ (-p) * Real.exp (-(1 / 16 / t))) + 1,
    add_pos_of_nonneg_of_pos (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => by
      positivity) one_pos, fun θ r hθ hr => ?_⟩
  have hi := (integrableOn_rpow_mul_exp hp (c := 1 / 16 * r ^ 2) (by positivity)).const_mul
    (Real.exp (-(√θ * r / 2)))
  have hle : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-(θ * t)) * (t ^ (-p) * Real.exp (-(r ^ 2 / (8 * t)))) ≤
        Real.exp (-(√θ * r / 2)) * (t ^ (-p) * Real.exp (-(1 / 16 * r ^ 2 / t))) := by
    intro t (ht : 0 < t)
    have h1 := sqrt_mul_le hθ ht zero_le_one (r := r) (b := 1 / 16) (by norm_num)
    rw [mul_left_comm, mul_left_comm (Real.exp (-(√θ * r / 2))), ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : r ^ 2 / (8 * t) = 1 / 16 * r ^ 2 / t + 1 / 16 * r ^ 2 / t := by field_simp; norm_num
    linarith
  have hm : AEStronglyMeasurable (fun t : ℝ => Real.exp (-(θ * t)) *
      (t ^ (-p) * Real.exp (-(r ^ 2 / (8 * t))))) (volume.restrict (Ioi 0)) := by
    have : Measurable fun t : ℝ => Real.exp (-(θ * t)) *
      (t ^ (-p) * Real.exp (-(r ^ 2 / (8 * t)))) := by fun_prop
    exact this.aestronglyMeasurable
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(θ * t)) *
      (t ^ (-p) * Real.exp (-(r ^ 2 / (8 * t))))) (Ioi 0) := by
    refine hi.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h0 : 0 < t := ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle t ht
  refine ⟨hint, (setIntegral_mono_on hint hi measurableSet_Ioi hle).trans ?_⟩
  rw [integral_const_mul, integral_rpow_mul_exp_scale p (1 / 16) hr]
  have : 0 ≤ r ^ (2 - 2 * p) * Real.exp (-(√θ * r / 2)) := by positivity
  linarith

/-- The time integral with the logarithm. -/
theorem integral_log_le {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-(θ * t)) * (t⁻¹ * Real.exp (-(r ^ 2 / (8 * t)))))
      (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) * (t⁻¹ * Real.exp (-(r ^ 2 / (8 * t)))) ≤
      28 * (1 + Real.posLog (√θ * r)⁻¹) * Real.exp (-(√θ * r / 2)) := by
  set E := Real.exp (-(√θ * r / 2)) with hE
  have hr2 : 0 < r ^ 2 := by positivity
  let g1 : ℝ → ℝ := fun t => θ * Real.exp (-(θ / 4 * t))
  let g2 : ℝ → ℝ := (Ioc 0 (r ^ 2)).indicator fun _ => 24 / r ^ 2
  let g3 : ℝ → ℝ := (Ioc (r ^ 2) θ⁻¹).indicator fun t => t⁻¹
  have i1 : IntegrableOn g1 (Ioi 0) := (integrableOn_exp_neg_mul_Ioi (by positivity)).const_mul θ
  have i2 : IntegrableOn g2 (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)).integrableOn
  have i3 : IntegrableOn g3 (Ioi 0) := by
    refine ((integrable_indicator_iff measurableSet_Ioc).2 ?_).integrableOn
    refine (ContinuousOn.integrableOn_Icc fun t ht => ?_).mono_set Ioc_subset_Icc_self
    exact (continuousAt_inv₀ (hr2.trans_le ht.1).ne').continuousWithinAt
  have v1 : ∫ t in Ioi (0 : ℝ), g1 t = 4 := by
    rw [integral_const_mul, integral_exp_neg_mul_Ioi (by positivity)]; field_simp
  have v2 : ∫ t in Ioi (0 : ℝ), g2 t = 24 := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
    simp [hr2.le]; field_simp
  have v3 : ∫ t in Ioi (0 : ℝ), g3 t ≤ 2 * Real.posLog (√θ * r)⁻¹ := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right
      (fun t (ht : t ∈ Ioc (r ^ 2) θ⁻¹) => mem_Ioi.2 (hr2.trans ht.1))]
    rcases le_total (r ^ 2) θ⁻¹ with h | h
    · rw [← intervalIntegral.integral_of_le h, integral_inv_of_pos hr2 (by positivity)]
      have : θ⁻¹ / r ^ 2 = ((√θ * r)⁻¹) ^ 2 := by
        rw [inv_pow, mul_pow, Real.sq_sqrt hθ.le, mul_inv]; rfl
      rw [this, Real.log_pow]
      push_cast
      have : Real.log (√θ * r)⁻¹ ≤ Real.posLog (√θ * r)⁻¹ := le_max_right _ _
      linarith
    · rw [Ioc_eq_empty (not_lt.2 h)]
      simp [Real.posLog_nonneg]
  have hle : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-(θ * t)) * (t⁻¹ * Real.exp (-(r ^ 2 / (8 * t)))) ≤
      E * (g1 t + g2 t + g3 t) := by
    intro t (ht : 0 < t)
    have h1 := sqrt_mul_le hθ ht (a := 3 / 4) (by norm_num) (r := r) (b := 1 / 12) (by norm_num)
    have h2 : Real.exp (-(θ * t)) * (t⁻¹ * Real.exp (-(r ^ 2 / (8 * t)))) ≤
        E * (t⁻¹ * (Real.exp (-(θ / 4 * t)) * Real.exp (-(r ^ 2 / (24 * t))))) := by
      rw [mul_left_comm, mul_left_comm E, hE, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have : r ^ 2 / (8 * t) = 1 / 12 * r ^ 2 / t + r ^ 2 / (24 * t) := by field_simp; norm_num
      linarith
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have a1 : 0 ≤ g1 t := by simp only [g1]; positivity
    have a2 : 0 ≤ g2 t := indicator_nonneg (fun _ _ => by positivity) t
    have a3 : 0 ≤ g3 t := indicator_nonneg (fun s hs => inv_nonneg.2 (hr2.trans hs.1).le) t
    have b1 : Real.exp (-(θ / 4 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by simp; positivity)
    have b2 : Real.exp (-(r ^ 2 / (24 * t))) ≤ 1 := Real.exp_le_one_iff.2 (by simp; positivity)
    by_cases c1 : t ≤ r ^ 2
    · have c2 : g2 t = 24 / r ^ 2 := indicator_of_mem (show t ∈ Ioc 0 (r ^ 2) from ⟨ht, c1⟩) _
      have c3 := Real.add_one_le_exp (r ^ 2 / (24 * t))
      have c4 : t⁻¹ * Real.exp (-(r ^ 2 / (24 * t))) ≤ 24 / r ^ 2 := by
        rw [Real.exp_neg, ← mul_inv, inv_le_comm₀ (by positivity) (by positivity)]
        calc (24 / r ^ 2)⁻¹ = t * (r ^ 2 / (24 * t)) := by field_simp
          _ ≤ _ := by gcongr; linarith
      calc _ = Real.exp (-(θ / 4 * t)) * (t⁻¹ * Real.exp (-(r ^ 2 / (24 * t)))) := by ring
        _ ≤ 1 * (24 / r ^ 2) := by gcongr
        _ ≤ _ := by linarith
    · by_cases c2 : t ≤ θ⁻¹
      · have c3 : g3 t = t⁻¹ := indicator_of_mem (show t ∈ Ioc (r ^ 2) θ⁻¹ from
          ⟨not_le.1 c1, c2⟩) _
        calc _ ≤ t⁻¹ * (1 * 1) := by gcongr
          _ ≤ _ := by linarith
      · have c3 : t⁻¹ ≤ θ := (inv_le_comm₀ ht hθ).2 (not_le.1 c2).le
        calc _ ≤ θ * (Real.exp (-(θ / 4 * t)) * 1) := by gcongr
          _ = g1 t := by simp [g1]
          _ ≤ _ := by linarith
  have hi := ((i1.add i2).add i3).const_mul E
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(θ * t)) *
      (t⁻¹ * Real.exp (-(r ^ 2 / (8 * t))))) (Ioi 0) := by
    refine hi.mono' ?_ ?_
    · have : Measurable fun t : ℝ => Real.exp (-(θ * t)) *
        (t⁻¹ * Real.exp (-(r ^ 2 / (8 * t)))) := by fun_prop
      exact this.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h0 : 0 < t := ht
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle t ht
  refine ⟨hint, (setIntegral_mono_on hint hi measurableSet_Ioi hle).trans ?_⟩
  rw [integral_const_mul]
  have e1 : ∫ t in Ioi (0 : ℝ), (g1 t + g2 t + g3 t) = 4 + 24 + ∫ t in Ioi (0 : ℝ), g3 t := by
    rw [← v1, ← v2, ← integral_add i1 i2]
    exact integral_add (i1.add i2) i3
  refine (mul_le_mul_of_nonneg_left (e1.le.trans (add_le_add_right v3 _))
    (Real.exp_pos _).le).trans ?_
  have := Real.posLog_nonneg (x := (√θ * r)⁻¹)
  have hE0 : 0 < E := Real.exp_pos _
  nlinarith [mul_nonneg hE0.le this]

end PlanarDrift.Kernels
