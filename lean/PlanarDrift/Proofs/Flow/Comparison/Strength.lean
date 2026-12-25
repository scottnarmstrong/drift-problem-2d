module

public import PlanarDrift.Proofs.Bg.Lattice.Sum
public import PlanarDrift.Proofs.Flow.Comparison.FarMain
public import PlanarDrift.Proofs.Flow.Comparison.Means
public import PlanarDrift.Proofs.Flow.Comparison.Shift
public import PlanarDrift.Proofs.Model.Resolvent.Solves
public import PlanarDrift.Statements.Flow.Units

/-! Proposition 7.13, the first value, §7.7: `a² Q_K` and the modified strength are sums of
covariances which are close if `|z|` is small, and small if `|z|` is large. We bound each difference
by the geometric mean of the two bounds, so the sum need not be divided. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowComparison

open Norms

variable {a K : ℝ}

/-- The means of polynomials of the second order are of class `C¹`. -/
theorem continuous_mean (ha : 0 ≤ a) (hK : 0 < K) (b : Drift) {f : Plane → ℝ} (hf : Continuous f)
    (h : ∀ x, |f x| ≤ 1 + ‖x‖ ^ 2) :
    (∀ x, Integrable f (resolventLaw a b K x)) ∧ Continuous (resolventMean a b K f) := by
  obtain ⟨C, c, hc, hS⟩ := Resolvent.Solves.proof (a * K)
  have h1 := hS a K b ha hK le_rfl b.measurable_coe b.norm_value_le f 0 (1 + 2 * (K / c) ^ 2)
    hf.aestronglyMeasurable (.of_forall fun x => (h x).trans ?_)
  · exact ⟨h1.1, h1.2.1.continuous⟩
  rw [sub_zero]
  have h2 := Real.pow_div_factorial_le_exp (x := c * ‖x‖ / K) (by positivity) 2
  rw [Nat.factorial_two] at h2
  have h3 : 1 ≤ Real.exp (c * ‖x‖ / K) := Real.one_le_exp (by positivity)
  have h4 : ‖x‖ ^ 2 = 2 * (K / c) ^ 2 * ((c * ‖x‖ / K) ^ 2 / ((2 : ℕ) : ℝ)) := by
    push_cast; field_simp
  rw [h4, add_mul]
  gcongr
  linarith

theorem abs_coord_le (x : Plane) (i : Fin 2) : |x i| ≤ 1 + ‖x‖ ^ 2 := by
  have h : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  nlinarith [sq_nonneg (‖x‖ - 1)]

theorem continuous_coord_mean (ha : 0 ≤ a) (hK : 0 < K) (b : Drift) (i : Fin 2) :
    (∀ x, Integrable (fun y : Plane => y i) (resolventLaw a b K x)) ∧
      Continuous (resolventMean a b K fun y => y i) :=
  continuous_mean ha hK b (EuclideanSpace.proj (𝕜 := ℝ) i).continuous fun x => abs_coord_le x i

theorem integrableOn_cell {f : Plane → ℝ} (hf : Continuous f) :
    IntegrableOn f (openSquare 0 1) := by
  refine (hf.continuousOn.integrableOn_compact (K := Metric.closedBall 0 1)
    (isCompact_closedBall 0 1)).mono_set fun x hx => ?_
  have := norm_sub_lt_one hx
  simp only [sub_zero] at this
  simpa using this.le

theorem integrableOn_fn {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w : LocalSpace ℓ) :
    IntegrableOn w.fn (openSquare 0 1) := by
  have := isProbability_cell 0
  exact (memLp_fn hℓ w).integrable one_le_two

/-- The error of the first field, in the cell `□_0`. -/
theorem enorm_mean_sub_le (ha : 0 ≤ a) (hK : 0 < K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (b : Drift)
    (w : LocalSpace ℓ) (i : Fin 2) :
    ‖-w.mean - cellMean₀ a K i 0 b‖ₑ ^ 2 ≤ ∫⁻ x in openSquare 0 1,
      ‖resolventMean a b K (fun y => y i) x - x i - w.fn x‖ₑ ^ 2 := by
  have h1 := (continuous_coord_mean ha hK b i).2
  have h2 : Continuous fun x : Plane => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have e : -w.mean - cellMean₀ a K i 0 b = ∫ x in openSquare 0 1,
      (resolventMean a b K (fun y => y i) x - x i - w.fn x) := by
    have e1 := integral_sub (integrableOn_cell (h1.sub h2)) (integrableOn_fn hℓ w)
    have e2 := integral_sub (integrableOn_cell h1) (integrableOn_cell h2)
    have e3 := integral_sub (integrableOn_cell h2) (integrableOn_cell h1)
    simp only [Pi.sub_apply] at e1
    rw [e1, e2, LocalSpace.mean, cellMean₀, e3]
    ring
  rw [e]
  exact enorm_integral_sq_le _

/-- The difference of two sums over the lattice. -/
theorem abs_tsum_sub_le {f h : (Fin 2 → ℤ) → ℝ} {S X T c W Cs : ℝ} (hf : HasSum f S) (hX : 0 ≤ X)
    (hT : 0 ≤ T) (hs : Summable (Bg.weight 0 (c / 2) W))
    (hs1 : ∑' x, Bg.weight 0 (c / 2) W x ≤ Cs * W ^ 2) (h1 : ∀ z, |f z - h z| ≤ X)
    (h2 : ∀ z, |f z - h z| ≤ T * Real.exp (-(c * ‖latticePoint z‖ / W))) :
    |S - ∑' z, h z| ≤ √(X * T) * (Cs * W ^ 2) := by
  have h3 : ∀ z, ‖f z - h z‖ ≤ √(X * T) * Bg.weight 0 (c / 2) W z := fun z => by
    have e : √(X * T) * Bg.weight 0 (c / 2) W z =
        √(X * (T * Real.exp (-(c * ‖latticePoint z‖ / W)))) := by
      rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hX hT), ← Real.exp_half, Bg.weight, pow_zero,
        div_one]
      congr 2; ring
    rw [e, Real.norm_eq_abs]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul (h1 z) (h2 z) (abs_nonneg _) hX
  have h4 := Summable.of_norm_bounded (hs.mul_left _) h3
  have h5 : Summable h := by simpa using hf.summable.sub h4
  rw [← hf.tsum_eq, ← hf.summable.tsum_sub h5, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (hs.mul_left _).hasSum h3).trans ?_
  rw [tsum_mul_left]
  gcongr

/-- The first value of Proposition 7.13, §7.7. -/
theorem abs_strength_sub_le (hFO : Flow.Observables.Stmt) {μ : Measure Drift}
    [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q) (ha : 0 ≤ a) (hK : 1 ≤ K) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} {ε m T₁ T₂ c c₀ Cs : ℝ} (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hc' : c₀ ≤ 1 / 200)
    (hs : Summable (Bg.weight 0 (c₀ / 2) (K ^ 2 + ℓ)))
    (hs1 : ∑' x, Bg.weight 0 (c₀ / 2) (K ^ 2 + ℓ) x ≤ Cs * (K ^ 2 + ℓ) ^ 2)
    (h1 : ∫⁻ b : Drift, (∫⁻ x in openSquare 0 1, ‖resolventMean a b K (fun y => y 0) x - x 0 -
      (linearField K R D 0 b 0).fn x‖ₑ ^ 2) ∂μ ≤ ENNReal.ofReal (ε ^ 2))
    (h2 : StronglyMeasurable fun b => linearField K R D 0 b 0)
    (h3 : ∀ b, ‖linearField K R D 0 b 0‖ ≤ m)
    (h4 : ∀ z : Fin 2 → ℤ, |cov[fun b => (K ^ 2)⁻¹ * (linearField K R D 0 b 0).mean,
      fun b => (K ^ 2)⁻¹ * (linearField K R D 0 b z).mean; μ]| ≤
        T₂ * Real.exp (-(‖latticePoint z‖ / (200 * (K + ℓ)))))
    (h5 : ∀ z : Fin 2 → ℤ, MemLp (cellMean₀ a K 0 (latticePoint z)) 2 μ ∧
      |cov[cellMean₀ a K 0 0, cellMean₀ a K 0 (latticePoint z); μ]| ≤
        T₁ * K ^ 4 * Real.exp (-(c * ‖latticePoint z‖ / K ^ 2))) :
    |a ^ 2 * runningStrength μ a K - modifiedStrength μ K R D| ≤
      √(ε * (2 * ((ℓ : ℝ) ^ 2 * m) + ε) * (T₁ + T₂)) * (Cs * (K ^ 2 + ℓ) ^ 2) := by
  have hK0 : 0 < K := by linarith
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨o1, o2, -⟩ := hFO μ Q hμ a K ha hK0
  set θ := (K ^ 2)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ hK2
  -- the two fields
  set U : (Fin 2 → ℤ) → Drift → ℝ := fun z => cellMean₀ a K 0 (latticePoint z) with hU
  set V : (Fin 2 → ℤ) → Drift → ℝ := fun z b => -(linearField K R D 0 b z).mean with hV
  have hUcov : ∀ z, cov[fun b : Drift => ∫ y in openSquare 0 1, a * resolventMean a b K b y 0,
      fun b : Drift => ∫ y in openSquare (latticePoint z) 1, a * resolventMean a b K b y 0; μ] =
        θ ^ 2 * cov[U 0, U z; μ] := fun z => by
    have e : ∀ w : Plane, (fun b : Drift => ∫ y in openSquare w 1, a * resolventMean a b K b y 0) =
        fun b => θ * cellMean₀ a K 0 w b := fun w => by
      ext1 b
      simp only [o1]
      exact integral_const_mul _ _
    rw [e, e, covariance_const_mul_left, covariance_const_mul_right]
    simp only [hU, latticePoint_zero]
    ring
  have hVcov : ∀ z, cov[fun b => θ * (linearField K R D 0 b 0).mean,
      fun b => θ * (linearField K R D 0 b z).mean; μ] = θ ^ 2 * cov[V 0, V z; μ] := fun z => by
    have e : ∀ w, (fun b => θ * (linearField K R D 0 b w).mean) = fun b => (-θ) * V w b :=
        fun w => by
      ext1 b; simp [hV]
    rw [e, e, covariance_const_mul_left, covariance_const_mul_right]
    ring
  -- stationarity
  obtain ⟨I, hI, hIb⟩ := exists_functional hℓ (f := fun _ => 1) measurable_const
    fun _ _ => by simp
  have hI' : ∀ w : LocalSpace (ℓ : ℝ), I w = w.mean := fun w => by simp [hI, LocalSpace.mean]
  have hVm : AEStronglyMeasurable (V 0) μ := by
    simp only [hV, ← hI']
    exact (I.continuous.comp_stronglyMeasurable h2).neg.aestronglyMeasurable
  have hU0 : U 0 = cellMean₀ a K 0 0 := by simp only [hU, latticePoint_zero]
  have hUL : ∀ z, MemLp (U z) 2 μ := fun z => (h5 z).1
  have hmp : ∀ z : Fin 2 → ℤ, MeasurePreserving (Drift.shift (latticePoint z)) μ μ := fun z =>
    ⟨(Drift.continuous_shift _).measurable, hμ.stationary z⟩
  have hUz : ∀ z, U z = U 0 ∘ Drift.shift (latticePoint z) := fun z => by
    ext1 b
    rw [hU0]
    exact cellMean₀_shift a hK0 (fun b x => (integrable_disp Resolvent.Law.proof ha hK0 b x 0).1)
      (fun b x i => (continuous_coord_mean ha hK0 b i).1 x) 0 _ b
  have hVz : ∀ z, V z = V 0 ∘ Drift.shift (latticePoint z) := fun z => by
    ext1 b
    simp only [hV, Function.comp_apply, linearField_shift]
  have hV0 : eLpNorm (V 0) 2 μ ≤ ENNReal.ofReal ((ℓ : ℝ) ^ 2 * m) := by
    refine (eLpNorm_le_of_ae_bound hVm (C := (ℓ : ℝ) ^ 2 * m) (.of_forall fun b => ?_)).trans ?_
    · simp only [hV, norm_neg, ← hI', Real.norm_eq_abs]
      exact (hIb _).trans (by gcongr; exact h3 b)
    · rw [measure_univ, ENNReal.one_rpow, one_mul]
  have hd0 : eLpNorm (V 0 - U 0) 2 μ ≤ ENNReal.ofReal ε := by
    refine eLpNorm_two_le (hVm.sub (hUL 0).aestronglyMeasurable) hε
      ((lintegral_mono fun b => ?_).trans h1)
    simp only [Pi.sub_apply, hU0, hV]
    exact enorm_mean_sub_le ha hK0 hℓ b _ 0
  have hVb : ∀ z, eLpNorm (V z) 2 μ ≤ ENNReal.ofReal ((ℓ : ℝ) ^ 2 * m) := fun z => by
    rw [hVz, eLpNorm_comp_measurePreserving hVm (hmp z)]; exact hV0
  have hdz : ∀ z, eLpNorm (fun b => V z b - U z b) 2 μ ≤ ENNReal.ofReal ε := fun z => by
    have e : (fun b => V z b - U z b) = (V 0 - U 0) ∘ Drift.shift (latticePoint z) := by
      rw [hVz z, hUz z]; rfl
    rw [e, eLpNorm_comp_measurePreserving (hVm.sub (hUL 0).aestronglyMeasurable) (hmp z)]
    exact hd0
  have hM : 0 ≤ (ℓ : ℝ) ^ 2 * m := by positivity
  rw [modifiedStrength]
  refine abs_tsum_sub_le o2 (by positivity) (by positivity) hs hs1 (fun z => ?_) fun z => ?_
  · rw [hUcov, hVcov, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hθ0.le hθ1)).trans ?_
    exact abs_cov_sub_le (memLp_of_le (hVb 0)) (memLp_of_le (hVb z)) (hUL 0) (hUL z) hM hε
      (hVb 0) (hVb z) (hdz 0) (hdz z)
  · refine (abs_sub _ _).trans ?_
    set r := ‖latticePoint z‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    rw [add_mul]
    refine add_le_add ?_ ((h4 z).trans ?_)
    · rw [hUcov, abs_mul, abs_of_nonneg (by positivity), hU0]
      calc _ ≤ θ ^ 2 * (T₁ * K ^ 4 * Real.exp (-(c * r / K ^ 2))) := by
            gcongr; exact (h5 z).2
        _ = T₁ * Real.exp (-(c * r / K ^ 2)) := by rw [hθ]; field_simp
        _ ≤ _ := by
          have h6 : c₀ * r / (K ^ 2 + ℓ) ≤ c * r / K ^ 2 :=
            div_le_div₀ (mul_nonneg (hc₀.le.trans hc) hr0) (by gcongr) (by positivity)
              (by linarith)
          gcongr
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hT₂
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : K ≤ K ^ 2 := by nlinarith
      calc c₀ * r * (200 * (K + ℓ)) ≤ 1 / 200 * r * (200 * (K ^ 2 + ℓ)) := by gcongr
        _ = _ := by ring

end PlanarDrift.FlowComparison

end
