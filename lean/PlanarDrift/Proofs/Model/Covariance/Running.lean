module

public import PlanarDrift.Proofs.Model.Covariance.Symmetry
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! Proof of `Running.Stmt` (§1.4): the integral in (1.10) converges absolutely and is a
multiple of the identity, and the second moment in (1.9) is finite and positive. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace CovFields

variable {η r : ℝ}

/-- The covariances of a field are integrable over `[0,1)² × ℝ²` if they decay exponentially. -/
theorem covIntegrable_of_decay {μ : Measure Drift} [IsProbabilityMeasure μ]
    {F : Drift → Plane → Plane} (hF : Measurable fun q : Drift × Plane => F q.1 q.2) {C c : ℝ}
    (hc : 0 < c) (hr : 0 < r) (h : ∀ i j x x', |cov[fun b => F b x i, fun b => F b x' j; μ]| ≤
      C * Real.exp (-(c * (dist x x' - 1) / r))) : CovIntegrable μ F := by
  intro i j
  have hcell : IsFiniteMeasure ((volume : Measure Plane).restrict unitCell) :=
    ⟨by rw [Measure.restrict_apply_univ, BgMean.volume_unitCell]; exact ENNReal.one_lt_top⟩
  have m0 (i : Fin 2) : Measurable fun q : Drift × Plane => F q.1 q.2 i :=
    (Basic.measurable_coord i).comp hF
  have m1 (i : Fin 2) : Measurable fun x : Plane => ∫ b, F b x i ∂μ :=
    ((m0 i).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have m2 (i : Fin 2) {g : Plane × Plane → Plane} (hg : Measurable g) :
      Measurable fun p : Drift × Plane × Plane => F p.1 (g p.2) i - ∫ b, F b (g p.2) i ∂μ := by
    have h1 : Measurable fun p : Drift × Plane × Plane => (p.1, g p.2) :=
      measurable_fst.prodMk (hg.comp measurable_snd)
    exact ((m0 i).comp h1).sub ((m1 i).comp (hg.comp measurable_snd))
  have hm : Measurable fun q : Plane × Plane =>
      cov[fun b => F b q.2 i, fun b => F b (q.2 + q.1) j; μ] :=
    (((m2 i measurable_snd).mul (m2 j (measurable_snd.add measurable_fst))).stronglyMeasurable
      |>.integral_prod_left' (μ := μ)).measurable
  have he : Integrable fun z : Plane => Real.exp (-(c / r * ‖z‖)) := by
    have := Kernels.integrable_norm_rpow_mul_exp (a := 0) two_pos (div_pos hc hr)
    simpa using this
  have hi : Integrable (fun q : Plane × Plane =>
      |C| * Real.exp (c / r) * Real.exp (-(c / r * ‖q.1‖)))
      (volume.prod (volume.restrict unitCell)) := (he.comp_fst _).const_mul _
  refine hi.mono' hm.aestronglyMeasurable (.of_forall fun q => ?_)
  refine (h i j q.2 (q.2 + q.1)).trans ?_
  rw [dist_self_add_right, mul_assoc, ← Real.exp_add,
    show c / r + -(c / r * ‖q.1‖) = -(c * (‖q.1‖ - 1) / r) by ring]
  gcongr
  exact le_abs_self _

/-- The second moment is bounded, uniformly in the drift and the starting point. -/
theorem lintegral_sq_le (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r) : ∃ K : ℝ,
    ∀ (b : Drift) (x : Plane), ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x) ≤
      ENNReal.ofReal K := by
  obtain ⟨C, c, hc, h⟩ := hL (η * r)
  refine ⟨2 * (r / c) ^ 2 * C, fun b x => ?_⟩
  have h1 (y : Plane) : ‖y - x‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * (r / c) ^ 2) *
      ENNReal.ofReal (Real.exp (c * ‖y - x‖ / r)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := Real.pow_div_factorial_le_exp (x := c * ‖y - x‖ / r) (by positivity) 2
    calc ‖y - x‖ ^ 2 = 2 * (r / c) ^ 2 * ((c * ‖y - x‖ / r) ^ 2 / (Nat.factorial 2 : ℝ)) := by
          rw [Nat.factorial_two]; field_simp; norm_num
      _ ≤ _ := by gcongr
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (p := 2 * (r / c) ^ 2) (by positivity)]
  exact mul_le_mul_right ((h η r b hη hr le_rfl b.measurable_coe b.norm_value_le).2 x).2 _

/-- The particle does not stay at its starting point. -/
theorem lintegral_sq_ne_zero (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift)
    (x : Plane) : ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x) ≠ 0 := by
  have := isProb hL hη hr b x
  intro h
  rw [lintegral_eq_zero_iff (by fun_prop)] at h
  have h1 : ∀ᵐ y ∂(resolventLaw η b r x), y ≠ x := (ac_law _ x).ae_le (Measure.ae_ne volume x)
  have h2 : ∀ᵐ y ∂(resolventLaw η b r x), False := by
    filter_upwards [h, h1] with y hy hne
    exact hne (sub_eq_zero.1 (by simpa using hy))
  exact h2.exists.elim fun _ h => h

theorem measurable_lintegral_sq (hM : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt)
    (hη : 0 ≤ η) (hr : 0 < r) : Measurable fun q : Drift × Plane =>
      ∫⁻ y, ‖y - q.2‖ₑ ^ 2 ∂(resolventLaw η q.1 r q.2) := by
  obtain ⟨K, hK, hKe⟩ := exists_kernel hM hL hη hr
  have h1 : Measurable (Function.uncurry fun (q : Drift × Plane) (y : Plane) =>
      ‖y - q.2‖ₑ ^ 2) := by fun_prop
  have h2 : Measurable fun q => ∫⁻ y, ‖y - q.2‖ₑ ^ 2 ∂(K q) := h1.lintegral_kernel_prod_right
  simpa only [hKe] using h2

/-- Bounded positive functions have finite positive integrals over probability spaces. -/
theorem lintegral_lintegral_ne {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α} [IsProbabilityMeasure ν]
    {g : Ω → α → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) (h0 : ∀ ω x, g ω x ≠ 0) {K : ℝ≥0∞}
    (hK : K ≠ ∞) (h1 : ∀ ω x, g ω x ≤ K) :
    ∫⁻ ω, ∫⁻ x, g ω x ∂ν ∂μ ≠ 0 ∧ ∫⁻ ω, ∫⁻ x, g ω x ∂ν ∂μ ≠ ∞ := by
  constructor
  · intro h
    rw [lintegral_eq_zero_iff hg.lintegral_prod_right] at h
    obtain ⟨ω, hω⟩ := h.exists
    simp only [Pi.zero_apply] at hω
    rw [lintegral_eq_zero_iff hg.of_uncurry_left] at hω
    obtain ⟨x, hx⟩ := hω.exists
    exact h0 ω x hx
  · refine ne_top_of_le_ne_top hK ?_
    calc _ ≤ ∫⁻ _, (∫⁻ _, K ∂ν) ∂μ := lintegral_mono fun ω => lintegral_mono (h1 ω)
      _ = K := by simp

/-- The integral in (1.9) is finite and positive. -/
theorem lintegral_running (hM : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt)
    (hη : 0 ≤ η) (hr : 0 < r) (μ : Measure Drift) [IsProbabilityMeasure μ] :
    ∫⁻ b : Drift, (∫⁻ x in unitCell, ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x)) ∂μ ≠ 0 ∧
    ∫⁻ b : Drift, (∫⁻ x in unitCell, ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x)) ∂μ ≠ ∞ := by
  obtain ⟨K, hK⟩ := lintegral_sq_le hL hη hr
  have : IsProbabilityMeasure ((volume : Measure Plane).restrict unitCell) :=
    ⟨by rw [Measure.restrict_apply_univ, BgMean.volume_unitCell]⟩
  exact lintegral_lintegral_ne
    (g := fun (b : Drift) (x : Plane) => ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x))
    (measurable_lintegral_sq hM hL hη hr) (lintegral_sq_ne_zero hL hη hr)
    ENNReal.ofReal_ne_top hK

end CovFields

open CovFields in
/-- The running quantities, §1.4. -/
theorem Running.proof_of (hM : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt)
    (hA : Resolvent.Affine.Stmt) (hC : Covariance.Marginals.Stmt)
    (hP : Covariance.Pointwise.Stmt) : Running.Stmt := by
  intro μ _ Q η r hμ hη hr
  have hF := measurable_mean hC hη hr
  obtain ⟨C, c, hc, h⟩ := hP (η * r)
  obtain ⟨h0, htop⟩ := lintegral_running hM hL hη hr μ
  have hpos : 0 < runningDiffusivity μ η r :=
    div_pos (ENNReal.toReal_pos h0 htop) (by positivity)
  refine ⟨covIntegrable_of_decay hF hc hr fun i j x x' =>
      (h μ Q η r hμ hη hr le_rfl i j x x').2.1,
    covIntegral_eq hμ hF (fun z b x => mean_shift hC hη hr z b x)
      (fun O b x => mean_conj hA hr O b x), hpos, ?_⟩
  rw [runningDiffusivity, mul_div_cancel₀ _ (by positivity), ENNReal.ofReal_toReal htop]

end PlanarDrift
