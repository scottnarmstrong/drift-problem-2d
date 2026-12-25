module

public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Proofs.Flow.Units.Law

/-! The second moment of `X_{T_r}`, expanded, and its integral over the unit square, for the last
two clauses of `Flow.Observables` (§7.4, §7.7). -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowUnits

variable {η r : ℝ}

theorem isProb_law (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (x : Plane) :
    IsProbabilityMeasure (resolventLaw η b r x) := by
  obtain ⟨C, c, -, h⟩ := hL (η * r)
  exact ((h η r b hη hr le_rfl b.measurable_coe b.norm_value_le).2 x).1

/-- The second moment is bounded, uniformly in the drift and the starting point. -/
theorem secondMom_le (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r) :
    ∃ K : ℝ, ∀ (b : Drift) (x : Plane), secondMom η b r x ≤ ENNReal.ofReal K := by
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

theorem memLp_id (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (x : Plane) :
    MemLp (fun y : Plane => y) 2 (resolventLaw η b r x) := by
  have := isProb_law hL hη hr b x
  obtain ⟨K, hK⟩ := secondMom_le hL hη hr
  have h1 : MemLp (fun y : Plane => y - x) 2 (resolventLaw η b r x) := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (by fun_prop)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact (hK b x).trans_lt ENNReal.ofReal_lt_top
  refine (h1.add (memLp_const x)).ae_eq (.of_forall fun y => ?_)
  simp only [Pi.add_apply]
  exact sub_add_cancel y x

theorem integrable_coord (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift)
    (x : Plane) (i : Fin 2) : Integrable (fun y : Plane => y i) (resolventLaw η b r x) := by
  have := isProb_law hL hη hr b x
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
    ((memLp_id hL hη hr b x).integrable one_le_two)

/-- The square of §7.4 is expanded. -/
theorem expand (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (x : Plane) :
    resolventMean η b r (fun y => ‖y‖ ^ 2) x -
      2 * ∑ i, x i * resolventMean η b r (fun y => y i) x + ‖x‖ ^ 2 =
      (secondMom η b r x).toReal := by
  have := isProb_law hL hη hr b x
  have h2 : Integrable (fun y : Plane => ‖y‖ ^ 2) (resolventLaw η b r x) :=
    (memLp_id hL hη hr b x).integrable_norm_pow two_ne_zero
  have hi := integrable_coord hL hη hr b x
  have h3 : Integrable (fun y : Plane => 2 * (x 0 * y 0 + x 1 * y 1)) (resolventLaw η b r x) :=
    (((hi 0).const_mul _).add ((hi 1).const_mul _)).const_mul _
  have h4 : (secondMom η b r x).toReal = ∫ y, ‖y - x‖ ^ 2 ∂(resolventLaw η b r x) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => by positivity) (by fun_prop),
      secondMom]
    congr 1
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h5 (y : Plane) : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * (x 0 * y 0 + x 1 * y 1) + ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs,
      sq_abs]
    ring
  rw [h4]
  simp only [h5]
  have h6 : Integrable (fun y : Plane => ‖y‖ ^ 2 - 2 * (x 0 * y 0 + x 1 * y 1))
      (resolventLaw η b r x) := h2.sub h3
  rw [integral_add h6 (integrable_const _), integral_sub h2 h3, integral_const_mul,
    integral_add ((hi 0).const_mul _) ((hi 1).const_mul _), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  simp only [resolventMean, Fin.sum_univ_two]

/-- The last two clauses of `Flow.Observables`. -/
theorem moment_square (hA : Resolvent.Affine.Stmt) (hL : Resolvent.Law.Stmt)
    (hM : Model.Measurable.Stmt.{0}) {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}
    (hμ : IsDriftLaw μ Q) (hη : 0 ≤ η) (hr : 0 < r) :
    Integrable (fun b : Drift => ∫ x in openSquare 0 1, (secondMom η b r x).toReal) μ ∧
    (4 * r ^ 2)⁻¹ * ∫ b : Drift, (∫ x in openSquare 0 1, (secondMom η b r x).toReal) ∂μ =
      runningDiffusivity μ η r := by
  obtain ⟨K, hK⟩ := secondMom_le hL hη hr
  have hm := measurable_secondMom (η := η) hM hr
  have h1 (b : Drift) : Measurable fun x => secondMom η b r x := by
    have h := hm.comp (measurable_prodMk_left (x := b) (β := Plane))
    simp only [Function.comp_def] at h
    exact h
  set A := ENNReal.ofReal K * volume (openSquare 0 1)
  have hA' : A < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (Spaces.volume_openSquare_ne_top 0 1).lt_top
  have h2 (b : Drift) : ∫⁻ x in openSquare 0 1, secondMom η b r x ≤ A :=
    (lintegral_mono fun x => hK b x).trans_eq (setLIntegral_const _ _)
  have h3 (b : Drift) : ∫ x in openSquare 0 1, (secondMom η b r x).toReal =
      (∫⁻ x in openSquare 0 1, secondMom η b r x).toReal :=
    integral_toReal (h1 b).aemeasurable
      (.of_forall fun x => (hK b x).trans_lt ENNReal.ofReal_lt_top)
  have h4 : Measurable fun b : Drift => ∫⁻ x in openSquare 0 1, secondMom η b r x :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (openSquare 0 1))
      (f := fun q : Drift × Plane => secondMom η q.1 r q.2) hm
  have h5 : ∫⁻ b : Drift, (∫⁻ x in openSquare 0 1, secondMom η b r x) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hA'.ne ((lintegral_mono h2).trans ?_)
    rw [lintegral_const, measure_univ, mul_one]
  simp only [h3]
  refine ⟨integrable_toReal_of_lintegral_ne_top h4.aemeasurable h5, ?_⟩
  rw [integral_toReal h4.aemeasurable (.of_forall fun b => (h2 b).trans_lt hA'),
    lintegral_secondMom_openSquare hA hM hμ hr, runningDiffusivity, inv_mul_eq_div]
  rfl

end PlanarDrift.FlowUnits
