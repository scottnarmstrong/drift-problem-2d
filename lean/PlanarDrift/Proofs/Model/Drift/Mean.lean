module

public import PlanarDrift.Proofs.Model.Drift.Local
public import PlanarDrift.Statements.Model.Drift
import PlanarDrift.Proofs.Bg.Mean.Cells
import Mathlib.Probability.Moments.Variance

/-! Proof of `Drift.Mean.Stmt` (`u.model.mean`, §1.1, §5.1, §7.8). The value `b y` is a limit of
averages over small disks, so it is determined by the drift in any disk around `y`; hence the
covariances vanish at distances greater than one by (P2) directly. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace PlanarDrift

namespace Drift

variable {μ : Measure Drift} [IsProbabilityMeasure μ]

private theorem ae_ae {T : Drift → Drift} {F : Drift → Plane → Plane} (hT : Measurable T)
    (hF : Measurable (Function.uncurry F)) (h : ∀ b, (T b : Plane → Plane) =ᵐ[volume] F b)
    (hμ : μ.map T = μ) : ∀ᵐ x, ∫ b : Drift, b x ∂μ = ∫ b, F b x ∂μ := by
  have h1 : ∀ᵐ x : Plane, ∀ᵐ b ∂μ, T b x = F b x := by
    refine Measure.ae_ae_comm (p := fun (b : Drift) (x : Plane) => T b x = F b x) ?_ |>.1
      (.of_forall h)
    have h2 : Measurable fun q : Drift × Plane => T q.1 q.2 :=
      measurable_value_comp (hT.comp measurable_fst) measurable_snd
    exact measurableSet_eq_fun h2 hF
  filter_upwards [h1] with x hx
  rw [← integral_congr_ae hx]
  conv_lhs => rw [← hμ]
  exact integral_map hT.aemeasurable (measurable_eval x).aestronglyMeasurable

private theorem mean_periodic {Q : ℝ} (hμ : IsDriftLaw μ Q) (z : Fin 2 → ℤ) :
    ∀ᵐ x, ∫ b : Drift, b (x + latticePoint z) ∂μ = ∫ b : Drift, b x ∂μ := by
  have h := ae_ae (μ := μ) (F := fun b x => b (x + latticePoint z))
    (continuous_shift (latticePoint z)).measurable
    (measurable_value_comp measurable_fst (measurable_snd.add_const _))
    (fun b => shift_ae_eq b _) (hμ.stationary z)
  exact h.mono fun x hx => hx.symm

private theorem mean_odd {Q : ℝ} (hμ : IsDriftLaw μ Q) :
    ∀ᵐ x, ∫ b : Drift, b x ∂μ = -∫ b : Drift, b (-x) ∂μ := by
  have hO : (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane) '' openSquare 0 2 =
      openSquare 0 2 := by
    have h (x : Plane) (hx : x ∈ openSquare 0 2) : -x ∈ openSquare 0 2 := fun i => by
      simpa [openSquare] using hx i
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ h y hy, fun hx => ⟨-x, h x hx, neg_neg x⟩⟩
  have h := ae_ae (μ := μ) (F := fun b x => -b (-x))
    (continuous_conj (LinearIsometryEquiv.neg ℝ)).measurable
    (measurable_value_comp measurable_fst measurable_snd.neg).neg
    (fun b => conj_ae_eq b _) (hμ.isotropic _ hO)
  exact h.mono fun x hx => hx.trans (integral_neg _)

private def closedCell : Set Plane := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

private theorem unitCell_ae_eq : unitCell =ᵐ[volume] closedCell := by
  have h1 : (univ.pi fun _ : Fin 2 => Ico (0 : ℝ) 1) =ᵐ[volume] Icc (fun _ => 0) fun _ => 1 :=
    Measure.univ_pi_Ico_ae_eq_Icc
  have h2 := (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving.preimage_ae_eq h1
  have h3 : unitCell = WithLp.ofLp ⁻¹' univ.pi fun _ : Fin 2 => Ico (0 : ℝ) 1 := by
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
  have h4 : closedCell = WithLp.ofLp ⁻¹' Icc (fun _ : Fin 2 => (0 : ℝ)) fun _ => 1 := by
    ext x
    exact ⟨fun hx => ⟨fun i => (hx i).1, fun i => (hx i).2⟩, fun hx i => ⟨hx.1 i, hx.2 i⟩⟩
  rw [h3, h4]
  exact h2

private theorem mean_cell {Q : ℝ} (hμ : IsDriftLaw μ Q) :
    ∫ x in unitCell, ∫ b : Drift, b x ∂μ = 0 := by
  set m : Plane → Plane := fun x => ∫ b : Drift, b x ∂μ with hm
  set e : Plane := latticePoint fun _ => 1 with he
  have hmp : MeasurePreserving (fun x : Plane => e - x) volume volume :=
    Measure.measurePreserving_sub_left volume e
  have h1 : ∀ᵐ x, m x = -m (e - x) := by
    have h2 := (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving.ae
      (mean_periodic hμ fun _ => 1)
    filter_upwards [mean_odd hμ, h2] with x h3 h4
    rw [neg_add_eq_sub] at h4
    exact h3.trans (congrArg _ h4.symm)
  have h2 : (fun x : Plane => e - x) ⁻¹' closedCell = closedCell := by
    have he1 (i : Fin 2) : e i = 1 := by simp [he, latticePoint]
    ext x
    simp only [mem_preimage, closedCell, mem_ofPred_eq, PiLp.sub_apply, he1, mem_Icc]
    exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have h3 : ∫ x in closedCell, m (e - x) = ∫ x in closedCell, m x := by
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.subLeft e).measurableEmbedding m
      closedCell
    rwa [h2] at h
  rw [setIntegral_congr_set unitCell_ae_eq]
  have h4 : ∫ x in closedCell, m x = -∫ x in closedCell, m x := by
    conv_lhs => rw [integral_congr_ae (ae_restrict_of_ae h1), integral_neg, h3]
  have h5 := eq_neg_iff_add_eq_zero.1 h4
  rw [← two_smul ℝ] at h5
  exact (smul_eq_zero.1 h5).resolve_left two_ne_zero

/-- The coordinates of a drift are at most one. -/
theorem abs_coord_le (b : Drift) (x : Plane) (i : Fin 2) : |b x i| ≤ 1 :=
  (PiLp.norm_apply_le (b x) i).trans (b.norm_value_le x)

private theorem measurable_coord (x : Plane) (i : Fin 2) : Measurable fun b : Drift => b x i :=
  (by fun_prop : Measurable fun v : Plane => v i).comp (measurable_eval x)

private theorem memLp_coord (x : Plane) (i : Fin 2) : MemLp (fun b : Drift => b x i) 2 μ :=
  MemLp.of_bound (measurable_coord x i).aestronglyMeasurable 1
    (.of_forall fun b => abs_coord_le b x i)

private theorem cov_far {Q : ℝ} (hμ : IsDriftLaw μ Q) (i j : Fin 2) {y y' : Plane}
    (h : 1 < dist y y') : cov[fun b : Drift => b y i, fun b : Drift => b y' j; μ] = 0 := by
  set δ := (dist y y' - 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hm (z : Plane) (k : Fin 2) :
      Measurable[sigma (Metric.ball z δ)] fun b : Drift => b z k :=
    (by fun_prop : Measurable fun v : Plane => v k).comp
      (measurable_sigma_eval Metric.isOpen_ball (Metric.mem_ball_self hδ0))
  have hind : IndepFun (fun b : Drift => b y i) (fun b : Drift => b y' j) μ := by
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (hμ.independent _ _ Metric.isOpen_ball Metric.isOpen_ball fun p hp q hq => ?_)
      (hm y' j).comap_le) (hm y i).comap_le
    have h1 := Metric.mem_ball.1 hp
    have h2 := Metric.mem_ball.1 hq
    have h3 := dist_triangle4 y p q y'
    rw [dist_comm y p] at h3
    linarith
  exact hind.covariance_eq_zero (memLp_coord y i) (memLp_coord y' j)

/-- The covariance of two coordinates of the drift is at most one. -/
private theorem abs_cov_le_one (i j : Fin 2) (y y' : Plane) :
    |cov[fun b : Drift => b y i, fun b : Drift => b y' j; μ]| ≤ 1 := by
  have hv (z : Plane) (k : Fin 2) : Var[fun b : Drift => b z k; μ] ≤ 1 := by
    refine (variance_le_expectation_sq (measurable_coord z k).aestronglyMeasurable).trans ?_
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
      (f := (fun b : Drift => b z k) ^ 2) (.of_forall fun b => by
        simpa using abs_coord_le b z k)
    have h2 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h)
    simpa using h2
  set X := fun b : Drift => b y i
  set Y := fun b : Drift => b y' j
  have mX : MemLp X 2 μ := memLp_coord y i
  have mY : MemLp Y 2 μ := memLp_coord y' j
  have h1 := variance_nonneg (X + Y) μ
  have h2 := variance_nonneg (X - Y) μ
  rw [variance_add mX mY] at h1
  rw [variance_sub mX mY] at h2
  have h3 := hv y i
  have h4 := hv y' j
  rw [abs_le]
  constructor <;> linarith

private theorem cov_measurable (i j : Fin 2) : StronglyMeasurable fun q : Plane × Plane =>
    cov[fun b : Drift => b q.2 i, fun b : Drift => b (q.2 + q.1) j; μ] := by
  have h0 (q : Plane × Plane) := covariance_eq_sub (memLp_coord (μ := μ) q.2 i)
    (memLp_coord (μ := μ) (q.2 + q.1) j)
  simp only [h0]
  have m1 : Measurable fun p : (Plane × Plane) × Drift => p.2 p.1.2 i :=
    (by fun_prop : Measurable fun v : Plane => v i).comp
      (measurable_value_comp measurable_snd measurable_fst.snd)
  have m2 : Measurable fun p : (Plane × Plane) × Drift => p.2 (p.1.2 + p.1.1) j :=
    (by fun_prop : Measurable fun v : Plane => v j).comp
      (measurable_value_comp measurable_snd (measurable_fst.snd.add measurable_fst.fst))
  exact (m1.mul m2).stronglyMeasurable.integral_prod_right'.sub
    (m1.stronglyMeasurable.integral_prod_right'.mul m2.stronglyMeasurable.integral_prod_right')

private theorem cov_support {Q : ℝ} (hμ : IsDriftLaw μ Q) (i j : Fin 2) (q : Plane × Plane) :
    ‖cov[fun b : Drift => b q.2 i, fun b : Drift => b (q.2 + q.1) j; μ]‖ ≤
      (Metric.closedBall (0 : Plane) 1).indicator (fun _ => (1 : ℝ)) q.1 := by
  by_cases h : q.1 ∈ Metric.closedBall (0 : Plane) 1
  · rw [indicator_of_mem h]
    exact abs_cov_le_one i j _ _
  · rw [indicator_of_notMem h, cov_far hμ, norm_zero]
    rw [dist_self_add_right]
    simpa using h

private theorem integrable_indicator_disk :
    Integrable ((Metric.closedBall (0 : Plane) 1).indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
    (integrableOn_const measure_closedBall_lt_top.ne)

end Drift

open Drift in
theorem Drift.Mean.proof : Drift.Mean.Stmt := by
  intro μ _ Q hμ
  have hint : CovIntegrable μ fun b : Drift => b := fun i j =>
    (integrable_indicator_disk.comp_fst (volume.restrict unitCell)).mono'
      (cov_measurable i j).aestronglyMeasurable (.of_forall fun q => cov_support hμ i j q)
  refine ⟨mean_periodic hμ, mean_cell hμ, fun i j y y' h => cov_far hμ i j h, hint, ?_⟩
  have h1 := hμ.covariance 0 0
  rw [ite_eq_left rfl] at h1
  rw [← h1, covIntegral]
  refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le integrable_indicator_disk
    (.of_forall fun z => ?_)).trans ?_)
  · have h2 := norm_integral_le_of_norm_le_const (μ := volume.restrict unitCell)
      (f := fun y => cov[fun b : Drift => b y 0, fun b : Drift => b (y + z) 0; μ])
      (C := (Metric.closedBall (0 : Plane) 1).indicator (fun _ => (1 : ℝ)) z)
      (.of_forall fun y => cov_support hμ 0 0 (z, y))
    simpa using h2
  · rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
      measureReal_def, EuclideanSpace.volume_closedBall_fin_two]
    simp [Real.pi_pos.le]

end PlanarDrift
