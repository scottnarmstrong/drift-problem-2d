module

public import PlanarDrift.Proofs.Model.SetupIndep
public import PlanarDrift.Proofs.Model.Covariance.Decay
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! Proof of `Covariance.Pointwise.Stmt`, `u.model.cov.decay` for the fields `𝐞_r` and `P_r b`
(§5.2), from the marginals (5.6), `Gauge.Residual`, `Gauge.Local` and
`Drift.CovDecay`; the invariance is (P1) with the covariance of the fields under shifts. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace CovFields

variable {η r : ℝ}

section marginals

variable (hM : Covariance.Marginals.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
include hM hη hr

theorem measurable_mean : Measurable fun q : Drift × Plane => resolventMean η q.1 r q.1 q.2 := by
  obtain ⟨hm, C, hC⟩ := hM η r hη hr
  have h1 : Measurable fun p : (Drift × Plane) × Plane => (p.1.1, p.1.2, p.2) := by fun_prop
  have h2 := (hm.comp h1).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure Plane))
  simp only [Function.comp_def, ((hC _).1 _).2] at h2
  exact h2.measurable

theorem measurable_residual : Measurable fun q : Drift × Plane => residual η q.1 r q.2 := by
  obtain ⟨hm, C, hC⟩ := hM η r hη hr
  have h1 : Measurable fun p : (Drift × Plane) × Plane => (p.1.1, p.2, p.1.2) := by fun_prop
  have h2 := (hm.comp h1).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure Plane)) |>.const_smul η
  simp only [Function.comp_def] at h2
  have e : ∀ q : Drift × Plane, η • ∫ x, metDrift η q.1 r x q.2 = residual η q.1 r q.2 :=
    fun q => ((hC q.1).2.1 q.2).2
  have h3 := h2.measurable
  simp only [Pi.smul_def, e] at h3
  exact h3

theorem mean_shift (z : Plane) (b : Drift) (x : Plane) :
    resolventMean η (Drift.shift z b) r (Drift.shift z b) x = resolventMean η b r b (x + z) := by
  obtain ⟨hm, C, hC⟩ := hM η r hη hr
  rw [← ((hC _).1 _).2, ← ((hC _).1 _).2]
  simp only [(hC b).2.2]
  exact integral_add_right_eq_self (fun y => metDrift η b r (x + z) y) z

theorem residual_shift (z : Plane) (b : Drift) (y : Plane) :
    residual η (Drift.shift z b) r y = residual η b r (y + z) := by
  obtain ⟨hm, C, hC⟩ := hM η r hη hr
  rw [← ((hC _).2.1 _).2, ← ((hC _).2.1 _).2]
  simp only [(hC b).2.2]
  rw [integral_add_right_eq_self (fun x => metDrift η b r x (y + z)) z]

theorem norm_mean_le (b : Drift) (x : Plane) : ‖resolventMean η b r b x‖ ≤ 1 := by
  obtain ⟨hm, C, hC⟩ := hM η r hη hr
  obtain ⟨h1, h2⟩ := (hC b).1 x
  rw [← h2]
  have h3 := (enorm_integral_le_lintegral_enorm fun y => metDrift η b r x y).trans h1
  rwa [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h3

end marginals

/-- (P1) for the covariances of a field which commutes with shifts. -/
theorem cov_add_latticePoint {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q)
    {F : Drift → Plane → Plane} (hF : Measurable fun q : Drift × Plane => F q.1 q.2)
    (hs : ∀ z b x, F (Drift.shift z b) x = F b (x + z)) (i j : Fin 2) (k : Fin 2 → ℤ)
    (x x' : Plane) :
    cov[fun b => F b (x + latticePoint k) i, fun b => F b (x' + latticePoint k) j; μ] =
      cov[fun b => F b x i, fun b => F b x' j; μ] := by
  have hi (i : Fin 2) (x : Plane) : Measurable fun b : Drift => F b x i := by
    have h1 : Measurable fun b : Drift => (b, x) := by fun_prop
    have h2 := hF.comp h1
    simp only [Function.comp_def] at h2
    exact (Basic.measurable_coord i).comp h2
  have h := covariance_map_fun (μ := μ) (hi i x).aestronglyMeasurable
    (hi j x').aestronglyMeasurable
    (Drift.continuous_shift (latticePoint k)).measurable.aemeasurable
  rw [hμ.stationary k] at h
  simp only [hs] at h
  exact h.symm

/-- `Drift.CovDecay` for a field with the bounds `B`, in units of `r`. -/
theorem cov_decay {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q)
    {F : Drift → Plane → Plane} (hF : Measurable fun q : Drift × Plane => F q.1 q.2) {B c : ℝ}
    (hc : 0 ≤ c) (hr : 0 < r) (hB : ∀ b x, ‖F b x‖ ≤ B)
    (hl : ∀ b x (m : ℝ), 0 ≤ m → ‖F b x - F (Drift.cut (Metric.ball x m) b) x‖ ≤
      B * Real.exp (-(c * m / r))) (i j : Fin 2) (x x' : Plane) :
    |cov[fun b => F b x i, fun b => F b x' j; μ]| ≤
      8 * B ^ 2 * Real.exp (-(c / 2 * (dist x x' - 1) / r)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have hi (i : Fin 2) (x : Plane) : Measurable fun b : Drift => F b x i := by
    have h1 : Measurable fun b : Drift => (b, x) := by fun_prop
    have h2 := hF.comp h1
    simp only [Function.comp_def] at h2
    exact (Basic.measurable_coord i).comp h2
  have hd (i : Fin 2) (x : Plane) (m : ℝ) (hm : 0 ≤ m) (b : Drift) :
      |F b x i - F (Drift.cut (Metric.ball x m) b) x i| ≤ B * Real.exp (-(c / r * m)) := by
    rw [← PiLp.sub_apply, show c / r * m = c * m / r by ring]
    exact (PiLp.norm_apply_le _ i).trans (hl b x m hm)
  have h := Drift.CovDecay.proof μ Q hμ (fun b => F b x i) (fun b => F b x' j) x x' B B (c / r) hB0
    (by positivity) (hi i x) (hi j x')
    (fun b => ⟨(PiLp.norm_apply_le _ i).trans (hB b x), (PiLp.norm_apply_le _ j).trans (hB b x')⟩)
    fun m hm b => ⟨hd i x m hm b, hd j x' m hm b⟩
  refine h.trans (le_of_eq ?_)
  rw [show c / r * (dist x x' - 1) / 2 = c / 2 * (dist x x' - 1) / r by ring]
  ring

end CovFields

open CovFields in
/-- `u.model.cov.decay` for the fields, §5.2. -/
theorem Covariance.Pointwise.proof_of (hM : Covariance.Marginals.Stmt)
    (hR : Gauge.Residual.Stmt) (hG : Gauge.Local.Stmt) : Covariance.Pointwise.Stmt := by
  intro A
  obtain ⟨C₁, h₁⟩ := hR A
  obtain ⟨C₂, c, hc, h₂⟩ := hG A
  set K := max 1 (max C₁ C₂) with hK
  have k0 : 1 ≤ K := le_max_left _ _
  have k1 : C₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have k2 : C₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨8 * K ^ 2, c / 2, by positivity, fun μ _ Q η r hμ hη hr hA i j x x' => ?_⟩
  have hloc (b : Drift) (x : Plane) (m : ℝ) (hm : 0 ≤ m) :=
    (h₂ η r b (Drift.cut (Metric.ball x m) b) hη hr hA b.measurable_coe b.norm_value_le
      (Drift.measurable_coe _) (Drift.norm_value_le _) x m hm (by
        rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
        filter_upwards [Drift.cut_ae_eq b
          (Metric.isOpen_ball (x := x) (ε := m)).measurableSet] with y hy hyU
        rw [hy, indicator_of_mem hyU])).2
  have mP := measurable_mean hM hη hr
  have mE := measurable_residual hM hη hr
  refine ⟨?_, ?_, fun k => ⟨?_, ?_⟩⟩
  · refine (cov_decay (F := fun b => residual η b r) hμ mE (B := K * η) hc.le hr (fun b x => ?_)
      (fun b x m hm => ?_) i j x x').trans (le_of_eq (by ring))
    · refine ((h₁ η r b hη hr hA b.measurable_coe b.norm_value_le).2.1 x).1.trans ?_
      gcongr
    · refine (hloc b x m hm).2.2.1.trans ?_
      gcongr
  · refine cov_decay (F := fun b => resolventMean η b r b) hμ mP (B := K) hc.le hr (fun b x => ?_)
      (fun b x m hm => ?_) i j x x'
    · exact (norm_mean_le hM hη hr b x).trans k0
    · refine (hloc b x m hm).1.trans ?_
      gcongr
  · exact cov_add_latticePoint (F := fun b => residual η b r) hμ mE
      (fun z b x => residual_shift hM hη hr z b x) i j k x x'
  · exact cov_add_latticePoint (F := fun b => resolventMean η b r b) hμ mP
      (fun z b x => mean_shift hM hη hr z b x) i j k x x'

end PlanarDrift
