module

public import PlanarDrift.Proofs.Bg.Triadic.Cells
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Density.Suprema
public import Mathlib.Analysis.Normed.Module.Connected
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The reduction of (9.22) to the centre zero by (P1), §9.3, and two facts about annuli and
averages which are used in the proof of `Density.Center.Stmt`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.DensShellB

lemma logMean_shift {h : ℝ} (hh : 0 ≤ h) (x z : Plane) (w : Plane → ℝ) :
    logMean h x (fun y => w (y + z)) = logMean h (x + z) w := by
  unfold logMean
  rw [setAverage_eq, setAverage_eq, Hoelder.volume_real_openSquare _ hh,
    Hoelder.volume_real_openSquare _ hh]
  congr 1
  rw [← integral_indicator (Spaces.isOpen_openSquare _ _).measurableSet,
    ← integral_indicator (Spaces.isOpen_openSquare _ _).measurableSet,
    ← integral_add_right_eq_self ((openSquare (x + z) h).indicator fun y => Real.log (w y)) z]
  congr 1; funext y
  have e : y ∈ openSquare x h ↔ y + z ∈ openSquare (x + z) h := by simp [openSquare]
  by_cases hy : y ∈ openSquare x h
  · rw [indicator_of_mem hy, indicator_of_mem (e.1 hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy (e.2 h)]

lemma ringLogMean_shift {s : ℝ} (hs : 0 ≤ s) (z : Plane) (w : Plane → ℝ) :
    ringLogMean s 0 (fun y => w (y + z)) = ringLogMean s z w := by
  unfold ringLogMean
  simp only [logMean_shift (show 0 ≤ s / 16 by positivity)]
  rw [← integral_add_right_eq_self (fun x => ringDensity s (x - z) * logMean (s / 16) x w) z]
  simp

/-- The supremum in (9.22). -/
@[expose] noncomputable def centreSup' (η r s σ : ℝ) (z : Plane) (b : Plane → Plane) : ℝ :=
  sSup ((fun w => σ * (Real.log (w z) - ringLogMean s z w)) '' posSols η b (ball z r))

/-- The supremum for the centre `z` is the one for the centre zero and the shifted drift. -/
lemma centreSup'_shift (hV : Density.SolutionRules.Stmt) {η r s σ : ℝ} (hs : 0 ≤ s) (z : Plane)
    (b : Drift) : centreSup' η r s σ 0 (Drift.shift z b) = centreSup' η r s σ z b := by
  have hmb : Measurable fun x => b (x + z) := b.measurable_coe.comp (measurable_add_const z)
  have e1 : posSols η (Drift.shift z b) (ball 0 r) = posSols η (fun x => b (x + z)) (ball 0 r) :=
    ((hV η _ hmb (fun _ => b.norm_value_le _) _ isOpen_ball).1 _ (Drift.shift_ae_eq b z)).1
  have e2 : {x : Plane | x + z ∈ ball z r} = ball 0 r := by
    ext x; simp [dist_eq_norm]
  have e3 := (hV η b b.measurable_coe b.norm_value_le (ball z r) isOpen_ball).2.2.2.1 z
  rw [e2, ← e1] at e3
  have e4 : ∀ w : Plane → ℝ, σ * (Real.log (w (0 + z)) - ringLogMean s 0 fun x => w (x + z)) =
      σ * (Real.log (w z) - ringLogMean s z w) := fun w => by
    rw [ringLogMean_shift hs, zero_add]
  unfold centreSup'
  congr 1
  ext t
  constructor
  · rintro ⟨w, hw, rfl⟩
    have e5 : (fun x => (fun y => w (y - z)) (x + z)) = w := by funext x; simp
    refine ⟨fun y => w (y - z), (e3 _).1 (by rw [e5]; exact hw), ?_⟩
    have := e4 fun y => w (y - z)
    simp only [add_sub_cancel_right] at this
    exact this.symm
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun x => w (x + z), (e3 w).2 hw, e4 w⟩

/-- An annulus is connected. -/
lemma isConnected_ring {a c : ℝ} (ha : 0 < a) (hac : a < c) : IsConnected (annulus 0 a c) := by
  have h1 : IsConnected (sphere (0 : Plane) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one
  have h2 := ((isConnected_Ioo hac).prod h1).image (fun q : ℝ × Plane => q.1 • q.2)
    (by fun_prop)
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨h3, h4⟩
    rw [dist_zero_right] at h3 h4
    have h5 : ‖x‖ ≠ 0 := (ha.trans h3).ne'
    refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨h3, h4⟩, ?_⟩, ?_⟩
    · rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h5]
    · simp only [smul_smul, mul_inv_cancel₀ h5, one_smul]
  · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
    rw [mem_sphere, dist_zero_right] at hv
    have h6 : ‖t • v‖ = t := by
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (ha.trans ht.1).le]
    constructor <;> · rw [dist_zero_right, h6]; first | exact ht.1 | exact ht.2

end PlanarDrift.DensShellB
