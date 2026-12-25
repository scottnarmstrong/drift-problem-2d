module

public import PlanarDrift.Proofs.Flow.Comparison.Strength
public import PlanarDrift.Proofs.Flow.Space.Basic

/-! Tools for the probability part of `Flow.Close.Stmt`, §7.7: the second moment on the bad
event, the mean square of an error in the cell `□_0`, the displacements, and the cells which cover a
ball. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.FlowCloseProb

open FlowComparison Norms

theorem add_pow_le (x y : ℝ≥0∞) (n : ℕ) : (x + y) ^ n ≤ 2 ^ n * (x ^ n + y ^ n) := by
  calc (x + y) ^ n ≤ (2 * max x y) ^ n := by
        gcongr
        rw [two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = 2 ^ n * (max x y) ^ n := mul_pow _ _ _
    _ ≤ _ := by
        gcongr
        rcases max_cases x y with h | h <;> rw [h.1]
        · exact le_self_add
        · exact le_add_self

/-- A random variable which is at most `c` outside an event `B`. -/
theorem lintegral_le_of_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y Z : Ω → ℝ≥0∞} {B : Set Ω} {c : ℝ≥0∞} {t : ℝ}
    (hB : MeasurableSet B) (hZ : Measurable Z) (hYZ : ∀ b, Y b ≤ Z b)
    (hY : ∀ b ∉ B, Y b ≤ c) (ht : 0 < t) :
    ∫⁻ b, Y b ∂μ ≤ c + (ENNReal.ofReal t * ∫⁻ b, Z b ^ 2 ∂μ + ENNReal.ofReal t⁻¹ * μ B) := by
  have h : ∀ b, Y b ≤ c + (ENNReal.ofReal t * Z b ^ 2 +
      B.indicator (fun _ => ENNReal.ofReal t⁻¹) b) := fun b => by
    by_cases hb : b ∈ B
    · rw [indicator_of_mem hb]
      refine le_add_left ((hYZ b).trans ?_)
      simpa using mul_le_add_sq (Z b) 1 ht
    · exact le_add_right (hY b hb)
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_add_left measurable_const, lintegral_add_left ((hZ.pow_const 2).const_mul _),
    lintegral_const_mul _ (hZ.pow_const 2), lintegral_indicator_const hB, lintegral_const,
    measure_univ, mul_one]

/-- The mean square of an error in the cell. -/
theorem lintegral_cell_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w : LocalSpace ℓ) {U : Plane → ℝ} {H E : ℝ≥0∞}
    (hU : ∀ x ∈ openSquare 0 1, ‖U x‖ₑ ≤ H) (hw : ENNReal.ofReal (ℓ * ‖w‖) ≤ E) :
    ∫⁻ x in openSquare 0 1, ‖U x - w.fn x‖ₑ ^ 2 ≤ (2 * (H + E)) ^ 2 := by
  have := isProbability_cell 0
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h1 : ∫⁻ x in openSquare 0 1, ‖w.fn x‖ₑ ^ 2 ≤ E ^ 2 := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← Spaces.eLpNorm_two_sq (FlowSpace.memLp_fn hℓ0 w).aestronglyMeasurable]
    gcongr
    exact (FlowSpace.eLpNorm_fn_le hℓ0 w).trans hw
  calc _ ≤ ∫⁻ x in openSquare 0 1, (2 ^ 2 * H ^ 2 + 2 ^ 2 * ‖w.fn x‖ₑ ^ 2) := by
        refine setLIntegral_mono' (isOpen_openSquare 0 1).measurableSet fun x hx => ?_
        calc _ ≤ (‖U x‖ₑ + ‖w.fn x‖ₑ) ^ 2 := by gcongr; exact enorm_sub_le
          _ ≤ (H + ‖w.fn x‖ₑ) ^ 2 := by gcongr; exact hU x hx
          _ ≤ _ := (add_pow_le _ _ 2).trans_eq (mul_add _ _ _)
    _ ≤ 2 ^ 2 * H ^ 2 + 2 ^ 2 * E ^ 2 := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ (by simp)]
        gcongr
    _ ≤ _ := by
        rw [mul_pow, ← mul_add]
        gcongr
        rw [add_sq]
        gcongr
        exact le_self_add

variable {a K : ℝ}

theorem enorm_coord_mean_le (ha : 0 ≤ a) (hK : 0 < K) (b : Drift) (i : Fin 2) (x : Plane) :
    ‖resolventMean a b K (fun y => y i) x - x i‖ₑ ≤
      ∫⁻ y, ‖y - x‖ₑ ∂(resolventLaw a b K x) := by
  have := (integrable_disp Resolvent.Law.proof ha hK b x i).1
  have h1 := (continuous_coord_mean ha hK b i).1 x
  have e : resolventMean a b K (fun y => y i) x - x i =
      ∫ y, (y i - x i) ∂(resolventLaw a b K x) := by
    rw [integral_sub h1 (integrable_const _)]
    simp [resolventMean]
  rw [e]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
  have h2 := PiLp.norm_apply_le (y - x) i
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (by simpa using h2)

theorem enorm_sq_mean_le (ha : 0 ≤ a) (hK : 0 < K) (b : Drift) (x : Plane) {s : ℝ} (hs : 0 ≤ s) :
    ‖resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 - s‖ₑ ≤
      ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw a b K x) +
        2 * ‖x‖ₑ * ∫⁻ y, ‖y - x‖ₑ ∂(resolventLaw a b K x) + ENNReal.ofReal s := by
  have := (integrable_disp Resolvent.Law.proof ha hK b x 0).1
  have h1 := (continuous_mean ha hK b (f := fun y => ‖y‖ ^ 2) (by fun_prop) fun x => by
    rw [abs_of_nonneg (by positivity)]; linarith).1 x
  have e : resolventMean a b K (fun y => ‖y‖ ^ 2) x - ‖x‖ ^ 2 =
      ∫ y, (‖y‖ ^ 2 - ‖x‖ ^ 2) ∂(resolventLaw a b K x) := by
    rw [integral_sub h1 (integrable_const _)]
    simp [resolventMean]
  refine enorm_sub_le.trans (add_le_add ?_ (Real.enorm_of_nonneg hs).le)
  rw [e]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun y => ?_
  have h2 : |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ ‖y - x‖ ^ 2 + 2 * ‖x‖ * ‖y - x‖ := by
    have h3 := abs_le.1 (abs_norm_sub_norm_le y x)
    have h4 := norm_nonneg x
    have h5 := norm_nonneg y
    have h6 := norm_nonneg (y - x)
    rw [abs_le]
    constructor <;> nlinarith
  rw [Real.enorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_ofNat,
    ofReal_norm, ofReal_norm]

/-- The points of `ℤ²` with coordinates of size at most `M`. -/
@[expose] def box (M : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-M : ℤ) M

theorem mem_box {M : ℕ} {z : Fin 2 → ℤ} : z ∈ box M ↔ ∀ i, |(z i : ℝ)| ≤ M := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  refine forall_congr' fun i => and_congr ?_ ?_
  · exact_mod_cast Iff.rfl
  · exact_mod_cast Iff.rfl

theorem card_box (M : ℕ) : (box M).card = (2 * M + 1) ^ 2 := by
  have h : ((M : ℤ) + 1 - -M).toNat = 2 * M + 1 := by omega
  rw [box, Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Icc, h, sq]

theorem mem_box_of_norm_le {M : ℕ} {z : Fin 2 → ℤ} (h : ‖latticePoint z‖ ≤ M) : z ∈ box M := by
  refine mem_box.2 fun i => le_trans ?_ h
  simpa [latticePoint] using PiLp.norm_apply_le (latticePoint z) i

/-- The open unit squares with centres in `(1/2)ℤ²` cover the plane. -/
theorem exists_half_cell {M : ℕ} {x : Plane} (h : 2 * ‖x‖ + 1 ≤ M) :
    ∃ z ∈ box M, x ∈ openSquare ((1 / 2 : ℝ) • latticePoint z) 1 := by
  have h1 := fun i => abs_le.1 (abs_sub_round (2 * x i))
  refine ⟨fun i => round (2 * x i), mem_box.2 fun i => ?_, fun i => ?_⟩
  · have h2 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
    have h3 := abs_le.1 h2
    have h4 := h1 i
    rw [abs_le]
    constructor <;> linarith
  · have h4 := h1 i
    simp only [latticePoint, PiLp.smul_apply, smul_eq_mul]
    rw [abs_lt]
    constructor <;> linarith

end PlanarDrift.FlowCloseProb

end
