module

public import PlanarDrift.Proofs.Bg.Triadic.Cells
public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Proofs.Bg.Basic.Disk
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Preparations for the lemma Lemma 9.4 (§9.2): averages of a bounded measurable function
over squares, the division of a square into four, the logarithm of a positive solution in a compact
set as a bounded measurable function, and `M̄_s(y; w)` as an integral over the unit scale. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.NeighborChain

open Triadic

/-! ### Averages over squares -/

lemma measurable_average {f : Plane → ℝ} (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    Measurable fun x => ⨍ z in openSquare x r, f z := by
  have hE : MeasurableSet {q : Plane × Plane | ∀ i, |q.2 i - q.1 i| < r / 2} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const
  have h1 : Measurable fun x => ∫ z, {q : Plane × Plane | ∀ i, |q.2 i - q.1 i| < r / 2}.indicator
      (fun q => f q.2) (x, z) := by
    have h0 : StronglyMeasurable ({q : Plane × Plane | ∀ i, |q.2 i - q.1 i| < r / 2}.indicator
        fun q => f q.2) := ((hf.comp measurable_snd).indicator hE).stronglyMeasurable
    exact h0.integral_prod_right'.measurable
  have e : (fun x => ⨍ z in openSquare x r, f z) = fun x => (r ^ 2)⁻¹ *
      ∫ z, {q : Plane × Plane | ∀ i, |q.2 i - q.1 i| < r / 2}.indicator
        (fun q => f q.2) (x, z) := by
    ext x
    rw [setAverage_eq, Hoelder.volume_real_openSquare x hr.le, smul_eq_mul,
      ← integral_indicator (Norms.isOpen_openSquare x r).measurableSet]
    rfl
  rw [e]
  exact h1.const_mul _

lemma abs_average_le {f : Plane → ℝ} {B : ℝ} (hB : ∀ z, |f z| ≤ B) (x : Plane) {r : ℝ}
    (hr : 0 < r) : |⨍ z in openSquare x r, f z| ≤ B := by
  have hv : volume (openSquare x r) < ∞ := by
    rw [volume_openSquare]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h := norm_setIntegral_le_of_norm_le_const (f := f) hv fun z _ => hB z
  rw [Hoelder.volume_real_openSquare x hr.le, Real.norm_eq_abs] at h
  rw [setAverage_eq, Hoelder.volume_real_openSquare x hr.le, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos (pow_pos hr 2), inv_mul_le_iff₀ (pow_pos hr 2)]
  linarith

/-- The four directions from the centre of a square to the centres of its quarters, for squares of
side two. -/
noncomputable def quarter (k : Fin 2 → Fin 2) : Plane := WithLp.toLp 2 fun i => (k i : ℝ) - 1 / 2

lemma abs_quarter_le (k : Fin 2 → Fin 2) (i : Fin 2) : |quarter k i| ≤ 1 / 2 := by
  have h : ((k i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (k i).2
  have h0 : (0 : ℝ) ≤ (k i : ℕ) := Nat.cast_nonneg _
  simp only [quarter]
  rw [abs_le]; constructor <;> linarith

/-- The square with side `2r` consists of four squares of side `r`, §9.2. -/
lemma average_two {f : Plane → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) (x : Plane)
    {r : ℝ} (hr : 0 < r) : ⨍ z in openSquare x (2 * r), f z =
      1 / 4 * ∑ k : Fin 2 → Fin 2, ⨍ z in openSquare (x + r • quarter k) r, f z := by
  have e : ∀ k, subCentre x (2 * r) 2 k = x + r • quarter k := fun k => by
    ext i
    simp only [subCentre, quarter, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : 2 * r / ((2 : ℕ) : ℝ) = r := by push_cast; ring
  obtain ⟨h1, h2, h3⟩ := (Bg.Cells.proof x (2 * r) (by linarith)).1 2 two_pos
  simp only [e, e2] at h1 h2 h3
  have hv : ∀ (y : Plane) (l : ℝ), IntegrableOn f (openSquare y l) := fun y l => by
    refine Measure.integrableOn_of_bounded (M := B) ?_ hf.aestronglyMeasurable
      (.of_forall fun z => hB z)
    rw [volume_openSquare]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have h4 : ∫ z in openSquare x (2 * r), f z =
      ∑ k : Fin 2 → Fin 2, ∫ z in openSquare (x + r • quarter k) r, f z := by
    rw [← integral_iUnion_fintype (fun k => (Norms.isOpen_openSquare _ _).measurableSet) h1
      fun k => hv _ _]
    refine setIntegral_congr_set (ae_eq_set.2 ⟨h3, ?_⟩)
    rw [sdiff_eq_empty.2 (iUnion_subset fun k => (h2 k).1), measure_empty]
  simp only [setAverage_eq, Hoelder.volume_real_openSquare _ hr.le,
    Hoelder.volume_real_openSquare x (by linarith : 0 ≤ 2 * r), h4, smul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp
  ring

/-! ### The logarithm of a positive solution -/

/-- In a compact subset of `V` the logarithm of a positive continuous function is a bounded
measurable function. -/
lemma exists_log {V K : Set Plane} {w : Plane → ℝ} (hw : ContinuousOn w V) (hpos : ∀ x ∈ V, 0 < w x)
    (hK : IsCompact K) (hKV : K ⊆ V) : ∃ (f : Plane → ℝ) (B : ℝ), Measurable f ∧ (∀ z, |f z| ≤ B) ∧
      ∀ (x : Plane) (r : ℝ), openSquare x r ⊆ K →
        logMean r x w = ⨍ z in openSquare x r, f z := by
  have hc : ContinuousOn (fun z => Real.log (w z)) K :=
    (hw.mono hKV).log fun z hz => (hpos z (hKV hz)).ne'
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨K.indicator fun z => Real.log (w z), max B 0, ?_, fun z => ?_, fun x r hx => ?_⟩
  · classical
    have := hc.measurable_piecewise (g := 0) continuousOn_const hK.measurableSet
    rwa [piecewise_eq_indicator] at this
  · by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]; exact (hB z hz).trans (le_max_left _ _)
    · rw [indicator_of_notMem hz, abs_zero]; exact le_max_right _ _
  · rw [logMean, setAverage_eq, setAverage_eq]
    congr 1
    exact setIntegral_congr_fun (Norms.isOpen_openSquare x r).measurableSet fun z hz => by
      simp only [indicator_of_mem (hx hz)]

/-! ### The measure `ψ(x) dx` -/

/-- The probability measure with the density `ψ_1`. -/
noncomputable def ringMeasure : Measure Plane :=
  volume.withDensity fun x => ENNReal.ofReal (ringDensity 1 x)

lemma isProbabilityMeasure_ring (hG : Density.Ring.Stmt) : IsProbabilityMeasure ringMeasure := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hG.1 1 one_pos
  refine ⟨?_⟩
  have hi : Integrable (ringDensity 1) := by
    by_contra h
    rw [integral_undef h] at h4
    exact zero_ne_one h4
  rw [ringMeasure, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h2), h4, ENNReal.ofReal_one]

lemma integral_ringMeasure (hG : Density.Ring.Stmt) (g : Plane → ℝ) :
    ∫ x, g x ∂ringMeasure = ∫ x, ringDensity 1 x * g x := by
  obtain ⟨h1, h2, -⟩ := hG.1 1 one_pos
  rw [ringMeasure, integral_withDensity_eq_integral_toReal_smul
    (h1.continuous.measurable.ennreal_ofReal) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h2 _), smul_eq_mul]

lemma ae_ringMeasure (hG : Density.Ring.Stmt) : ∀ᵐ x ∂ringMeasure, 1 / 2 < ‖x‖ ∧ ‖x‖ < 1 := by
  obtain ⟨h1, h2, h3, -⟩ := hG.1 1 one_pos
  rw [ringMeasure, ae_withDensity_iff h1.continuous.measurable.ennreal_ofReal]
  refine .of_forall fun x hx => h3 x fun h => hx ?_
  rw [h, ENNReal.ofReal_zero]

/-- The squares which occur in `M̄_s(y; w)`. -/
lemma dist_mem_of_square {s : ℝ} (hs : 0 < s) {y x z : Plane} (hx : 1 / 2 < ‖x‖ ∧ ‖x‖ < 1)
    (hz : z ∈ openSquare (y + s • x) (s / 16)) :
    7 / 16 * s ≤ dist z y ∧ dist z y ≤ 17 / 16 * s := by
  have hz' := square_subset_ball _ (by linarith : 0 < s / 16) hz
  have h0 : dist (y + s • x) y = s * ‖x‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  rw [mem_ball] at hz'
  have t1 := dist_triangle z (y + s • x) y
  have t2 := dist_triangle (y + s • x) z y
  rw [dist_comm (y + s • x) z] at t2
  constructor <;> nlinarith

/-- `M̄_s(y; w)` in units of `s`, if `f` is the logarithm of `w` near the annulus. -/
lemma ringLogMean_eq (hG : Density.Ring.Stmt) {s : ℝ} (hs : 0 < s) (y : Plane) {w f : Plane → ℝ}
    {K : Set Plane} (hf : ∀ (x : Plane) (r : ℝ), openSquare x r ⊆ K →
      logMean r x w = ⨍ z in openSquare x r, f z)
    (hK : ∀ z, 7 / 16 * s ≤ dist z y → dist z y ≤ 17 / 16 * s → z ∈ K) :
    ringLogMean s y w = ∫ x, (⨍ z in openSquare (y + s • x) (s / 16), f z) ∂ringMeasure := by
  obtain ⟨-, -, h3, -, -, h6, -⟩ := hG.1 s hs
  rw [integral_ringMeasure hG fun x => ⨍ z in openSquare (y + s • x) (s / 16), f z]
  have e : ∀ x, ringDensity s (x - y) * logMean (s / 16) x w =
      ringDensity s (x - y) * ⨍ z in openSquare x (s / 16), f z := fun x => by
    by_cases h : ringDensity s (x - y) = 0
    · rw [h, zero_mul, zero_mul]
    · obtain ⟨a, b⟩ := h3 _ h
      rw [← dist_eq_norm] at a b
      rw [hf x _ fun z hz => ?_]
      have hz' := square_subset_ball x (by linarith : 0 < s / 16) hz
      rw [mem_ball] at hz'
      have t1 := dist_triangle z x y
      have t2 := dist_triangle x z y
      rw [dist_comm x z] at t2
      exact hK z (by linarith) (by linarith)
  have e2 : ringLogMean s y w = ∫ x, (s ^ 2)⁻¹ * (ringDensity 1 (s⁻¹ • x) *
      ⨍ z in openSquare (y + s • (s⁻¹ • x)) (s / 16), f z) := by
    simp only [ringLogMean, e]
    rw [← integral_add_right_eq_self _ y]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [add_sub_cancel_right]
    rw [h6, smul_inv_smul₀ hs.ne', add_comm x y, mul_assoc]
  rw [e2, integral_const_mul, Measure.integral_comp_inv_smul volume (fun x => ringDensity 1 x *
      ⨍ z in openSquare (y + s • x) (s / 16), f z) s, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos hs 2), smul_eq_mul, inv_mul_cancel_left₀ (pow_pos hs 2).ne']

/-- The averages of a bounded function are integrable for a probability measure. -/
lemma integrable_average {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : Plane → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) {r : ℝ} (hr : 0 < r)
    {P : Y → Plane} (hP : Measurable P) :
    Integrable (fun q => ⨍ z in openSquare (P q) r, f z) ν :=
  Integrable.of_bound ((measurable_average hf hr).comp hP).aestronglyMeasurable B
    (.of_forall fun _ => abs_average_le hB _ hr)

end PlanarDrift.NeighborChain
