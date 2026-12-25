module

public import PlanarDrift.Proofs.Elliptic.NormsGrid.Averages
public import Mathlib.Analysis.Convex.Integral
public import PlanarDrift.Proofs.Bg.Spaces.Test

/-! Tools for Lemma 6.5, §6.4: the plane as a product in which the first factor is the
coordinate `i`, functions which are constant on the cells of a generation on the lines parallel to
an axis, and the convergence of the averages over cells off the lines between the cells. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.Lines

open NormsGrid

variable {z : Plane} {l : ℝ}

/-- The point with the coordinate `i` equal to `q.1` and the other one equal to `q.2`. -/
@[expose] noncomputable def slice (i : Fin 2) (q : ℝ × ℝ) : Plane :=
  WithLp.toLp 2 fun d => if d = i then q.1 else q.2

lemma slice_self (i : Fin 2) (q : ℝ × ℝ) : slice i q i = q.1 := by simp [slice]

lemma slice_ne {i d : Fin 2} (h : d ≠ i) (q : ℝ × ℝ) : slice i q d = q.2 := by simp [slice, h]

lemma other_ne (i : Fin 2) : 1 - i ≠ i := by revert i; decide

lemma eq_other {i d : Fin 2} (h : d ≠ i) : d = 1 - i := by revert i d; decide

lemma slice_coords (i : Fin 2) (x : Plane) : slice i (x i, x (1 - i)) = x := by
  ext d
  by_cases h : d = i
  · subst h; exact slice_self _ _
  · rw [slice_ne h, eq_other h]

lemma continuous_slice (i : Fin 2) : Continuous (slice i) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d => ?_)
  by_cases h : d = i
  · simpa [h] using continuous_fst
  · simpa [h] using continuous_snd

lemma measurePreserving_slice (i : Fin 2) : MeasurePreserving (slice i) volume volume := by
  have h0 : MeasurePreserving (slice 0) volume volume := by
    convert (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
      using 1
    funext q
    ext d
    fin_cases d <;> rfl
  fin_cases i
  · exact h0
  · convert h0.comp (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))) using 1
    funext q
    ext d
    fin_cases d <;> rfl

/-- Fubini's theorem for the lines on which the coordinate `i` is constant. -/
lemma lintegral_slice (i : Fin 2) {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, ∫⁻ s, F (slice i (t, s)) = ∫⁻ x, F x := by
  rw [← (measurePreserving_slice i).lintegral_comp hF, Measure.volume_eq_prod,
    lintegral_prod (fun q => F (slice i q)) (hF.comp (continuous_slice i).measurable).aemeasurable]

/-- The value of a function which is constant on a cell is bounded by its integral over the part of
a line in the cell. -/
lemma enorm_sq_le_slice {j : ℕ} (hl : 0 < l) (i : Fin 2) {H : Plane → ℝ} (hH : IsStep z l j H)
    {K : Idx j} {x : Plane} (hx : x ∈ cell z l j K) :
    ‖H x‖ₑ ^ 2 ≤ ENNReal.ofReal (3 ^ j / l) *
      ∫⁻ s, (openSquare z l).indicator (fun y => ‖H y‖ₑ ^ 2) (slice i (x i, s)) := by
  have hx' := mem_cell_iff.1 hx
  obtain ⟨c, hH'⟩ := hH K
  set a := z (1 - i) - l / 2 + l / 3 ^ j * (K (1 - i) : ℕ) with ha
  have hs : ∀ s ∈ Ioo a (a + l / 3 ^ j), slice i (x i, s) ∈ cell z l j K := fun s hs => by
    refine mem_cell_iff.2 fun d => ?_
    by_cases h : d = i
    · subst h; rw [slice_self]; exact hx' d
    · rw [slice_ne h, eq_other h]
      exact ⟨hs.1, hs.2.trans_eq (by rw [ha]; ring)⟩
  have h1 : ENNReal.ofReal (l / 3 ^ j) * ‖H x‖ₑ ^ 2 ≤
      ∫⁻ s, (openSquare z l).indicator (fun y => ‖H y‖ₑ ^ 2) (slice i (x i, s)) := by
    calc _ = ∫⁻ _ in Ioo a (a + l / 3 ^ j), ‖H x‖ₑ ^ 2 := by
          rw [setLIntegral_const, Real.volume_Ioo, mul_comm]; congr 2; ring
      _ ≤ ∫⁻ s in Ioo a (a + l / 3 ^ j),
          (openSquare z l).indicator (fun y => ‖H y‖ₑ ^ 2) (slice i (x i, s)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s h => ?_
          rw [indicator_of_mem (cell_subset hl K (hs s h)), hH' x hx, hH' _ (hs s h)]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show 3 ^ j / l * (l / 3 ^ j) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

/-- The coordinates of the lines between the cells of all generations. -/
@[expose] def gridLines (z : Plane) (l : ℝ) : Set ℝ :=
  range fun q : Fin 2 × ℕ × ℤ => z q.1 - l / 2 + l / 3 ^ q.2.1 * q.2.2

lemma countable_gridLines (z : Plane) (l : ℝ) : (gridLines z l).Countable := countable_range _

/-- A point of the square which is not on a line between cells is in a cell of each generation. -/
lemma exists_mem_cell (hl : 0 < l) {x : Plane} (hx : x ∈ openSquare z l)
    (h : ∀ d, x d ∉ gridLines z l) (n : ℕ) : ∃ K : Idx n, x ∈ cell z l n K := by
  have hh : 0 < l / 3 ^ n := by positivity
  have h1 : ∀ d, 0 < x d - z d + l / 2 ∧ x d - z d + l / 2 < l := fun d => by
    have := abs_lt.1 (hx d)
    constructor <;> linarith
  have h2 : ∀ d, ⌊(x d - z d + l / 2) / (l / 3 ^ n)⌋₊ < 3 ^ n := fun d => by
    rw [Nat.floor_lt (div_nonneg (h1 d).1.le hh.le), div_lt_iff₀ hh]
    push_cast
    exact (h1 d).2.trans_eq (by field_simp)
  refine ⟨fun d => ⟨_, h2 d⟩, mem_cell_iff.2 fun d => ?_⟩
  have h3 := Nat.floor_le (div_nonneg (h1 d).1.le hh.le)
  have h4 := Nat.lt_floor_add_one ((x d - z d + l / 2) / (l / 3 ^ n))
  rw [le_div_iff₀ hh] at h3
  rw [div_lt_iff₀ hh] at h4
  refine ⟨lt_of_le_of_ne (by linarith) fun h5 => h d ⟨(d, n, (⌊(x d - z d + l / 2) /
    (l / 3 ^ n)⌋₊ : ℤ)), ?_⟩, by linarith⟩
  simpa using h5

/-- The averages over the cells converge at the points off the lines between the cells. -/
lemma tendsto_cellMean (hl : 0 < l) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) (hc : ContinuousOn f (openSquare z l))
    {x : Plane} (hx : x ∈ openSquare z l) (h : ∀ d, x d ∉ gridLines z l) :
    Tendsto (fun n => cellMean z l n f x) atTop (𝓝 (f x)) := by
  have hO := Spaces.isOpen_openSquare z l
  have hfin := Spaces.isFiniteMeasure_openSquare z l
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (hO.mem_nhds hx)) (ε / 2)
    (by positivity)
  have h0 : Tendsto (fun n : ℕ => 2 * (l / 3 ^ n)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 * l)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [div_pow, one_pow]; ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨K, hK⟩ := exists_mem_cell hl hx h n
  rw [cellMean_of_mem hl f hK]
  have h3 : ⨍ y in cell z l n K, f y ∈ Metric.closedBall (f x) (ε / 2) := by
    refine Convex.set_average_mem (convex_closedBall _ _) Metric.isClosed_closedBall
      (Spaces.volume_openSquare_ne_zero _ (side_pos hl n)) (Spaces.volume_openSquare_ne_top _ _)
      ((ae_restrict_mem (measurableSet_cell K)).mono fun y hy => ?_)
      ((hf.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono (cell_subset hl K) le_rfl))
    refine (hd ?_).le
    rw [dist_eq_norm]
    exact (norm_sub_le_of_mem_openSquare hy hK).trans_lt (hN n hn)
  exact (Metric.mem_closedBall.1 h3).trans_lt (by linarith)

end PlanarDrift.Lines
