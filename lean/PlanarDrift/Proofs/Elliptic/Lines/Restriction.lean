module

public import PlanarDrift.Proofs.Elliptic.Lines.Slices
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Schur
public import PlanarDrift.Proofs.Elliptic.NormsApi
public import PlanarDrift.Statements.Elliptic.Lines
public import PlanarDrift.Statements.Elliptic.Norms
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! Targets `TK.Lines`, `TK.LineSquare`: Lemma 6.5, §6.4. The differences of the averages
over the cells of two generations are constant on cells, and on a line their supremum is bounded by
their norm on the line. The series converges since `s < 1/2`. No Fourier series are used. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace Lines

open NormsGrid

variable {z : Plane} {l : ℝ}

/-- The average of generation zero, and the differences of consecutive averages. -/
@[expose] noncomputable def stepDiff (z : Plane) (l : ℝ) (f : Plane → ℝ) : ℕ → Plane → ℝ
  | 0 => cellMean z l 0 f
  | j + 1 => fun x => cellMean z l (j + 1) f x - cellMean z l j f x

lemma stepDiff_isStep (hl : 0 < l) (f : Plane → ℝ) : ∀ j, IsStep z l j (stepDiff z l f j)
  | 0 => isStep_cellMean hl 0 f
  | j + 1 => (isStep_cellMean hl (j + 1) f).sub ((isStep_cellMean hl j f).mono hl j.le_succ)

lemma stepDiff_measurable (f : Plane → ℝ) : ∀ j, Measurable (stepDiff z l f j)
  | 0 => (stronglyMeasurable_cellMean z l 0 f).measurable
  | j + 1 => (stronglyMeasurable_cellMean z l (j + 1) f).measurable.sub
      (stronglyMeasurable_cellMean z l j f).measurable

lemma sum_stepDiff (f : Plane → ℝ) (x : Plane) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), stepDiff z l f j x = cellMean z l n f x := by
  induction n with
  | zero => simp [stepDiff]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [stepDiff]

lemma enorm_le_tsum_stepDiff (hl : 0 < l) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) (hc : ContinuousOn f (openSquare z l))
    {x : Plane} (hx : x ∈ openSquare z l) (h : ∀ d, x d ∉ gridLines z l) :
    ‖f x‖ₑ ≤ ∑' j, ‖stepDiff z l f j x‖ₑ := by
  refine le_of_tendsto ((continuous_enorm.tendsto _).comp (tendsto_cellMean hl hf hc hx h))
    (.of_forall fun n => ?_)
  simp only [Function.comp, ← sum_stepDiff]
  exact (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum _)

/-- The norm of `f_j - f_{j-1}` on the line where the coordinate `i` is `t`, with the weight which
bounds the supremum. -/
@[expose] noncomputable def lineSq (z : Plane) (l : ℝ) (f : Plane → ℝ) (i : Fin 2) (j : ℕ)
    (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (3 ^ j / l) * ∫⁻ s, (openSquare z l).indicator
    (fun y => ‖stepDiff z l f j y‖ₑ ^ 2) (slice i (t, s))

lemma measurable_indicator_stepDiff (f : Plane → ℝ) (j : ℕ) :
    Measurable ((openSquare z l).indicator fun y => ‖stepDiff z l f j y‖ₑ ^ 2) :=
  ((stepDiff_measurable f j).enorm.pow_const 2).indicator (measurableSet_openSquare z l)

lemma measurable_lineSq (f : Plane → ℝ) (i : Fin 2) (j : ℕ) : Measurable (lineSq z l f i j) :=
  (Measurable.lintegral_prod_right' ((measurable_indicator_stepDiff f j).comp
    (continuous_slice i).measurable)).const_mul _

lemma lintegral_lineSq (hl : 0 < l) (f : Plane → ℝ) (i : Fin 2) (j : ℕ) :
    ∫⁻ t, lineSq z l f i j t =
      ENNReal.ofReal (3 ^ j * l) * avgNorm 2 z l (stepDiff z l f j) ^ 2 := by
  have hl' : ENNReal.ofReal l ≠ 0 := by simpa using hl
  have hm : Measurable fun t => ∫⁻ s, (openSquare z l).indicator
      (fun y => ‖stepDiff z l f j y‖ₑ ^ 2) (slice i (t, s)) :=
    Measurable.lintegral_prod_right' ((measurable_indicator_stepDiff f j).comp
      (continuous_slice i).measurable)
  simp only [lineSq]
  rw [lintegral_const_mul _ hm, lintegral_slice i (measurable_indicator_stepDiff f j),
    lintegral_indicator (measurableSet_openSquare z l),
    avgNorm_sq (stepDiff_measurable f j).aestronglyMeasurable, lintegral_squareMeasure,
    ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_pow hl.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The supremum on a line, bounded by the series. -/
lemma enorm_le_tsum_lineSq (hl : 0 < l) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) (hc : ContinuousOn f (openSquare z l))
    (i : Fin 2) {x : Plane} (hx : x ∈ openSquare z l) (h : x i ∉ gridLines z l) :
    ‖f x‖ₑ ≤ ∑' j, lineSq z l f i j (x i) ^ (1 / 2 : ℝ) := by
  have hO := Spaces.isOpen_openSquare z l
  set P : ℝ → Plane := fun s => slice i (x i, s) with hP
  have hPc : Continuous P := (continuous_slice i).comp (by fun_prop)
  have hPx : P (x (1 - i)) = x := slice_coords i x
  have hca : ContinuousAt (fun s => ‖f (P s)‖ₑ) (x (1 - i)) := by
    refine continuous_enorm.continuousAt.comp (ContinuousAt.comp (g := f) ?_ hPc.continuousAt)
    rw [hPx]
    exact hc.continuousAt (hO.mem_nhds hx)
  have hfr : ∃ᶠ s in 𝓝 (x (1 - i)), s ∈ (gridLines z l)ᶜ :=
    mem_closure_iff_frequently.1 (Set.Countable.dense_compl ℝ (countable_gridLines z l) _)
  have hev : ∀ᶠ s in 𝓝 (x (1 - i)), P s ∈ openSquare z l :=
    hPc.continuousAt.eventually_mem (by rw [hPx]; exact hO.mem_nhds hx)
  have key : ∃ᶠ s in 𝓝 (x (1 - i)),
      ‖f (P s)‖ₑ ≤ ∑' j, lineSq z l f i j (x i) ^ (1 / 2 : ℝ) := by
    refine (hfr.and_eventually hev).mono fun s hs => ?_
    have hg : ∀ d, P s d ∉ gridLines z l := fun d => by
      by_cases hd : d = i
      · subst hd; rw [hP]; simp only [slice_self]; exact h
      · rw [hP]; simp only [slice_ne hd]; exact hs.1
    refine (enorm_le_tsum_stepDiff hl hf hc hs.2 hg).trans (ENNReal.tsum_le_tsum fun j => ?_)
    obtain ⟨K, hK⟩ := exists_mem_cell hl hs.2 hg j
    have h1 := enorm_sq_le_slice hl i (stepDiff_isStep hl f j) hK
    have h2 : P s i = x i := slice_self i _
    rw [h2] at h1
    refine le_of_sq_le ?_
    rw [rpow_half_sq]
    exact h1
  have := le_of_tendsto_of_frequently hca.tendsto key
  rwa [hPx] at this

/-- The size of the differences of the averages. -/
lemma avgNorm_stepDiff_le {s C : ℝ} (hs : 0 < s) (hC : 0 < C) (hl : 0 < l) {f : Plane → ℝ}
    {p : Plane → Plane} (hf : IsH1 (openSquare z l) f p)
    (h : ∀ i : ℕ, avgNorm 2 z l (fun x => f x - cellMean z l i f x) ≤
      ENNReal.ofReal (C * l * 3 ^ (-((1 - s) * i))) * negNorm s z l p) (j : ℕ) :
    avgNorm 2 z l (stepDiff z l f j) ≤
      ENNReal.ofReal ((1 + 6 * C) * 3 ^ (-((1 - s) * j))) * funNorm s z l f p := by
  have h' : ∀ i : ℕ, avgNorm 2 z l (fun x => f x - cellMean z l i f x) ≤
      ENNReal.ofReal (C * 3 ^ (-((1 - s) * i))) * funNorm s z l f p := fun i => by
    refine (h i).trans ?_
    rw [mul_right_comm, ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact mul_le_mul_right le_add_self _
  cases j with
  | zero =>
    refine (avgNorm_cellMean_le hl 0 hf.memLp).trans (le_self_add.trans
      (le_mul_of_one_le_left zero_le ?_))
    rw [ENNReal.one_le_ofReal]
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
    linarith
  | succ j =>
    refine (avgNorm_cellMean_sub_le hl j.le_succ hf.memLp).trans ((h' j).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
    have e : (3 : ℝ) ^ (-((1 - s) * j)) = 3 ^ (1 - s) * 3 ^ (-((1 - s) * ((j + 1 : ℕ) : ℝ))) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have h3 : (3 : ℝ) ^ (1 - s) ≤ 3 := by
      conv_rhs => rw [← Real.rpow_one 3]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : 0 < (3 : ℝ) ^ (-((1 - s) * ((j + 1 : ℕ) : ℝ))) := by positivity
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right h3 h4.le, mul_pos hC h4]

/-- A measurable majorant of the suprema on the lines, with the bound of its norm. -/
theorem exists_majorant (hN : TK.NormsGradient.Stmt) {s : ℝ} (hs : 0 < s) (hs2 : s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (f : Plane → ℝ) (p : Plane → Plane),
      IsH1 (openSquare z l) f p → ContinuousOn f (openSquare z l) → ∀ i : Fin 2,
      ∃ H : ℝ → ℝ≥0∞, Measurable H ∧ (∀ x ∈ openSquare z l, ‖f x‖ₑ ≤ H (x i)) ∧
        ∫⁻ t, H t ^ 2 ≤ ENNReal.ofReal (C * l) * funNorm s z l f p ^ 2 := by
  obtain ⟨C, hC, h⟩ := hN s hs hs2
  set q : ℝ := 3 ^ (-((1 - 2 * s) / 2)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeo : ∑' j : ℕ, ENNReal.ofReal (q ^ j) = ENNReal.ofReal (1 - q)⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      (summable_geometric_of_lt_one hq0.le hq1), tsum_geometric_of_lt_one hq0.le hq1]
  have hq2 : 0 < (1 - q)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨(1 - q)⁻¹ * ((1 + 6 * C) ^ 2 * (1 - q)⁻¹), by positivity,
    fun z l hl f p hf hc i => ?_⟩
  set F := funNorm s z l f p with hF
  set S : ℝ → ℝ≥0∞ := fun t => ∑' j, lineSq z l f i j t ^ (1 / 2 : ℝ) with hS
  have hSm : Measurable S := Measurable.tsum fun j => (measurable_lineSq f i j).pow_const _
  have hT : MeasurableSet (gridLines z l) := (countable_gridLines z l).measurableSet
  have hae : ∀ᵐ t : ℝ, t ∉ gridLines z l := (countable_gridLines z l).ae_notMem volume
  refine ⟨fun t => S t + (gridLines z l).indicator (fun _ => ∞) t,
    hSm.add (measurable_const.indicator hT), fun x hx => ?_, ?_⟩
  · beta_reduce
    by_cases hxi : x i ∈ gridLines z l
    · simp [indicator_of_mem hxi]
    · rw [indicator_of_notMem hxi, add_zero]
      exact enorm_le_tsum_lineSq hl hf.memLp hc i hx hxi
  -- Cauchy–Schwarz with the weights `q ^ j`
  have hCS : ∀ t, S t ^ 2 ≤ ENNReal.ofReal (1 - q)⁻¹ *
      ∑' j, ENNReal.ofReal (q ^ j)⁻¹ * lineSq z l f i j t := fun t => by
    have hw : ∀ j : ℕ, ENNReal.ofReal (q ^ j) * ENNReal.ofReal (q ^ j)⁻¹ = 1 := fun j => by
      rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
        ENNReal.ofReal_one]
    have h1 := sq_tsum_mul_le (fun j => ENNReal.ofReal (q ^ j))
      (fun j => ENNReal.ofReal (q ^ j)⁻¹ * lineSq z l f i j t ^ (1 / 2 : ℝ))
    rw [hgeo] at h1
    refine (le_of_eq ?_).trans (h1.trans_eq ?_)
    · simp only [hS, ← mul_assoc, hw, one_mul]
    · congr 2
      funext j
      rw [mul_pow, rpow_half_sq, sq, ← mul_assoc, ← mul_assoc, hw, one_mul]
  calc ∫⁻ t, (S t + (gridLines z l).indicator (fun _ => ∞) t) ^ 2 = ∫⁻ t, S t ^ 2 := by
        refine lintegral_congr_ae (hae.mono fun t ht => ?_)
        simp only [indicator_of_notMem ht, add_zero]
    _ ≤ ∫⁻ t, ENNReal.ofReal (1 - q)⁻¹ *
          ∑' j, ENNReal.ofReal (q ^ j)⁻¹ * lineSq z l f i j t := lintegral_mono hCS
    _ = ENNReal.ofReal (1 - q)⁻¹ * ∑' j, ENNReal.ofReal (q ^ j)⁻¹ *
          (ENNReal.ofReal (3 ^ j * l) * avgNorm 2 z l (stepDiff z l f j) ^ 2) := by
        rw [lintegral_const_mul _ (Measurable.tsum fun j =>
          (measurable_lineSq f i j).const_mul _), lintegral_tsum fun j =>
          ((measurable_lineSq f i j).const_mul _).aemeasurable]
        congr 2
        funext j
        rw [lintegral_const_mul _ (measurable_lineSq f i j), lintegral_lineSq hl]
    _ ≤ ENNReal.ofReal (1 - q)⁻¹ * ∑' j, ENNReal.ofReal ((1 + 6 * C) ^ 2 * l) * F ^ 2 *
          ENNReal.ofReal (q ^ j) := by
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun j => ?_) _
        have h1 := avgNorm_stepDiff_le hs hC hl hf (h z l hl f p hf).1 j
        have e : (q ^ j)⁻¹ * (3 ^ j * l * ((1 + 6 * C) * 3 ^ (-((1 - s) * j))) ^ 2) =
            (1 + 6 * C) ^ 2 * l * q ^ j := by
          have e1 : ((3 : ℝ) ^ (-((1 - s) * j))) ^ 2 * 3 ^ j = q ^ j * q ^ j := by
            rw [hq, ← Real.rpow_natCast (3 ^ (-((1 - s) * j)) : ℝ) 2, ← Real.rpow_natCast 3 j,
              ← Real.rpow_natCast (3 ^ (-((1 - 2 * s) / 2)) : ℝ) j,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; push_cast; ring
          have e2 : q ^ j ≠ 0 := by positivity
          rw [mul_pow, show 3 ^ j * l * ((1 + 6 * C) ^ 2 * ((3 : ℝ) ^ (-((1 - s) * j))) ^ 2) =
            (1 + 6 * C) ^ 2 * l * (((3 : ℝ) ^ (-((1 - s) * j))) ^ 2 * 3 ^ j) by ring, e1]
          field_simp
        calc _ ≤ ENNReal.ofReal (q ^ j)⁻¹ * (ENNReal.ofReal (3 ^ j * l) *
              (ENNReal.ofReal ((1 + 6 * C) * 3 ^ (-((1 - s) * j))) * F) ^ 2) :=
              mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' h1 2) _) _
          _ = ENNReal.ofReal ((q ^ j)⁻¹ * (3 ^ j * l *
              ((1 + 6 * C) * 3 ^ (-((1 - s) * j))) ^ 2)) * F ^ 2 := by
              rw [ENNReal.ofReal_mul (p := (q ^ j)⁻¹) (by positivity),
                ENNReal.ofReal_mul (p := 3 ^ j * l) (by positivity),
                ENNReal.ofReal_pow (by positivity)]
              ring
          _ = _ := by rw [e, ENNReal.ofReal_mul (by positivity)]; ring
    _ = _ := by
        rw [ENNReal.tsum_mul_left, hgeo, show (1 - q)⁻¹ * ((1 + 6 * C) ^ 2 * (1 - q)⁻¹) * l =
          (1 - q)⁻¹ * (((1 + 6 * C) ^ 2 * l) * (1 - q)⁻¹) by ring,
          ENNReal.ofReal_mul (p := (1 - q)⁻¹) hq2.le,
          ENNReal.ofReal_mul (p := (1 + 6 * C) ^ 2 * l) (by positivity)]
        ring

/-- The integral over the sides `m` of the concentric squares. -/
lemma lintegral_side {H : ℝ → ℝ≥0∞} (hH : Measurable H) (c a : ℝ) (ha : |a| = 1 / 2) :
    ∫⁻ m, H (c + a * m) ^ 2 = 2 * ∫⁻ t, H t ^ 2 := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have h1 : Measurable fun t => H (c + t) ^ 2 := (hH.comp (measurable_const_add c)).pow_const 2
  have h2 := lintegral_map (μ := volume) h1 (measurable_const_mul a)
  rw [Real.map_volume_mul_left ha0, lintegral_smul_measure,
    lintegral_add_left_eq_self (fun t => H t ^ 2) c, abs_inv, ha] at h2
  rw [← h2]
  norm_num

end Lines

open Lines

theorem TK.Lines.proof_of (hN : TK.NormsGradient.Stmt) : TK.Lines.Stmt := by
  intro s hs hs2
  obtain ⟨C, hC, h⟩ := exists_majorant hN hs hs2
  refine ⟨C, hC, fun z l hl f p hf hc i => ?_⟩
  obtain ⟨H, -, hH, hI⟩ := h z l hl f p hf hc i
  refine ((lintegral_mono fun t => ?_).trans (setLIntegral_le_lintegral _ fun t => H t ^ 2)).trans
    hI
  refine pow_le_pow_left' (iSup₂_le fun x hx => ?_) 2
  rw [← hx.2]
  exact hH x hx.1

theorem TK.LineSquare.proof_of (hN : TK.NormsGradient.Stmt) : TK.LineSquare.Stmt := by
  intro s κ κ' hs hs2 hκ hκκ hκ1
  obtain ⟨C, hC, h⟩ := exists_majorant hN hs hs2
  have hd : 0 < κ' - κ := by linarith
  refine ⟨√(8 * C / (κ' - κ)), by positivity, fun z l hl f p hf hc => ?_⟩
  choose H hHm hH hI using h z l hl f p hf hc
  set F := funNorm s z l f p with hF
  -- the four sides of the square of side `m`
  set T : ℝ → ℝ≥0∞ := fun m => (H 0 (z 0 + 1 / 2 * m) ^ 2 + H 0 (z 0 + -(1 / 2) * m) ^ 2) +
    (H 1 (z 1 + 1 / 2 * m) ^ 2 + H 1 (z 1 + -(1 / 2) * m) ^ 2) with hT
  have hm : ∀ i (c a : ℝ), Measurable fun m => H i (c + a * m) ^ 2 := fun i c a =>
    ((hHm i).comp (by fun_prop)).pow_const 2
  have hTm : Measurable T := ((hm _ _ _).add (hm _ _ _)).add ((hm _ _ _).add (hm _ _ _))
  have hTI : ∫⁻ m, T m ≤ ENNReal.ofReal (8 * C * l) * F ^ 2 := by
    simp only [hT]
    have h2 : Measurable fun m => H 0 (z 0 + 1 / 2 * m) ^ 2 + H 0 (z 0 + -(1 / 2) * m) ^ 2 :=
      (hm _ _ _).add (hm _ _ _)
    rw [lintegral_add_left h2, lintegral_add_left (hm _ _ _),
      lintegral_add_left (hm _ _ _), lintegral_side (hHm 0) _ _ (by norm_num [abs_of_pos]),
      lintegral_side (hHm 0) _ _ (by norm_num [abs_of_pos]),
      lintegral_side (hHm 1) _ _ (by norm_num [abs_of_pos]),
      lintegral_side (hHm 1) _ _ (by norm_num [abs_of_pos])]
    calc _ = 4 * (∫⁻ t, H 0 t ^ 2) + 4 * ∫⁻ t, H 1 t ^ 2 := by ring
      _ ≤ 4 * (ENNReal.ofReal (C * l) * F ^ 2) + 4 * (ENNReal.ofReal (C * l) * F ^ 2) :=
          add_le_add (mul_le_mul_right (hI 0) _) (mul_le_mul_right (hI 1) _)
      _ = 8 * ENNReal.ofReal (C * l) * F ^ 2 := by ring
      _ = _ := by
          rw [mul_assoc 8 C l, ENNReal.ofReal_mul (p := 8) (by norm_num)]
          norm_num
  have hvol : volume (Ioo (κ * l) (κ' * l)) = ENNReal.ofReal ((κ' - κ) * l) := by
    rw [Real.volume_Ioo]; ring_nf
  have hne : volume.restrict (Ioo (κ * l) (κ' * l)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, hvol]
    simpa using mul_pos hd hl
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (κ * l) (κ' * l))) := by
    refine ⟨?_⟩; rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.ofReal_lt_top
  obtain ⟨m, hmN, hmT⟩ := exists_notMem_null_le_laverage hne (f := T) hTm.aemeasurable
    (N := (Ioo (κ * l) (κ' * l))ᶜ) (by
      rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty])
  rw [notMem_compl_iff] at hmN
  refine ⟨m, hmN.1, hmN.2, fun x hx => ?_⟩
  have hm0 : 0 < m := (mul_nonneg hκ hl.le).trans_lt hmN.1
  have hml : m < l := hmN.2.trans_le (by nlinarith)
  have hTb : T m ≤ (ENNReal.ofReal √(8 * C / (κ' - κ)) * F) ^ 2 := by
    refine hmT.trans ?_
    rw [setLAverage_eq, hvol]
    refine ENNReal.div_le_of_le_mul (((setLIntegral_le_lintegral _ _).trans hTI).trans_eq ?_)
    rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity),
      mul_right_comm (ENNReal.ofReal (8 * C / (κ' - κ))), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  have hO := Spaces.isOpen_openSquare z m
  rw [hO.frontier_eq] at hx
  have hx1 : ∀ d, |x d - z d| ≤ m / 2 := by
    have hcl : IsClosed {y : Plane | ∀ d, |y d - z d| ≤ m / 2} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun d => isClosed_le (by fun_prop) continuous_const
    have hsub : openSquare z m ⊆ {y : Plane | ∀ d, |y d - z d| ≤ m / 2} := fun y hy d => (hy d).le
    exact closure_minimal hsub hcl hx.1
  have hxQ : x ∈ openSquare z l := fun d => (hx1 d).trans_lt (by linarith)
  obtain ⟨i, hi⟩ : ∃ i, |x i - z i| = m / 2 := by
    by_contra hcon
    push Not at hcon
    exact hx.2 fun d => lt_of_le_of_ne (hx1 d) (hcon d)
  refine NormsGrid.le_of_sq_le (le_trans ?_ hTb)
  have h1 := pow_le_pow_left' (hH i x hxQ) 2
  have h2 : x i = z i + 1 / 2 * m ∨ x i = z i + -(1 / 2) * m := by
    rcases (abs_eq (by positivity)).1 hi with h3 | h3
    · left; linarith
    · right; linarith
  refine h1.trans ?_
  fin_cases i <;> rcases h2 with h3 | h3 <;> simp only [Fin.zero_eta, Fin.mk_one] at h3 ⊢ <;>
    rw [h3]
  · exact le_self_add.trans le_self_add
  · exact le_add_self.trans le_self_add
  · exact le_self_add.trans le_add_self
  · exact le_add_self.trans le_add_self

end PlanarDrift
