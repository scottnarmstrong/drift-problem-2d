module

public import PlanarDrift.Proofs.Elliptic.NormsGrid.L2
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The estimate behind `b.hs.steps` (§6.1, §6.3;): a field which is
constant on the cells of side `h` of one square, extended by zero, is close to its averages on the
cells of side `η` of any other square, since only the cells which meet a boundary contribute. They
cover at most the fraction `4 η / h` of each cell of the first square. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.NormsGrid

variable {E : Type*} [NormedAddCommGroup E] {z z' : Plane} {l l' : ℝ} {n j : ℕ}

/-- An inequality between integrals over two squares, in the normalized norms. -/
lemma avgNorm_le_of_lintegral (hl : 0 < l) (hl' : 0 < l') {u g : Plane → E}
    (hu : AEStronglyMeasurable u (volume.restrict (openSquare z' l')))
    (hg : AEStronglyMeasurable g (volume.restrict (openSquare z l))) {c : ℝ}
    (h : ∫⁻ x in openSquare z' l', ‖u x‖ₑ ^ 2 ≤
      ENNReal.ofReal c ^ 2 * ∫⁻ x in openSquare z l, ‖g x‖ₑ ^ 2) :
    avgNorm 2 z' l' u ≤ ENNReal.ofReal (l / l' * c) * avgNorm 2 z l g := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, avgNorm_sq (aesm_squareMeasure hu), avgNorm_sq (aesm_squareMeasure hg),
    lintegral_squareMeasure, lintegral_squareMeasure]
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  have h0 : ENNReal.ofReal l ^ 2 ≠ 0 := pow_ne_zero _ (by simpa using hl)
  have e : ENNReal.ofReal (l / l' * c) ^ 2 =
      ENNReal.ofReal c ^ 2 * ENNReal.ofReal l ^ 2 * (ENNReal.ofReal l' ^ 2)⁻¹ := by
    rw [ENNReal.ofReal_mul (div_pos hl hl').le, ENNReal.ofReal_div_of_pos hl', div_eq_mul_inv,
      mul_pow, mul_pow, ENNReal.inv_pow]
    ring
  have h1 : ENNReal.ofReal l ^ 2 * (ENNReal.ofReal l ^ 2)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel h0 (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [e]
  calc (ENNReal.ofReal l' ^ 2)⁻¹ *
        (ENNReal.ofReal c ^ 2 * ∫⁻ x in openSquare z l, ‖g x‖ₑ ^ 2)
      = (ENNReal.ofReal l' ^ 2)⁻¹ * (ENNReal.ofReal c ^ 2 *
          ∫⁻ x in openSquare z l, ‖g x‖ₑ ^ 2) *
          (ENNReal.ofReal l ^ 2 * (ENNReal.ofReal l ^ 2)⁻¹) := by rw [h1, mul_one]
    _ = _ := by ring

/-- The extension by zero and the restriction, in `L²`. -/
lemma avgNorm_indicator_le (hl : 0 < l) (hl' : 0 < l') {g : Plane → E}
    (hg : AEStronglyMeasurable g (volume.restrict (openSquare z l))) :
    avgNorm 2 z' l' ((openSquare z l).indicator g) ≤
      ENNReal.ofReal (l / l') * avgNorm 2 z l g := by
  have hm : AEStronglyMeasurable ((openSquare z l).indicator g) volume :=
    (aestronglyMeasurable_indicator_iff (measurableSet_openSquare z l)).2 hg
  have h := avgNorm_le_of_lintegral (z := z) (z' := z') (l := l) (l' := l') hl hl'
    (u := (openSquare z l).indicator g) (g := g) hm.restrict hg (c := 1) (by
      rw [ENNReal.ofReal_one, one_pow, one_mul]
      refine (setLIntegral_le_lintegral _ _).trans_eq ?_
      rw [← lintegral_indicator (measurableSet_openSquare z l)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ openSquare z l
      · simp only [indicator_of_mem hx]
      · simp [indicator_of_notMem hx])
  rwa [mul_one] at h

/-- The part of a cell of side `h` within distance `η` of its boundary. -/
lemma volume_collar_le (c : Plane) {h η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) :
    volume (openSquare c h \ openSquare c (h - 2 * η)) ≤
      ENNReal.ofReal (min 1 (4 * η / h)) * volume (openSquare c h) := by
  have hsub : openSquare c (h - 2 * η) ⊆ openSquare c h := fun x hx d =>
    (hx d).trans_le (by linarith)
  rw [measure_sdiff hsub (measurableSet_openSquare _ _).nullMeasurableSet
    (Spaces.volume_openSquare_ne_top _ _), Hoelder.volume_openSquare, Hoelder.volume_openSquare]
  rcases le_or_gt (h - 2 * η) 0 with h0 | h0
  · have h1 : 1 ≤ 4 * η / h := by rw [le_div_iff₀ hh]; linarith
    rw [min_eq_left h1, ENNReal.ofReal_one, one_mul]
    exact tsub_le_self
  · rw [← ENNReal.ofReal_pow hh.le, ← ENNReal.ofReal_pow h0.le,
      ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul
        (le_min zero_le_one (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [min_mul_of_nonneg _ _ (sq_nonneg h), one_mul]
    have e : 4 * η / h * h ^ 2 = 4 * η * h := by field_simp
    rw [e]
    exact le_min (by nlinarith) (by nlinarith)

section Inner

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On one square, a field has a distance from its mean which is at most its norm. -/
lemma setLIntegral_sub_mean_le {c : Plane} {t : ℝ} (ht : 0 < t) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare c t))) :
    ∫⁻ x in openSquare c t, ‖f x - ⨍ y in openSquare c t, f y‖ₑ ^ 2 ≤
      ∫⁻ x in openSquare c t, ‖f x‖ₑ ^ 2 := by
  set m := ⨍ y in openSquare c t, f y
  have h1 : MemLp (fun x => f x - m) 2 (volume.restrict (openSquare c t)) :=
    hf.sub (memLp_const m)
  have h2 : avgNorm 2 c t (fun x => f x - m) ^ 2 ≤ avgNorm 2 c t f ^ 2 := by
    rw [avgNorm_sq_eq_ofReal ht h1, avgNorm_sq_eq_ofReal ht hf]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := integral_sq_sub_const ht hf 0
    simp only [sub_zero] at h3
    exact h3 ▸ le_add_of_nonneg_right (sq_nonneg _)
  rw [avgNorm_sq (aesm_squareMeasure h1.aestronglyMeasurable),
    avgNorm_sq (aesm_squareMeasure hf.aestronglyMeasurable), lintegral_squareMeasure,
    lintegral_squareMeasure] at h2
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.2
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (ENNReal.inv_ne_top.2 (pow_ne_zero _ (by simpa using ht)))).1 h2

/-- **The boundary layers.** `Δ` is constant on the cells of generation `n` of the square `(z, l)`,
and it is extended by zero; its distance from the averages on the cells of generation `j` of the
square `(z', l')` is small if the latter cells are smaller. -/
lemma avgNorm_step_sub_cellMean_le (hl : 0 < l) (hl' : 0 < l') {Δ : Plane → E}
    (hΔ : IsStep z l n Δ) :
    avgNorm 2 z' l' (fun x => (openSquare z l).indicator Δ x -
        cellMean z' l' j ((openSquare z l).indicator Δ) x) ≤
      ENNReal.ofReal (l / l' * √(min 1 (4 * (l' / 3 ^ j) / (l / 3 ^ n)))) *
        avgNorm 2 z l Δ := by
  set f := (openSquare z l).indicator Δ with hf
  set h := l / 3 ^ n with hh
  set η := l' / 3 ^ j with hη
  have hh0 : 0 < h := side_pos hl n
  have hη0 : 0 < η := side_pos hl' j
  have hΔm := hΔ.memLp hl
  have hfm : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict (measurableSet_openSquare z l)).2 hΔm
  have hfr : MemLp f 2 (volume.restrict (openSquare z' l')) := hfm.restrict _
  have hPm : MemLp (cellMean z' l' j f) 2 (volume.restrict (openSquare z' l')) :=
    memLp_cellMean _ _ _ _ _ _
  refine avgNorm_le_of_lintegral hl hl'
    (u := fun x => f x - cellMean z' l' j f x) (g := Δ)
    (hfr.sub hPm).aestronglyMeasurable hΔm.aestronglyMeasurable ?_
  have hc0 : 0 ≤ min 1 (4 * η / h) := le_min zero_le_one (by positivity)
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hc0]
  set core : Idx n → Set Plane := fun k => openSquare (subCentre z l (3 ^ n) k) (h - 2 * η)
    with hcore
  set B : Set Plane := ⋃ k, cell z l n k \ core k with hB
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun k =>
    (measurableSet_cell k).diff (measurableSet_openSquare _ _)
  have hcover : ∀ᵐ x ∂volume, x ∈ openSquare z l → x ∈ ⋃ k, cell z l n k :=
    (ae_restrict_iff' (measurableSet_openSquare z l)).1 (ae_mem_iUnion_cells hl n)
  have key : ∀ m : Idx j, ∫⁻ x in cell z' l' j m, ‖f x - cellMean z' l' j f x‖ₑ ^ 2 ≤
      ∫⁻ x in cell z' l' j m, B.indicator (fun x => ‖f x‖ₑ ^ 2) x := by
    intro m
    set c := subCentre z' l' (3 ^ j) m with hc
    have hV : cell z' l' j m = openSquare c η := rfl
    have hfV : MemLp f 2 (volume.restrict (openSquare c η)) := hfm.restrict _
    have hP : ∀ᵐ x ∂volume.restrict (openSquare c η),
        cellMean z' l' j f x = ⨍ y in openSquare c η, f y := by
      filter_upwards [ae_restrict_mem (measurableSet_openSquare c η)] with x hx
      exact cellMean_of_mem (k := m) hl' f hx
    rw [hV, lintegral_congr_ae (g := fun x => ‖f x - ⨍ y in openSquare c η, f y‖ₑ ^ 2)
      (hP.mono fun x hx => by simp only [hx])]
    by_cases hmeet : ∃ x ∈ openSquare c η, ∃ k, x ∈ core k
    · obtain ⟨x, hx, k, hk⟩ := hmeet
      have hsub : openSquare c η ⊆ cell z l n k := by
        intro y hy d
        have h1 := abs_lt.1 (hx d)
        have h2 := abs_lt.1 (hy d)
        have h3 := abs_lt.1 (hk d)
        rw [abs_lt]
        constructor <;> linarith
      obtain ⟨a, ha⟩ := hΔ k
      have hfa : ∀ y ∈ openSquare c η, f y = a := fun y hy => by
        rw [hf, indicator_of_mem (cell_subset hl k (hsub hy))]
        exact ha y (hsub hy)
      have hmean : ⨍ y in openSquare c η, f y = a := by
        have := Norms.isProbabilityMeasure_squareMeasure (z := c) hη0
        rw [Norms.setAverage_eq_integral, integral_congr_ae (g := fun _ => a), integral_const,
          probReal_univ, one_smul]
        exact Measure.ae_smul_measure
          ((ae_restrict_mem (measurableSet_openSquare c η)).mono hfa) _
      have h0 : ∫⁻ y in openSquare c η, ‖f y - ⨍ y in openSquare c η, f y‖ₑ ^ 2 = 0 := by
        rw [hmean]
        refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
        filter_upwards [ae_restrict_mem (measurableSet_openSquare c η)] with y hy
        simp [hfa y hy]
      rw [h0]
      exact zero_le
    · refine (setLIntegral_sub_mean_le hη0 hfV).trans (lintegral_mono_ae ?_)
      filter_upwards [ae_restrict_mem (measurableSet_openSquare c η),
        ae_restrict_of_ae hcover] with x hx hxc
      by_cases hxU : x ∈ openSquare z l
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (hxc hxU)
        have hxB : x ∈ B := mem_iUnion.2 ⟨k, hk, fun h => hmeet ⟨x, hx, k, h⟩⟩
        rw [indicator_of_mem hxB]
      · simp [hf, indicator_of_notMem hxU]
  have hside : ∀ k : Idx n, ∫⁻ x in cell z l n k \ core k, ‖f x‖ₑ ^ 2 ≤
      ENNReal.ofReal (min 1 (4 * η / h)) * ∫⁻ x in cell z l n k, ‖Δ x‖ₑ ^ 2 := by
    intro k
    obtain ⟨a, ha⟩ := hΔ k
    have h1 : ∫⁻ x in cell z l n k, ‖Δ x‖ₑ ^ 2 = ‖a‖ₑ ^ 2 * volume (cell z l n k) := by
      rw [← setLIntegral_const]
      refine setLIntegral_congr_fun (measurableSet_cell k) fun x hx => ?_
      simp only [ha x hx]
    have h2 : ∫⁻ x in cell z l n k \ core k, ‖f x‖ₑ ^ 2 =
        ‖a‖ₑ ^ 2 * volume (cell z l n k \ core k) := by
      rw [← setLIntegral_const]
      refine setLIntegral_congr_fun
        ((measurableSet_cell k).diff (measurableSet_openSquare _ _)) fun x hx => ?_
      simp only [hf, indicator_of_mem (cell_subset hl k hx.1), ha x hx.1]
    rw [h1, h2, mul_left_comm]
    exact mul_le_mul' le_rfl (volume_collar_le _ hh0 hη0.le)
  calc ∫⁻ x in openSquare z' l', ‖f x - cellMean z' l' j f x‖ₑ ^ 2
      = ∑ m : Idx j, ∫⁻ x in cell z' l' j m, ‖f x - cellMean z' l' j f x‖ₑ ^ 2 :=
        setLIntegral_eq_sum hl' j _
    _ ≤ ∑ m : Idx j, ∫⁻ x in cell z' l' j m, B.indicator (fun x => ‖f x‖ₑ ^ 2) x :=
        Finset.sum_le_sum fun m _ => key m
    _ = ∫⁻ x in openSquare z' l', B.indicator (fun x => ‖f x‖ₑ ^ 2) x :=
        (setLIntegral_eq_sum hl' j _).symm
    _ ≤ ∫⁻ x, B.indicator (fun x => ‖f x‖ₑ ^ 2) x := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in B, ‖f x‖ₑ ^ 2 := lintegral_indicator hBm _
    _ ≤ ∑' k, ∫⁻ x in cell z l n k \ core k, ‖f x‖ₑ ^ 2 := lintegral_iUnion_le _ _
    _ = ∑ k, ∫⁻ x in cell z l n k \ core k, ‖f x‖ₑ ^ 2 := tsum_fintype _
    _ ≤ ∑ k : Idx n, ENNReal.ofReal (min 1 (4 * η / h)) *
          ∫⁻ x in cell z l n k, ‖Δ x‖ₑ ^ 2 := Finset.sum_le_sum fun k _ => hside k
    _ = _ := by rw [← Finset.mul_sum, ← setLIntegral_eq_sum hl n]

/-! ### The decomposition into the generations -/

/-- `Ψ_0` and the differences `Ψ_{n+1} - Ψ_n`. -/
@[expose] noncomputable def piece (z : Plane) (l : ℝ) (Ψ : Plane → E) : ℕ → Plane → E
  | 0 => cellMean z l 0 Ψ
  | n + 1 => fun x => cellMean z l (n + 1) Ψ x - cellMean z l n Ψ x

omit [CompleteSpace E] in
lemma isStep_piece (hl : 0 < l) (Ψ : Plane → E) :
    ∀ n, IsStep z l n (piece z l Ψ n)
  | 0 => isStep_cellMean hl 0 Ψ
  | n + 1 => (isStep_cellMean hl (n + 1) Ψ).sub
      ((isStep_cellMean hl n Ψ).mono hl (Nat.le_succ n))

omit [CompleteSpace E] in
lemma sum_piece (Ψ : Plane → E) (N : ℕ) (x : Plane) :
    ∑ n ∈ Finset.range (N + 1), piece z l Ψ n x = cellMean z l N Ψ x := by
  induction N with
  | zero => simp [piece]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [piece]
      abel

/-- The distance of `1_□ Ψ` from its averages on the cells of another square, through the
differences of the averages of `Ψ`. -/
lemma avgNorm_grid_le (hl : 0 < l) (hl' : 0 < l') {Ψ : Plane → E}
    (hΨ : MemLp Ψ 2 (volume.restrict (openSquare z l))) (j : ℕ) :
    avgNorm 2 z' l' (fun x => (openSquare z l).indicator Ψ x -
        cellMean z' l' j ((openSquare z l).indicator Ψ) x) ≤
      ENNReal.ofReal (l / l') * ∑' n : ℕ,
        ENNReal.ofReal (√(min 1 (4 * (l' / 3 ^ j) / (l / 3 ^ n)))) *
          avgNorm 2 z l (piece z l Ψ n) := by
  set U := openSquare z l with hU
  set a : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (√(min 1 (4 * (l' / 3 ^ j) / (l / 3 ^ n)))) *
    avgNorm 2 z l (piece z l Ψ n) with ha
  set T : (Plane → E) → Plane → E := fun u x => u x - cellMean z' l' j u x with hT
  have hind : ∀ {g : Plane → E}, MemLp g 2 (volume.restrict U) →
      MemLp (U.indicator g) 2 (volume.restrict (openSquare z' l')) := fun hg =>
    ((memLp_indicator_iff_restrict (measurableSet_openSquare z l)).2 hg).restrict _
  have bound : ∀ N : ℕ, avgNorm 2 z' l' (T (U.indicator Ψ)) ≤ ENNReal.ofReal (l / l') *
      (avgNorm 2 z l (fun x => Ψ x - cellMean z l N Ψ x) + ∑' n, a n) := by
    intro N
    have hS : MemLp (cellMean z l N Ψ) 2 (volume.restrict U) := memLp_cellMean _ _ _ _ _ _
    have hR : MemLp (fun x => Ψ x - cellMean z l N Ψ x) 2 (volume.restrict U) := hΨ.sub hS
    have hp : ∀ n, MemLp (piece z l Ψ n) 2 (volume.restrict U) := fun n =>
      (isStep_piece hl Ψ n).memLp hl
    have hsplit : U.indicator Ψ = fun x =>
        U.indicator (fun y => Ψ y - cellMean z l N Ψ y) x +
          ∑ n ∈ Finset.range (N + 1), U.indicator (piece z l Ψ n) x := by
      funext x
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx, sum_piece, sub_add_cancel]
      · simp only [indicator_of_notMem hx, Finset.sum_const_zero, add_zero]
    have hTsplit : T (U.indicator Ψ) = fun x =>
        T (U.indicator fun y => Ψ y - cellMean z l N Ψ y) x +
          ∑ n ∈ Finset.range (N + 1), T (U.indicator (piece z l Ψ n)) x := by
      funext x
      have hsum : MemLp (fun y => ∑ n ∈ Finset.range (N + 1), U.indicator (piece z l Ψ n) y) 2
          (volume.restrict (openSquare z' l')) :=
        memLp_finsetSum _ fun n _ => hind (hp n)
      have h1 : cellMean z' l' j (U.indicator Ψ) x =
          cellMean z' l' j (U.indicator fun y => Ψ y - cellMean z l N Ψ y) x +
            ∑ n ∈ Finset.range (N + 1), cellMean z' l' j (U.indicator (piece z l Ψ n)) x := by
        have h2 := cellMean_sub (z := z') hl' j
          (f := U.indicator Ψ) (g := fun y => ∑ n ∈ Finset.range (N + 1),
            U.indicator (piece z l Ψ n) y) (hind hΨ) hsum x
        have h3 : (fun y => U.indicator Ψ y - ∑ n ∈ Finset.range (N + 1),
            U.indicator (piece z l Ψ n) y) =
            U.indicator fun y => Ψ y - cellMean z l N Ψ y := by
          funext y
          rw [congrFun hsplit y, add_sub_cancel_right]
        rw [h3, cellMean_sum hl' j _ (fun n _ => hind (hp n))] at h2
        rw [h2, sub_add_cancel]
      simp only [hT]
      rw [congrFun hsplit x, h1, Finset.sum_sub_distrib]
      abel
    rw [hTsplit, mul_add]
    refine (avgNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (avgNorm_sub_cellMean_le hl' j (hind hR)).trans
        (avgNorm_indicator_le hl hl' hR.aestronglyMeasurable)
    · have hTm : ∀ n ∈ Finset.range (N + 1), AEStronglyMeasurable
          (T (U.indicator (piece z l Ψ n))) (squareMeasure z' l') := fun n _ =>
        aesm_squareMeasure ((hind (hp n)).sub (memLp_cellMean _ _ _ _ _ _)).aestronglyMeasurable
      have e : (fun x => ∑ n ∈ Finset.range (N + 1), T (U.indicator (piece z l Ψ n)) x) =
          ∑ n ∈ Finset.range (N + 1), T (U.indicator (piece z l Ψ n)) := by
        funext x
        rw [Finset.sum_apply]
      rw [e, avgNorm]
      refine (eLpNorm_sum_le (by norm_num)).trans ?_
      refine le_trans ?_ (mul_le_mul' le_rfl (ENNReal.sum_le_tsum (Finset.range (N + 1))))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      refine (avgNorm_step_sub_cellMean_le (j := j) hl hl' (isStep_piece hl Ψ n)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hlim : Tendsto (fun N => ENNReal.ofReal (l / l') *
      (avgNorm 2 z l (fun x => Ψ x - cellMean z l N Ψ x) + ∑' n, a n)) atTop
      (𝓝 (ENNReal.ofReal (l / l') * (0 + ∑' n, a n))) :=
    ENNReal.Tendsto.const_mul ((tendsto_avgNorm_sub_cellMean hl hΨ).add tendsto_const_nhds)
      (Or.inr ENNReal.ofReal_ne_top)
  rw [zero_add] at hlim
  exact ge_of_tendsto' hlim bound

end Inner

end PlanarDrift.NormsGrid
