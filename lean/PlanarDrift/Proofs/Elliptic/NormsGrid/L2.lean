module

public import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

/-! The averages on the cells in `L²`, for the targets of `Statements/Elliptic/NormsGrid.lean`
(§6.1, §6.3; node `b.triadic`): `G ↦ G_i` is the orthogonal projection on the fields which are
constant on the cells of generation `i`, the projections increase with `i`, and `G_i → G`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.NormsGrid

variable {E : Type*} [NormedAddCommGroup E] {z : Plane} {l : ℝ} {i j : ℕ}

lemma norm_sub_le_of_mem_openSquare {x y c : Plane} {t : ℝ} (hx : x ∈ openSquare c t)
    (hy : y ∈ openSquare c t) : ‖x - y‖ ≤ 2 * t := by
  have h : ∀ d, ‖(x - y) d‖ ^ 2 ≤ t ^ 2 := fun d => by
    have h1 := abs_lt.1 (hx d)
    have h2 := abs_lt.1 (hy d)
    have h3 : |x d - y d| ≤ t := abs_le.2 ⟨by linarith, by linarith⟩
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) h3 2
  have ht : 0 < t := by
    have := (abs_nonneg _).trans_lt (hx 0); linarith
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [h 0, h 1, sq_nonneg t]

lemma aesm_squareMeasure {f : Plane → E}
    (hf : AEStronglyMeasurable f (volume.restrict (openSquare z l))) :
    AEStronglyMeasurable f (squareMeasure z l) :=
  hf.smul_measure _

lemma avgNorm_sq {f : Plane → E} (hf : AEStronglyMeasurable f (squareMeasure z l)) :
    avgNorm 2 z l f ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂squareMeasure z l := by
  rw [avgNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma avgNorm_sq_eq_ofReal (hl : 0 < l) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    avgNorm 2 z l f ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂squareMeasure z l) := by
  have h := (Norms.memLp_squareMeasure_iff hl).2 hf
  rw [avgNorm_sq h.aestronglyMeasurable, ofReal_integral_eq_lintegral_ofReal
    (h.integrable_norm_pow (by norm_num)) (.of_forall fun _ => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma avgNorm_ne_top (hl : 0 < l) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) : avgNorm 2 z l f ≠ ∞ :=
  ((Norms.memLp_squareMeasure_iff hl).2 hf).ne

/-! ### Step functions -/

/-- `H` is constant on each cell of generation `i`. -/
@[expose] def IsStep (z : Plane) (l : ℝ) (i : ℕ) (H : Plane → E) : Prop :=
  ∀ k : Idx i, ∃ a : E, ∀ x ∈ cell z l i k, H x = a

lemma IsStep.sub {H H' : Plane → E} (h : IsStep z l i H) (h' : IsStep z l i H') :
    IsStep z l i (fun x => H x - H' x) := fun k => by
  obtain ⟨a, ha⟩ := h k
  obtain ⟨b, hb⟩ := h' k
  exact ⟨a - b, fun x hx => by simp only [ha x hx, hb x hx]⟩

omit [NormedAddCommGroup E] in
lemma IsStep.mono (hl : 0 < l) (hij : i ≤ j) {H : Plane → E} (h : IsStep z l i H) :
    IsStep z l j H := fun k => by
  obtain ⟨K, hK⟩ := exists_cell_subset hl hij k
  obtain ⟨a, ha⟩ := h K
  exact ⟨a, fun x hx => ha x (hK hx)⟩

lemma IsStep.memLp (hl : 0 < l) {H : Plane → E} (h : IsStep z l i H) :
    MemLp H 2 (volume.restrict (openSquare z l)) := by
  choose a ha using h
  have hae : ∀ᵐ x ∂volume.restrict (openSquare z l),
      H x = ∑ k, (cell z l i k).indicator (fun _ => a k) x := by
    filter_upwards [ae_mem_iUnion_cells (z := z) hl i] with x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    rw [Finset.sum_eq_single k, indicator_of_mem hk, ha k x hk]
    · exact fun k' _ h => indicator_of_notMem
        (fun h' => Set.disjoint_left.1 (cell_disjoint hl h) h' hk) _
    · exact fun h => absurd (Finset.mem_univ k) h
  exact (memLp_finsetSum _ fun k _ =>
    (memLp_const (a k)).indicator (measurableSet_cell k)).ae_eq (hae.mono fun _ h => h.symm)

variable [NormedSpace ℝ E]

lemma isStep_cellMean (hl : 0 < l) (i : ℕ) (G : Plane → E) : IsStep z l i (cellMean z l i G) :=
  fun k => ⟨⨍ y in cell z l i k, G y, fun _ hx => cellMean_of_mem hl G hx⟩

lemma cellMean_sub (hl : 0 < l) (i : ℕ) {f g : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) (x : Plane) :
    cellMean z l i (fun y => f y - g y) x = cellMean z l i f x - cellMean z l i g x := by
  rw [cellMean, cellMean, cellMean, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ {u : Plane → E}, MemLp u 2 (volume.restrict (openSquare z l)) →
      Integrable u (volume.restrict (cell z l i k)) := fun hu =>
    (hu.integrable (by norm_num)).mono_measure
      (Measure.restrict_mono (cell_subset hl k) le_rfl)
  by_cases hx : x ∈ cell z l i k
  · simp only [indicator_of_mem hx, setAverage_eq]
    rw [integral_sub (h hf) (h hg), smul_sub]
  · simp only [indicator_of_notMem hx, sub_zero]

lemma cellMean_sum (hl : 0 < l) (i : ℕ) {ι : Type*} (s : Finset ι) {f : ι → Plane → E}
    (hf : ∀ n ∈ s, MemLp (f n) 2 (volume.restrict (openSquare z l))) (x : Plane) :
    cellMean z l i (fun y => ∑ n ∈ s, f n y) x = ∑ n ∈ s, cellMean z l i (f n) x := by
  simp only [cellMean]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hx : x ∈ cell z l i k
  · simp only [indicator_of_mem hx, setAverage_eq]
    rw [integral_finsetSum s fun n hn => ((hf n hn).integrable (by norm_num)).mono_measure
      (Measure.restrict_mono (cell_subset hl k) le_rfl), Finset.smul_sum]
  · simp only [indicator_of_notMem hx, Finset.sum_const_zero]

/-! ### Real integrals -/

lemma integral_eq_sum_cells (hl : 0 < l) (i : ℕ) {f : Plane → E}
    (hf : Integrable f (volume.restrict (openSquare z l))) :
    ∫ x, f x ∂squareMeasure z l = ((9 : ℝ) ^ i)⁻¹ •
      ∑ k : Idx i, ∫ x, f x ∂squareMeasure (subCentre z l (3 ^ i) k) (l / 3 ^ i) := by
  have h : (l ^ 2)⁻¹ = ((9 : ℝ) ^ i)⁻¹ * ((l / 3 ^ i) ^ 2)⁻¹ := by
    rw [← mul_inv, div_pow, ← pow_mul, mul_comm i, pow_mul]
    norm_num
    field_simp
  simp only [integral_squareMeasure _ hl, integral_squareMeasure _ (side_pos hl i),
    ← Finset.smul_sum]
  rw [setIntegral_eq_sum hl i hf, h, mul_smul]
  rfl

/-! ### Orthogonality -/

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The mean is the best constant approximation: Pythagoras on one square. -/
lemma integral_sq_sub_const {c : Plane} {t : ℝ} (ht : 0 < t) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare c t))) (a : E) :
    ∫ x, ‖f x - a‖ ^ 2 ∂squareMeasure c t =
      (∫ x, ‖f x - ⨍ y in openSquare c t, f y‖ ^ 2 ∂squareMeasure c t) +
        ‖(⨍ y in openSquare c t, f y) - a‖ ^ 2 := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := c) ht
  have hf' := (Norms.memLp_squareMeasure_iff ht).2 hf
  have hi : Integrable f (squareMeasure c t) := hf'.integrable (by norm_num)
  rw [Norms.setAverage_eq_integral]
  set m := ∫ x, f x ∂squareMeasure c t with hm
  have h1 : Integrable (fun x => ‖f x - m‖ ^ 2) (squareMeasure c t) :=
    (hf'.sub (memLp_const m)).integrable_norm_pow (by norm_num)
  have h2 : Integrable (fun x => 2 * ⟪m - a, f x - m⟫) (squareMeasure c t) :=
    ((hi.sub (integrable_const m)).const_inner (𝕜 := ℝ) (m - a)).const_mul 2
  have e : ∀ x, ‖f x - a‖ ^ 2 = ‖f x - m‖ ^ 2 + 2 * ⟪m - a, f x - m⟫ + ‖m - a‖ ^ 2 := by
    intro x
    rw [show f x - a = (f x - m) + (m - a) by abel, norm_add_sq_real, real_inner_comm]
  have h0 : ∫ x, ⟪m - a, f x - m⟫ ∂squareMeasure c t = 0 := by
    have hsub : Integrable (fun x => f x - m) (squareMeasure c t) := hi.sub (integrable_const m)
    rw [integral_inner hsub, integral_sub hi (integrable_const m), integral_const,
      probReal_univ, one_smul, ← hm, sub_self, inner_zero_right]
  simp_rw [e]
  have h12 : Integrable (fun x => ‖f x - m‖ ^ 2 + 2 * ⟪m - a, f x - m⟫) (squareMeasure c t) :=
    h1.add h2
  rw [integral_add h12 (integrable_const _), integral_add h1 h2, integral_const_mul, h0,
    integral_const, probReal_univ, one_smul, mul_zero, add_zero]

/-- `f - H = (f - f_i) + (f_i - H)` is orthogonal if `H` is constant on the cells. -/
lemma avgNorm_sq_sub_step (hl : 0 < l) {f H : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) (hH : IsStep z l i H) :
    avgNorm 2 z l (fun x => f x - H x) ^ 2 =
      avgNorm 2 z l (fun x => f x - cellMean z l i f x) ^ 2 +
        avgNorm 2 z l (fun x => cellMean z l i f x - H x) ^ 2 := by
  have hHm := hH.memLp hl
  have hc : MemLp (cellMean z l i f) 2 (volume.restrict (openSquare z l)) :=
    memLp_cellMean _ _ _ _ _ _
  have m1 : MemLp (fun x => f x - H x) 2 (volume.restrict (openSquare z l)) := hf.sub hHm
  have m2 : MemLp (fun x => f x - cellMean z l i f x) 2 (volume.restrict (openSquare z l)) :=
    hf.sub hc
  have m3 : MemLp (fun x => cellMean z l i f x - H x) 2 (volume.restrict (openSquare z l)) :=
    hc.sub hHm
  rw [avgNorm_sq_eq_ofReal hl m1, avgNorm_sq_eq_ofReal hl m2, avgNorm_sq_eq_ofReal hl m3,
    ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)]
  congr 1
  have hint : ∀ {u : Plane → E}, MemLp u 2 (volume.restrict (openSquare z l)) →
      Integrable (fun x => ‖u x‖ ^ 2) (volume.restrict (openSquare z l)) := fun hu =>
    hu.integrable_norm_pow (by norm_num)
  rw [integral_eq_sum_cells hl i (hint m1), integral_eq_sum_cells hl i (hint m2),
    integral_eq_sum_cells hl i (hint m3), ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs := side_pos hl i
  obtain ⟨a, ha⟩ := hH k
  set c := subCentre z l (3 ^ i) k
  set t := l / 3 ^ i
  have hfk : MemLp f 2 (volume.restrict (openSquare c t)) :=
    hf.mono_measure (Measure.restrict_mono (cell_subset hl k) le_rfl)
  have hae : ∀ᵐ x ∂squareMeasure c t,
      H x = a ∧ cellMean z l i f x = ⨍ y in openSquare c t, f y := by
    have : ∀ᵐ x ∂volume.restrict (openSquare c t), x ∈ openSquare c t :=
      ae_restrict_mem (measurableSet_openSquare c t)
    refine Measure.ae_smul_measure (this.mono fun x hx => ?_) _
    exact ⟨ha x hx, cellMean_of_mem (k := k) hl f hx⟩
  have := Norms.isProbabilityMeasure_squareMeasure (z := c) hs
  rw [integral_congr_ae (g := fun x => ‖f x - a‖ ^ 2) (hae.mono fun x hx => by
      simp only [hx.1]),
    integral_congr_ae (f := fun x => ‖f x - cellMean z l i f x‖ ^ 2)
      (g := fun x => ‖f x - ⨍ y in openSquare c t, f y‖ ^ 2) (hae.mono fun x hx => by
      simp only [hx.2]),
    integral_congr_ae (f := fun x => ‖cellMean z l i f x - H x‖ ^ 2)
      (g := fun _ => ‖(⨍ y in openSquare c t, f y) - a‖ ^ 2) (hae.mono fun x hx => by
      simp only [hx.1, hx.2]),
    integral_const, probReal_univ, one_smul]
  exact integral_sq_sub_const hs hfk a

lemma avgNorm_sq_eq_add (hl : 0 < l) (i : ℕ) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    avgNorm 2 z l f ^ 2 = avgNorm 2 z l (fun x => f x - cellMean z l i f x) ^ 2 +
      avgNorm 2 z l (cellMean z l i f) ^ 2 := by
  have h := avgNorm_sq_sub_step (i := i) hl hf (H := fun _ => (0 : E)) fun _ => ⟨0, fun _ _ => rfl⟩
  simpa only [sub_zero] using h

lemma le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

lemma avgNorm_sub_cellMean_le (hl : 0 < l) (i : ℕ) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    avgNorm 2 z l (fun x => f x - cellMean z l i f x) ≤ avgNorm 2 z l f :=
  le_of_sq_le (avgNorm_sq_eq_add hl i hf ▸ le_self_add)

lemma avgNorm_cellMean_le (hl : 0 < l) (i : ℕ) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    avgNorm 2 z l (cellMean z l i f) ≤ avgNorm 2 z l f :=
  le_of_sq_le (avgNorm_sq_eq_add hl i hf ▸ le_add_self)

/-- `‖Ψ_j - Ψ_i‖ ≤ ‖Ψ - Ψ_i‖` for `i ≤ j`. -/
lemma avgNorm_cellMean_sub_le (hl : 0 < l) (hij : i ≤ j) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    avgNorm 2 z l (fun x => cellMean z l j f x - cellMean z l i f x) ≤
      avgNorm 2 z l (fun x => f x - cellMean z l i f x) :=
  le_of_sq_le (avgNorm_sq_sub_step (i := j) hl hf ((isStep_cellMean hl i f).mono hl hij) ▸
    le_add_self)

/-- Against a field which is constant on the cells, only the averages of `f` count. -/
lemma integral_inner_step (hl : 0 < l) {f H : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) (hH : IsStep z l i H) :
    ∫ x, ⟪f x, H x⟫ ∂squareMeasure z l =
      ∫ x, ⟪cellMean z l i f x, H x⟫ ∂squareMeasure z l := by
  have hHm := hH.memLp hl
  have hc : MemLp (cellMean z l i f) 2 (volume.restrict (openSquare z l)) :=
    memLp_cellMean _ _ _ _ _ _
  have hint : ∀ {u v : Plane → E}, MemLp u 2 (volume.restrict (openSquare z l)) →
      MemLp v 2 (volume.restrict (openSquare z l)) →
      Integrable (fun x => ⟪u x, v x⟫) (volume.restrict (openSquare z l)) := fun hu hv =>
    (hu.norm.integrable_mul hv.norm).mono'
      (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
      (.of_forall fun _ => norm_inner_le_norm _ _)
  rw [integral_eq_sum_cells hl i (hint hf hHm), integral_eq_sum_cells hl i (hint hc hHm)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs := side_pos hl i
  obtain ⟨a, ha⟩ := hH k
  set c := subCentre z l (3 ^ i) k
  set t := l / 3 ^ i
  have hfk : MemLp f 2 (volume.restrict (openSquare c t)) :=
    hf.mono_measure (Measure.restrict_mono (cell_subset hl k) le_rfl)
  have := Norms.isProbabilityMeasure_squareMeasure (z := c) hs
  have hae : ∀ᵐ x ∂squareMeasure c t,
      H x = a ∧ cellMean z l i f x = ⨍ y in openSquare c t, f y := by
    have : ∀ᵐ x ∂volume.restrict (openSquare c t), x ∈ openSquare c t :=
      ae_restrict_mem (measurableSet_openSquare c t)
    refine Measure.ae_smul_measure (this.mono fun x hx => ?_) _
    exact ⟨ha x hx, cellMean_of_mem (k := k) hl f hx⟩
  have hi : Integrable f (squareMeasure c t) :=
    ((Norms.memLp_squareMeasure_iff hs).2 hfk).integrable (by norm_num)
  rw [integral_congr_ae (g := fun x => ⟪a, f x⟫) (hae.mono fun x hx => by
      simp only [hx.1, real_inner_comm a]),
    integral_congr_ae (f := fun x => ⟪cellMean z l i f x, H x⟫)
      (g := fun _ => ⟪a, ⨍ y in openSquare c t, f y⟫) (hae.mono fun x hx => by
      simp only [hx.1, hx.2, real_inner_comm a]),
    integral_inner hi, integral_const, probReal_univ, one_smul, Norms.setAverage_eq_integral]

omit [CompleteSpace E] in
/-- The inequality of Cauchy and Schwarz for the normalized norms. -/
lemma abs_integral_inner_le (hl : 0 < l) {f g : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    ENNReal.ofReal |∫ x, ⟪f x, g x⟫ ∂squareMeasure z l| ≤ avgNorm 2 z l f * avgNorm 2 z l g := by
  have hf' := (Norms.memLp_squareMeasure_iff hl).2 hf
  have hg' := (Norms.memLp_squareMeasure_iff hl).2 hg
  have h : ∫ x, ⟪f x, g x⟫ ∂squareMeasure z l = ⟪hf'.toLp f, hg'.toLp g⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  refine (ENNReal.ofReal_le_ofReal (h ▸ abs_real_inner_le_norm _ _)).trans_eq ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _), Lp.norm_toLp, Lp.norm_toLp,
    ENNReal.ofReal_toReal hf'.eLpNorm_ne_top, ENNReal.ofReal_toReal hg'.eLpNorm_ne_top]
  rfl

/-! ### Convergence -/

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma avgNorm_sub_le (f g : Plane → E) :
    avgNorm 2 z l (fun x => f x - g x) ≤ avgNorm 2 z l f + avgNorm 2 z l g :=
  eLpNorm_sub_le (by norm_num)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma avgNorm_add_le (f g : Plane → E) :
    avgNorm 2 z l (fun x => f x + g x) ≤ avgNorm 2 z l f + avgNorm 2 z l g :=
  eLpNorm_add_le (by norm_num)

/-- The averages on the cells converge in `L²`. -/
theorem tendsto_avgNorm_sub_cellMean (hl : 0 < l) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    Tendsto (fun n => avgNorm 2 z l (fun x => f x - cellMean z l n f x)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | htop
  · exact ⟨0, fun _ _ => le_top⟩
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have hε3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  set w : ℝ≥0∞ := ((volume (openSquare z l))⁻¹) ^ (1 / 2 : ℝ) with hw
  have hw0 : w ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.inv_ne_top.2 (Spaces.volume_openSquare_ne_zero _ hl))
  have hF : MemLp ((openSquare z l).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict (measurableSet_openSquare z l)).2 hf
  obtain ⟨g, hgc, hgf, hgcont, hg2⟩ := hF.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ε := ε / 3 / (w + 1))
    (ENNReal.div_pos hε3 (ENNReal.add_ne_top.2 ⟨hw0, ENNReal.one_ne_top⟩)).ne'
  have hgr : MemLp g 2 (volume.restrict (openSquare z l)) := hg2.restrict _
  have hfg : avgNorm 2 z l (fun x => f x - g x) ≤ ε / 3 := by
    have h1 : eLpNorm (fun x => f x - g x) 2 (volume.restrict (openSquare z l)) ≤
        ε / 3 / (w + 1) := by
      refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) ((eLpNorm_mono_measure _
        (Measure.restrict_le_self (s := openSquare z l))).trans hgf)
      filter_upwards [ae_restrict_mem (measurableSet_openSquare z l)] with x hx
      simp only [Pi.sub_apply, indicator_of_mem hx]
    have h2 : avgNorm 2 z l (fun x => f x - g x) =
        w * eLpNorm (fun x => f x - g x) 2 (volume.restrict (openSquare z l)) := by
      have hm : AEStronglyMeasurable (fun x => f x - g x)
          (volume.restrict (openSquare z l)) := (hf.sub hgr).aestronglyMeasurable
      rw [avgNorm, squareMeasure,
        eLpNorm_smul_measure_of_ne_top (by norm_num) (fun x => f x - g x) _ hm, smul_eq_mul]
      norm_num [hw]
    rw [h2]
    refine (mul_le_mul' (le_self_add : w ≤ w + 1) h1).trans ?_
    rw [ENNReal.mul_div_cancel (by simp) (ENNReal.add_ne_top.2 ⟨hw0, ENNReal.one_ne_top⟩)]
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε / 3 := by
    have h3 : ε / 3 ≠ ∞ := ENNReal.div_ne_top htop (by norm_num)
    exact ⟨(ε / 3).toReal, ENNReal.toReal_pos hε3 h3, ENNReal.ofReal_toReal_le⟩
  obtain ⟨η, hη, hηg⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hgcont) δ hδ0
  have h13 : Tendsto (fun n : ℕ => 2 * (l / 3 ^ n)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num)
      (by norm_num)).const_mul (2 * l)
    rw [mul_zero] at this
    exact this.congr fun n => by rw [inv_pow]; ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h13.eventually (gt_mem_nhds hη))
  refine ⟨N, fun n hn => ?_⟩
  have hgg : avgNorm 2 z l (fun x => g x - cellMean z l n g x) ≤ ε / 3 := by
    have hae : ∀ᵐ x ∂squareMeasure z l, ‖g x - cellMean z l n g x‖ ≤ δ := by
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_mem_iUnion_cells (z := z) hl n] with x hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      have hs := side_pos hl n
      have := Norms.isProbabilityMeasure_squareMeasure
        (z := subCentre z l (3 ^ n) k) hs
      have hgk : Integrable g (squareMeasure (subCentre z l (3 ^ n) k) (l / 3 ^ n)) :=
        ((Norms.memLp_squareMeasure_iff hs).2 (hg2.restrict _)).integrable (by norm_num)
      have e : g x - cellMean z l n g x =
          ∫ y, (g x - g y) ∂squareMeasure (subCentre z l (3 ^ n) k) (l / 3 ^ n) := by
        rw [integral_sub (integrable_const _) hgk, integral_const, probReal_univ, one_smul,
          cellMean_of_mem hl g hk, cell, Norms.setAverage_eq_integral]
      rw [e]
      refine (norm_integral_le_of_norm_le_const (C := δ) ?_).trans
        (by rw [probReal_univ, mul_one])
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem (measurableSet_openSquare _ _)] with y hy
      rw [← dist_eq_norm]
      refine (hηg ?_).le
      rw [dist_eq_norm]
      exact (norm_sub_le_of_mem_openSquare hk hy).trans_lt (hN n hn)
    refine (eLpNorm_le_of_ae_bound ?_ hae).trans ?_
    · exact aesm_squareMeasure
        (hgr.aestronglyMeasurable.sub (stronglyMeasurable_cellMean _ _ _ _).aestronglyMeasurable)
    · rw [measure_univ, ENNReal.one_rpow, one_mul]
      exact hδ
  have hsplit : (fun x => f x - cellMean z l n f x) = fun x =>
      ((f x - g x) - cellMean z l n (fun y => f y - g y) x) + (g x - cellMean z l n g x) := by
    funext x
    rw [cellMean_sub hl n hf hgr]
    abel
  have hfgm : MemLp (fun y => f y - g y) 2 (volume.restrict (openSquare z l)) := hf.sub hgr
  calc avgNorm 2 z l (fun x => f x - cellMean z l n f x)
      ≤ avgNorm 2 z l (fun x => (f x - g x) - cellMean z l n (fun y => f y - g y) x) +
          avgNorm 2 z l (fun x => g x - cellMean z l n g x) := by
        rw [hsplit]; exact avgNorm_add_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add ((avgNorm_sub_cellMean_le hl n hfgm).trans hfg) hgg
    _ ≤ ε / 3 + ε / 3 + ε / 3 := le_self_add
    _ = ε := ENNReal.add_thirds ε

end Inner

end PlanarDrift.NormsGrid
