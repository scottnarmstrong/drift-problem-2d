module

public import PlanarDrift.Proofs.Elliptic.NormsBasic
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The triadic cells of a square, for the targets of `Statements/Elliptic/NormsGrid.lean`
(`b.hs.steps`, (6.17), §6.1, §6.3): the cells are disjoint and cover the square up
to a null set, integrals over the square are sums over the cells, and the cells of a cell are cells.
Elementary facts on the definitions of `Defs/Norms.lean` (node `b.triadic`). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.NormsGrid

variable {E : Type*} [NormedAddCommGroup E] {z : Plane} {l : ℝ} {i : ℕ}

/-- The indices of the cells of generation `i`. -/
abbrev Idx (i : ℕ) : Type := Fin 2 → Fin (3 ^ i)

lemma measurableSet_openSquare (z : Plane) (l : ℝ) : MeasurableSet (openSquare z l) :=
  (Norms.isOpen_openSquare z l).measurableSet

lemma measurableSet_cell (k : Idx i) : MeasurableSet (cell z l i k) :=
  measurableSet_openSquare _ _

lemma side_pos (hl : 0 < l) (i : ℕ) : 0 < l / 3 ^ i := by positivity

lemma mem_cell_iff {k : Idx i} {x : Plane} :
    x ∈ cell z l i k ↔ ∀ d, z d - l / 2 + l / 3 ^ i * (k d : ℕ) < x d ∧
      x d < z d - l / 2 + l / 3 ^ i * ((k d : ℕ) + 1) := by
  refine forall_congr' fun d => ?_
  have h : x d - subCentre z l (3 ^ i) k d =
      x d - (z d - l / 2 + l / 3 ^ i * (k d : ℕ)) - l / 3 ^ i / 2 := by
    simp only [subCentre, Nat.cast_pow, Nat.cast_ofNat]; ring
  rw [h, abs_lt, mul_add, mul_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma cell_subset (hl : 0 < l) (k : Idx i) : cell z l i k ⊆ openSquare z l := by
  intro x hx d
  have h := mem_cell_iff.1 hx d
  have hs := side_pos hl i
  have h3 : ((k d : ℕ) : ℝ) + 1 ≤ 3 ^ i := by exact_mod_cast (k d).2
  have h4 : l / 3 ^ i * 3 ^ i = l := by field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 hs.le
  have h6 : (0 : ℝ) ≤ l / 3 ^ i * (k d : ℕ) := by positivity
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

lemma cell_disjoint (hl : 0 < l) {k k' : Idx i} (h : k ≠ k') :
    Disjoint (cell z l i k) (cell z l i k') := by
  refine Set.disjoint_left.2 fun x hx hx' => h (funext fun d => Fin.ext ?_)
  have hs := side_pos hl i
  have key : ∀ {m n : ℕ}, z d - l / 2 + l / 3 ^ i * m < x d →
      x d < z d - l / 2 + l / 3 ^ i * (n + 1) → m ≤ n := by
    intro m n h1 h2
    have h3 : l / 3 ^ i * (m : ℝ) < l / 3 ^ i * ((n : ℝ) + 1) := by linarith
    have h4 := (mul_lt_mul_iff_right₀ hs).1 h3
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)
  have a := mem_cell_iff.1 hx d
  have b := mem_cell_iff.1 hx' d
  exact le_antisymm (key a.1 b.2) (key b.1 a.2)

lemma card_idx (i : ℕ) : Fintype.card (Idx i) = 9 ^ i := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- The volume of the square is the sum of the volumes of its cells. -/
lemma nine_mul_volume_cell (i : ℕ) :
    (9 : ℝ≥0∞) ^ i * ENNReal.ofReal (l / 3 ^ i) ^ 2 = ENNReal.ofReal l ^ 2 := by
  have h3 : (0 : ℝ) < 3 ^ i := by positivity
  have h : ENNReal.ofReal l = 3 ^ i * ENNReal.ofReal (l / 3 ^ i) := by
    have e : (3 : ℝ≥0∞) ^ i = ENNReal.ofReal (3 ^ i) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [e, ← ENNReal.ofReal_mul h3.le, mul_div_cancel₀ _ h3.ne']
  have h9 : (9 : ℝ≥0∞) ^ i = (3 ^ i) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h, mul_pow, h9]

/-- The cells cover the square up to a null set. -/
lemma volume_diff_cells (hl : 0 < l) (i : ℕ) :
    volume (openSquare z l \ ⋃ k, cell z l i k) = 0 := by
  have hsub : (⋃ k, cell z l i k) ⊆ openSquare z l := iUnion_subset fun k => cell_subset hl k
  have h : volume (⋃ k, cell z l i k) = volume (openSquare z l) := by
    rw [measure_iUnion (fun k k' h => cell_disjoint hl h) fun k => measurableSet_cell k,
      tsum_fintype]
    have hc : ∀ k : Idx i, volume (cell z l i k) = ENNReal.ofReal (l / 3 ^ i) ^ 2 := fun k =>
      Hoelder.volume_openSquare _ _
    rw [Finset.sum_congr rfl fun k _ => hc k, Finset.sum_const, Finset.card_univ, card_idx,
      nsmul_eq_mul, Hoelder.volume_openSquare, Nat.cast_pow, Nat.cast_ofNat, nine_mul_volume_cell]
  rw [measure_sdiff hsub (MeasurableSet.iUnion fun k => measurableSet_cell k).nullMeasurableSet
    (by rw [h]; exact Spaces.volume_openSquare_ne_top z l), h, tsub_self]

lemma ae_mem_iUnion_cells (hl : 0 < l) (i : ℕ) :
    ∀ᵐ x ∂volume.restrict (openSquare z l), x ∈ ⋃ k, cell z l i k := by
  rw [ae_restrict_iff' (measurableSet_openSquare z l), ae_iff]
  refine measure_mono_null (fun x hx => ?_) (volume_diff_cells (z := z) hl i)
  rw [mem_ofPred_eq, Classical.not_imp] at hx
  exact hx

lemma restrict_eq_sum_cells (hl : 0 < l) (i : ℕ) :
    volume.restrict (openSquare z l) =
      Measure.sum fun k : Idx i => volume.restrict (cell z l i k) := by
  have h : (openSquare z l : Set Plane) =ᵐ[volume] ⋃ k, cell z l i k := by
    refine (ae_le_set.2 (volume_diff_cells hl i)).antisymm ?_
    exact LE.le.eventuallySubset (iUnion_subset fun k => cell_subset hl k)
  rw [Measure.restrict_congr_set h,
    Measure.restrict_iUnion (fun k k' h => cell_disjoint hl h) fun k => measurableSet_cell k]

lemma setLIntegral_eq_sum (hl : 0 < l) (i : ℕ) (f : Plane → ℝ≥0∞) :
    ∫⁻ x in openSquare z l, f x = ∑ k : Idx i, ∫⁻ x in cell z l i k, f x := by
  rw [restrict_eq_sum_cells hl i, lintegral_sum_measure, tsum_fintype]

lemma setIntegral_eq_sum [NormedSpace ℝ E] (hl : 0 < l) (i : ℕ) {f : Plane → E}
    (hf : IntegrableOn f (openSquare z l)) :
    ∫ x in openSquare z l, f x = ∑ k : Idx i, ∫ x in cell z l i k, f x := by
  unfold IntegrableOn at hf
  rw [restrict_eq_sum_cells hl i] at hf ⊢
  rw [integral_sum_measure hf, tsum_fintype]

/-! ### The normalized integrals -/

lemma lintegral_squareMeasure (z : Plane) (l : ℝ) (f : Plane → ℝ≥0∞) :
    ∫⁻ x, f x ∂squareMeasure z l =
      (ENNReal.ofReal l ^ 2)⁻¹ * ∫⁻ x in openSquare z l, f x := by
  rw [squareMeasure, lintegral_smul_measure, Hoelder.volume_openSquare, smul_eq_mul]

lemma integral_squareMeasure [NormedSpace ℝ E] (z : Plane) (hl : 0 < l) (f : Plane → E) :
    ∫ x, f x ∂squareMeasure z l = (l ^ 2)⁻¹ • ∫ x in openSquare z l, f x := by
  rw [squareMeasure, integral_smul_measure, Hoelder.volume_openSquare, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hl.le]

/-- The average over the square is the average of the averages over the cells. -/
lemma lintegral_eq_sum_cells (hl : 0 < l) (i : ℕ) (f : Plane → ℝ≥0∞) :
    ∫⁻ x, f x ∂squareMeasure z l = ((9 : ℝ≥0∞) ^ i)⁻¹ *
      ∑ k : Idx i, ∫⁻ x, f x ∂squareMeasure (subCentre z l (3 ^ i) k) (l / 3 ^ i) := by
  have h : (ENNReal.ofReal l ^ 2)⁻¹ =
      ((9 : ℝ≥0∞) ^ i)⁻¹ * (ENNReal.ofReal (l / 3 ^ i) ^ 2)⁻¹ := by
    rw [← nine_mul_volume_cell (l := l) i, ENNReal.mul_inv (Or.inl (by simp))
      (Or.inl (ENNReal.pow_ne_top (by simp)))]
  simp only [lintegral_squareMeasure]
  rw [setLIntegral_eq_sum hl i, h, mul_assoc, Finset.mul_sum (s := Finset.univ)
    (a := (ENNReal.ofReal (l / 3 ^ i) ^ 2)⁻¹)]
  rfl

/-! ### The averages -/

variable [NormedSpace ℝ E]

lemma cellMean_of_mem (hl : 0 < l) (G : Plane → E) {k : Idx i} {x : Plane}
    (hx : x ∈ cell z l i k) : cellMean z l i G x = ⨍ y in cell z l i k, G y := by
  rw [cellMean, Finset.sum_eq_single k]
  · rw [indicator_of_mem hx]
  · exact fun k' _ h => indicator_of_notMem
      (fun h' => Set.disjoint_left.1 (cell_disjoint hl h) h' hx) _
  · exact fun h => absurd (Finset.mem_univ k) h

lemma stronglyMeasurable_cellMean (z : Plane) (l : ℝ) (i : ℕ) (G : Plane → E) :
    StronglyMeasurable (cellMean z l i G) :=
  Finset.stronglyMeasurable_fun_sum _ fun k _ =>
    stronglyMeasurable_const.indicator (measurableSet_cell k)

lemma memLp_cellMean (z : Plane) (l : ℝ) (i : ℕ) (G : Plane → E) (p : ℝ≥0∞)
    (μ : Measure Plane) [IsFiniteMeasure μ] : MemLp (cellMean z l i G) p μ :=
  memLp_finsetSum _ fun k _ => (memLp_const _).indicator (measurableSet_cell k)

/-! ### Cells of cells -/

/-- The cell `r` of generation `i` inside the cell `K` of generation `m`. -/
@[expose] def comb (m i : ℕ) : Idx m × Idx i ≃ Idx (m + i) :=
  (Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ => Fin (3 ^ m)) (fun _ => Fin (3 ^ i))).symm.trans
    (Equiv.piCongrRight fun _ => finProdFinEquiv.trans (finCongr (pow_add 3 m i).symm))

lemma comb_val (m i : ℕ) (K : Idx m) (r : Idx i) (d : Fin 2) :
    (comb m i (K, r) d : ℕ) = (r d : ℕ) + 3 ^ i * (K d : ℕ) := rfl

lemma cell_comb (z : Plane) (l : ℝ) (m i : ℕ) (K : Idx m) (r : Idx i) :
    cell (subCentre z l (3 ^ m) K) (l / 3 ^ m) i r = cell z l (m + i) (comb m i (K, r)) := by
  unfold cell
  have hs : l / 3 ^ m / 3 ^ i = l / 3 ^ (m + i) := by rw [div_div, ← pow_add]
  congr 1
  ext d
  simp only [subCentre, comb_val]
  push_cast
  rw [pow_add]
  field_simp
  ring

lemma exists_cell_subset (hl : 0 < l) {j : ℕ} (hij : i ≤ j) (k : Idx j) :
    ∃ K : Idx i, cell z l j k ⊆ cell z l i K := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨⟨K, R⟩, rfl⟩ := (comb i r).surjective k
  refine ⟨K, ?_⟩
  rw [← cell_comb]
  exact cell_subset (side_pos hl i) R

/-- On a cell of generation `m`, its own averages of generation `i` are those of generation
`m + i` of the square. -/
lemma cellMean_sub_ae (hl : 0 < l) (m i : ℕ) (K : Idx m) (G : Plane → E) :
    cellMean (subCentre z l (3 ^ m) K) (l / 3 ^ m) i G
      =ᵐ[volume.restrict (openSquare (subCentre z l (3 ^ m) K) (l / 3 ^ m))]
        cellMean z l (m + i) G := by
  filter_upwards [ae_mem_iUnion_cells (z := subCentre z l (3 ^ m) K) (side_pos hl m) i] with x hx
  obtain ⟨r, hr⟩ := mem_iUnion.1 hx
  have hr' : x ∈ cell z l (m + i) (comb m i (K, r)) := cell_comb z l m i K r ▸ hr
  rw [cellMean_of_mem (side_pos hl m) G hr, cellMean_of_mem hl G hr', cell_comb]

/-- The only cell of generation `0` is the square. -/
lemma cell_zero (z : Plane) (l : ℝ) (k : Idx 0) : cell z l 0 k = openSquare z l := by
  unfold cell
  congr 1
  · ext d
    have h : (k d : ℕ) = 0 := by have := (k d).2; omega
    simp only [subCentre, WithLp.ofLp_toLp, h]
    push_cast
    ring
  · simp

lemma cellMean_zero_of_mem (hl : 0 < l) (G : Plane → E) {x : Plane} (hx : x ∈ openSquare z l) :
    cellMean z l 0 G x = ⨍ y in openSquare z l, G y := by
  have h : x ∈ cell z l 0 (fun _ => 0) := by rwa [cell_zero]
  rw [cellMean_of_mem hl G h, cell_zero]

end PlanarDrift.NormsGrid
