module

public import PlanarDrift.Proofs.Bg.Triadic.Cells
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The averages `G ↦ G_i` of `b.triadic` (§6.3) for fields with values in a Hilbert space:
their values, the integrals over the square, self-adjointness and nesting. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.Triadic

variable {z : Plane} {l : ℝ} {i j d : ℕ}

lemma measurableSet_cell (k : Idx i) : MeasurableSet (cell z l i k) :=
  (Norms.isOpen_openSquare _ _).measurableSet

lemma pairwise_disjoint_cell (hl : 0 ≤ l) : Pairwise (Function.onFun Disjoint (cell z l i)) := by
  intro k k' hk
  simpa only [Function.onFun, cell, Nat.cast_pow, Nat.cast_ofNat] using
    pairwise_disjoint_subSquare z hl (3 ^ i) hk

lemma cell_subset (hl : 0 ≤ l) (k : Idx i) : cell z l i k ⊆ openSquare z l := by
  simpa only [cell, Nat.cast_pow, Nat.cast_ofNat] using subSquare_subset z hl k

lemma measureReal_cell (hl : 0 ≤ l) (k : Idx i) :
    volume.real (cell z l i k) = (l / 3 ^ i) ^ 2 :=
  Hoelder.volume_real_openSquare _ (by positivity)

lemma volume_cell_ne_top (k : Idx i) : volume (cell z l i k) ≠ ⊤ := by
  rw [cell, volume_openSquare]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma volume_cell_ne_zero (hl : 0 < l) (k : Idx i) : volume (cell z l i k) ≠ 0 := by
  have h : 0 < l / 3 ^ i := by positivity
  rw [cell, volume_openSquare]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 h).ne' (ENNReal.ofReal_pos.2 h).ne'

lemma ae_eq_iUnion_cell (z : Plane) (hl : 0 < l) (i : ℕ) :
    (⋃ k, cell z l i k : Set Plane) =ᵐ[volume] openSquare z l := by
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.2 (iUnion_subset fun k => cell_subset hl.le k), measure_empty]
  · have h3 : (0 : ℕ) < 3 ^ i := by positivity
    have h := volume_subSquares_compl z hl h3
    have e : ((3 ^ i : ℕ) : ℝ) = 3 ^ i := by push_cast; ring
    rw [e] at h
    exact h

lemma ae_mem_iUnion_cell (z : Plane) (hl : 0 < l) (i : ℕ) :
    ∀ᵐ x, x ∈ openSquare z l → x ∈ ⋃ k, cell z l i k :=
  (ae_eq_iUnion_cell z hl i).mem_iff.mono fun _ h => h.2

section Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Plane → E}

lemma cellMean_of_mem (hl : 0 ≤ l) (G : Plane → E) {k : Idx i} {x : Plane} (hx : x ∈ cell z l i k) :
    cellMean z l i G x = ⨍ y in cell z l i k, G y := by
  rw [cellMean, Finset.sum_eq_single k]
  · rw [indicator_of_mem hx]
  · intro k' _ hk
    exact indicator_of_notMem (fun h => (pairwise_disjoint_cell hl hk).le_bot ⟨h, hx⟩) _
  · exact fun h => absurd (Finset.mem_univ k) h

lemma cellMean_of_notMem (G : Plane → E) {x : Plane} (hx : ∀ k, x ∉ cell z l i k) :
    cellMean z l i G x = 0 :=
  Finset.sum_eq_zero fun k _ => indicator_of_notMem (hx k) _

lemma memLp_cellMean (z : Plane) (l : ℝ) (i : ℕ) (G : Plane → E) (μ : Measure Plane)
    [IsFiniteMeasure μ] (q : ℝ≥0∞) : MemLp (cellMean z l i G) q μ :=
  memLp_finsetSum _ fun k _ => (memLp_const _).indicator (measurableSet_cell k)

lemma setIntegral_eq_sum_cells {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hl : 0 < l)
    (i : ℕ) {f : Plane → F} (hf : IntegrableOn f (openSquare z l)) :
    ∫ x in openSquare z l, f x = ∑ k : Idx i, ∫ x in cell z l i k, f x := by
  rw [← setIntegral_congr_set (ae_eq_iUnion_cell z hl i),
    integral_iUnion_fintype (fun k => measurableSet_cell k) (pairwise_disjoint_cell hl.le)
      fun k => hf.mono_set (cell_subset hl.le k)]

variable [CompleteSpace E]

lemma setIntegral_cellMean_cell (hl : 0 < l) (G : Plane → E) (k : Idx i) :
    ∫ x in cell z l i k, cellMean z l i G x = ∫ x in cell z l i k, G x := by
  rw [setIntegral_congr_fun (measurableSet_cell k)
    (g := fun _ => ⨍ y in cell z l i k, G y) (fun x hx => cellMean_of_mem hl.le G hx),
    setIntegral_const, measure_smul_setAverage _ (volume_cell_ne_top k)]

lemma setIntegral_cellMean (hl : 0 < l) (i : ℕ) (hG : IntegrableOn G (openSquare z l)) :
    ∫ x in openSquare z l, cellMean z l i G x = ∫ x in openSquare z l, G x := by
  rw [setIntegral_eq_sum_cells hl i ((memLp_cellMean z l i G _ 1).integrable le_rfl),
    setIntegral_eq_sum_cells hl i hG]
  exact Finset.sum_congr rfl fun k _ => setIntegral_cellMean_cell hl G k

omit [CompleteSpace E] in
/-- In a cell of generation `i`, the averages of generation `i + d` are those of the cell. -/
lemma cellMean_add_eqOn (hl : 0 < l) (G : Plane → E) (K : Idx i) (d : ℕ) {x : Plane}
    (hx : x ∈ cell z l i K) :
    cellMean z l (i + d) G x = cellMean (subCentre z l (3 ^ i) K) (l / 3 ^ i) d G x := by
  have hs : 0 < l / 3 ^ i := by positivity
  by_cases h : ∃ r, x ∈ cell (subCentre z l (3 ^ i) K) (l / 3 ^ i) d r
  · obtain ⟨r, hr⟩ := h
    rw [cellMean_of_mem hs.le G hr]
    rw [cell_cell] at hr ⊢
    exact cellMean_of_mem hl.le G hr
  · rw [not_exists] at h
    rw [cellMean_of_notMem G h]
    refine cellMean_of_notMem G fun k'' hk => ?_
    obtain ⟨⟨K', r⟩, rfl⟩ := (comb i d).surjective k''
    rw [← cell_cell] at hk
    have hK' : x ∈ cell z l i K' := cell_subset (i := d) hs.le (z := subCentre z l (3 ^ i) K') r hk
    have e : K' = K := by
      by_contra hne
      exact (pairwise_disjoint_cell hl.le hne).le_bot ⟨hK', hx⟩
    subst e
    exact h r hk

lemma cellMean_cellMean_coarse (hl : 0 < l) (hij : i ≤ j) (hG : IntegrableOn G (openSquare z l)) :
    cellMean z l i (cellMean z l j G) = cellMean z l i G := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  funext x
  refine Finset.sum_congr rfl fun K _ => ?_
  have e : ⨍ y in cell z l i K, cellMean z l (i + d) G y = ⨍ y in cell z l i K, G y := by
    rw [setAverage_eq, setAverage_eq, setIntegral_congr_fun (measurableSet_cell K)
      (fun y hy => cellMean_add_eqOn hl G K d hy)]
    congr 1
    exact setIntegral_cellMean (by positivity) d (hG.mono_set (cell_subset hl.le K))
  rw [e]

lemma cellMean_cellMean_fine (hl : 0 < l) (hij : i ≤ j) (G : Plane → E) :
    cellMean z l j (cellMean z l i G) =ᵐ[volume] cellMean z l i G := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  filter_upwards [ae_mem_iUnion_cell z hl (i + d)] with x hx
  by_cases h : ∃ k, x ∈ cell z l (i + d) k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨⟨K, r⟩, rfl⟩ := (comb i d).surjective k
    have hsub : cell z l (i + d) (comb i d (K, r)) ⊆ cell z l i K := by
      rw [← cell_cell]
      exact cell_subset (by positivity) r
    have hconst : ∀ y ∈ cell z l (i + d) (comb i d (K, r)),
        cellMean z l i G y = ⨍ w in cell z l i K, G w :=
      fun y hy => cellMean_of_mem hl.le G (hsub hy)
    rw [cellMean_of_mem hl.le _ hk, hconst x hk,
      setAverage_congr_fun (measurableSet_cell _) (Eventually.of_forall hconst),
      setAverage_const (volume_cell_ne_zero hl _) (volume_cell_ne_top _)]
  · rw [not_exists] at h
    have hxU : x ∉ openSquare z l := fun hc => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hx hc)
      exact h k hk
    rw [cellMean_of_notMem _ h,
      cellMean_of_notMem G fun k hk => hxU (cell_subset hl.le k hk)]

end Average

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma integrable_inner_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => ⟪f x, g x⟫) μ := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner (𝕜 := ℝ) hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  exact norm_inner_le_norm (𝕜 := ℝ) (f x) (g x)

variable [CompleteSpace E] {G H : Plane → E}

lemma setIntegral_inner_cellMean (hl : 0 < l) (i : ℕ) (G : Plane → E)
    (hH : MemLp H 2 (volume.restrict (openSquare z l))) :
    ∫ x in openSquare z l, ⟪cellMean z l i G x, H x⟫ =
      ∑ k : Idx i, (l / 3 ^ i) ^ 2 *
        ⟪⨍ y in cell z l i k, G y, ⨍ y in cell z l i k, H y⟫ := by
  have hi : IntegrableOn (fun x => ⟪cellMean z l i G x, H x⟫) (openSquare z l) :=
    integrable_inner_of_memLp (memLp_cellMean z l i G _ 2) hH
  rw [setIntegral_eq_sum_cells hl i hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hHk : IntegrableOn H (cell z l i k) :=
    IntegrableOn.mono_set (hH.integrable (by norm_num)) (cell_subset hl.le k)
  rw [setIntegral_congr_fun (measurableSet_cell k)
    (g := fun x => ⟪⨍ y in cell z l i k, G y, H x⟫)
    (fun x hx => by dsimp only; rw [cellMean_of_mem hl.le G hx]),
    integral_inner hHk, ← measure_smul_setAverage H (volume_cell_ne_top k),
    real_inner_smul_right, measureReal_cell hl.le]

lemma setIntegral_inner_cellMean_comm (hl : 0 < l) (i : ℕ)
    (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hH : MemLp H 2 (volume.restrict (openSquare z l))) :
    ∫ x in openSquare z l, ⟪cellMean z l i G x, H x⟫ =
      ∫ x in openSquare z l, ⟪G x, cellMean z l i H x⟫ := by
  have e : ∫ x in openSquare z l, ⟪G x, cellMean z l i H x⟫ =
      ∫ x in openSquare z l, ⟪cellMean z l i H x, G x⟫ :=
    integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
  rw [e, setIntegral_inner_cellMean hl i G hH, setIntegral_inner_cellMean hl i H hG]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]

end Inner

end PlanarDrift.Triadic

end
