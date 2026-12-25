module

public import PlanarDrift.Statements.Bg.Triadic
public import PlanarDrift.Proofs.Bg.Triadic.Partition
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Bg.Cells.Stmt` (`b.triadic`, §6.3): the subsquares of a square are disjoint, lie in the
square and cover it up to a null set, and the cells of a cell are cells. -/

public section

open MeasureTheory Set

namespace PlanarDrift.Triadic

variable {z : Plane} {l : ℝ}

lemma preimage_subSquare (z : Plane) (l : ℝ) (N : ℕ) (k : Fin 2 → Fin N) :
    pt ⁻¹' openSquare (subCentre z l N k) (l / N) =
      box (z 0 - l / 2 + l / N * (k 0 : ℕ)) (z 1 - l / 2 + l / N * (k 1 : ℕ)) (l / N) := by
  have key : ∀ i : Fin 2, subCentre z l N k i - l / N / 2 =
      z i - l / 2 + l / N * ((k i : ℕ) : ℝ) := by
    intro i
    simp only [subCentre]
    ring
  rw [preimage_openSquare, key 0, key 1]

lemma pairwise_disjoint_subSquare (z : Plane) (hl : 0 ≤ l) (N : ℕ) :
    Pairwise fun k k' : Fin 2 → Fin N =>
      Disjoint (openSquare (subCentre z l N k) (l / N))
        (openSquare (subCentre z l N k') (l / N)) := by
  intro k k' hk
  have hh : 0 ≤ l / N := by positivity
  have hne : k 0 ≠ k' 0 ∨ k 1 ≠ k' 1 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hk (funext fun i => by fin_cases i <;> [exact hc.1; exact hc.2])
  have hbox : Disjoint (pt ⁻¹' openSquare (subCentre z l N k) (l / N))
      (pt ⁻¹' openSquare (subCentre z l N k') (l / N)) := by
    rw [preimage_subSquare, preimage_subSquare]
    rcases hne with h | h
    · exact Disjoint.set_prod_left (disjoint_Ioo_mul hh (Fin.val_injective.ne h)) _ _
    · exact Disjoint.set_prod_right (disjoint_Ioo_mul hh (Fin.val_injective.ne h)) _ _
  refine Set.disjoint_left.2 fun x hx hy => ?_
  have h1 : (x 0, x 1) ∈ pt ⁻¹' openSquare (subCentre z l N k) (l / N) := by
    rwa [mem_preimage, pt_coords]
  have h2 : (x 0, x 1) ∈ pt ⁻¹' openSquare (subCentre z l N k') (l / N) := by
    rwa [mem_preimage, pt_coords]
  exact hbox.ne_of_mem h1 h2 rfl

lemma subSquare_subset (z : Plane) (hl : 0 ≤ l) {N : ℕ} (k : Fin 2 → Fin N) :
    openSquare (subCentre z l N k) (l / N) ⊆ openSquare z l := by
  intro x hx i
  have hN : (0 : ℝ) < N := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (k i).2
  have h1 : ((k i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (k i).2
  have hh : 0 ≤ l / N := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hh
  rw [div_mul_cancel₀ l hN.ne'] at h2
  have h3 : 0 ≤ l / N * ((k i : ℕ) : ℝ) := by positivity
  have h4 := abs_lt.1 (hx i)
  simp only [subCentre] at h4
  rw [abs_lt]
  constructor <;> linarith [h4.1, h4.2]

lemma volume_subSquares_compl (z : Plane) (hl : 0 < l) {N : ℕ} (hN : 0 < N) :
    volume (openSquare z l \ ⋃ k : Fin 2 → Fin N, openSquare (subCentre z l N k) (l / N)) = 0 := by
  set U := ⋃ k : Fin 2 → Fin N, openSquare (subCentre z l N k) (l / N) with hU
  have hsub : U ⊆ openSquare z l := iUnion_subset fun k => subSquare_subset z hl.le k
  have hm : MeasurableSet U :=
    MeasurableSet.iUnion fun k => (Norms.isOpen_openSquare _ _).measurableSet
  have hvol : volume U = volume (openSquare z l) := by
    rw [hU, measure_iUnion (pairwise_disjoint_subSquare z hl.le N)
      fun k => (Norms.isOpen_openSquare _ _).measurableSet, tsum_fintype]
    simp only [volume_openSquare, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have e : ENNReal.ofReal l = (N : ENNReal) * ENNReal.ofReal (l / N) := by
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hN'.le, mul_div_cancel₀ l hN'.ne']
    rw [e, Nat.cast_pow]
    ring
  have hfin : volume U ≠ ⊤ := by
    rw [hvol, volume_openSquare]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  rw [measure_sdiff hsub hm.nullMeasurableSet hfin, hvol, tsub_self]

/-- The cell of generation `j` of the cell `K` of generation `i` is a cell of generation `i + j`. -/
lemma cell_cell (z : Plane) (l : ℝ) (i j : ℕ) (K : Idx i) (K' : Idx j) :
    cell (subCentre z l (3 ^ i) K) (l / 3 ^ i) j K' = cell z l (i + j) (comb i j (K, K')) := by
  have hs : l / 3 ^ i / 3 ^ j = l / 3 ^ (i + j) := by rw [div_div, ← pow_add]
  have hc : subCentre (subCentre z l (3 ^ i) K) (l / 3 ^ i) (3 ^ j) K' =
      subCentre z l (3 ^ (i + j)) (comb i j (K, K')) := by
    ext d
    simp only [subCentre, comb_val]
    push_cast
    rw [pow_add]
    field_simp
    ring
  unfold cell
  rw [hc, hs]

end PlanarDrift.Triadic

namespace PlanarDrift

open Triadic

/-- `b.triadic`, the partitions (§6.3). -/
theorem Bg.Cells.proof : Bg.Cells.Stmt := by
  intro z l hl
  refine ⟨fun N hN => ⟨pairwise_disjoint_subSquare z hl.le N, fun k => ?_,
    volume_subSquares_compl z hl hN⟩, fun i j => ⟨fun K K' => ?_, fun K'' => ?_⟩⟩
  · exact ⟨subSquare_subset z hl.le k, Hoelder.volume_real_openSquare _ (by positivity)⟩
  · exact ⟨_, cell_cell z l i j K K'⟩
  · obtain ⟨⟨K, K'⟩, rfl⟩ := (comb i j).surjective K''
    exact ⟨K, K', cell_cell z l i j K K'⟩

end PlanarDrift

end
