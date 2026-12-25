module

public import PlanarDrift.Proofs.Elliptic.Coarse.Subadditive
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The partition of a square `V` of side `l` into triadic subsquares of the squares of side `r`
of a cover, §§6.2–6.3: the maximal ones which are contained in `V`. Those of side `3^{-i} r` with
`i ≥ 1` lie within distance `3^{1-i} r` of the boundary of `V`, so their area is at most
`12 · 3^{-i} r l`. (The paper uses the boundaries of the rectangles `V ∩ I`; since a triadic
subsquare of `I` is contained in `I`, only the boundary of `V` counts, and the number of the squares
`I` which meet `V` is not needed.) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.CoarsePf

open NormsGrid

variable {z : Plane} {l r : ℝ} {I : Finset Plane}

/-- The maximal cells of generation `i` of the squares of the cover, inside the square. -/
def sel (z : Plane) (l r : ℝ) (I : Finset Plane) (i : ℕ) : Set (I × Idx i) :=
  {s | cell (s.1 : Plane) r i s.2 ⊆ openSquare z l ∧
    ∀ j < i, ∀ K' : Idx j, cell (s.1 : Plane) r i s.2 ⊆ cell (s.1 : Plane) r j K' →
      ¬ cell (s.1 : Plane) r j K' ⊆ openSquare z l}

/-- The indices of the partition. -/
abbrev WIdx (z : Plane) (l r : ℝ) (I : Finset Plane) : Type := Σ i : ℕ, sel z l r I i

/-- The square with a given index. -/
noncomputable def wcell (s : WIdx z l r I) : Set Plane := cell (s.2.1.1 : Plane) r s.1 s.2.1.2

lemma cell_sel_disjoint (hr : 0 < r) {y : Plane} {i j : ℕ} (hij : i < j) {K : Idx i} {K' : Idx j}
    (h : cell y r i K ⊆ openSquare z l)
    (h' : ∀ j' < j, ∀ L : Idx j', cell y r j K' ⊆ cell y r j' L →
      ¬ cell y r j' L ⊆ openSquare z l) :
    Disjoint (cell y r i K) (cell y r j K') := by
  obtain ⟨L, hL⟩ := exists_cell_subset (z := y) hr hij.le K'
  rcases eq_or_ne K L with rfl | hne
  · exact absurd h (h' i hij K hL)
  · exact (cell_disjoint hr hne).mono_right hL

lemma wcell_disjoint (hr : 0 < r)
    (hI : ∀ y ∈ I, ∀ y' ∈ I, y ≠ y' → Disjoint (openSquare y r) (openSquare y' r)) :
    Pairwise (Function.onFun Disjoint (wcell : WIdx z l r I → Set Plane)) := by
  rintro ⟨i, ⟨⟨y, K⟩, h1, h2⟩⟩ ⟨j, ⟨⟨y', K'⟩, h1', h2'⟩⟩ hne
  change Disjoint (cell (y : Plane) r i K) (cell (y' : Plane) r j K')
  rcases eq_or_ne y y' with rfl | hy
  · rcases lt_trichotomy i j with hij | rfl | hij
    · exact cell_sel_disjoint hr hij h1 h2'
    · refine cell_disjoint hr fun h => hne ?_
      subst h
      rfl
    · exact (cell_sel_disjoint hr hij h1' h2).symm
  · exact (hI y y.2 y' y'.2 fun h => hy (Subtype.ext h)).mono (cell_subset hr K)
      (cell_subset hr K')

/-- Two points of a cell. -/
lemma abs_sub_lt_of_mem_cell {y x w : Plane} {i : ℕ} {K : Idx i} (hx : x ∈ cell y r i K)
    (hw : w ∈ cell y r i K) (d : Fin 2) : |w d - x d| < r / 3 ^ i := by
  have h1 := abs_lt.1 (hx d)
  have h2 := abs_lt.1 (hw d)
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Small cells around a point of the square are contained in it. -/
lemma exists_cell_subset_square {x : Plane} (hx : x ∈ openSquare z l) (r : ℝ) :
    ∃ i : ℕ, ∀ (y : Plane) (K : Idx i), x ∈ cell y r i K → cell y r i K ⊆ openSquare z l := by
  set η := min (l / 2 - |x 0 - z 0|) (l / 2 - |x 1 - z 1|) with hη
  have hη0 : 0 < η := lt_min (sub_pos.2 (hx 0)) (sub_pos.2 (hx 1))
  have hd : ∀ d : Fin 2, η ≤ l / 2 - |x d - z d| := fun d => by
    fin_cases d <;> [exact min_le_left _ _; exact min_le_right _ _]
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (r / η) (by norm_num : (1 : ℝ) < 3)
  refine ⟨i, fun y K hK w hw d => ?_⟩
  have h1 := abs_sub_lt_of_mem_cell hK hw d
  have h2 : r / 3 ^ i < η := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη0] at hi
    linarith
  have h3 := abs_add_le (w d - x d) (x d - z d)
  rw [sub_add_sub_cancel] at h3
  linarith [hd d]

lemma volume_sdiff_wcell (hr : 0 < r)
    (hcov : volume (openSquare z l \ ⋃ y ∈ I, openSquare y r) = 0) :
    volume (openSquare z l \ ⋃ s : WIdx z l r I, wcell s) = 0 := by
  have hnull : volume ((openSquare z l \ ⋃ y ∈ I, openSquare y r) ∪
      ⋃ y : I, ⋃ i : ℕ, openSquare (y : Plane) r \ ⋃ K, cell (y : Plane) r i K) = 0 :=
    measure_union_null hcov (measure_iUnion_null fun y => measure_iUnion_null fun i =>
      volume_diff_cells hr i)
  refine measure_mono_null ?_ hnull
  rintro x ⟨hx, hx'⟩
  by_contra hc
  rw [mem_union, not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  have h1 : x ∈ ⋃ y ∈ I, openSquare y r := by_contra fun h => h1 ⟨hx, h⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 h1
  have h3 : ∀ i : ℕ, ∃ K : Idx i, x ∈ cell y r i K := fun i => by
    by_contra h
    refine h2 (mem_iUnion.2 ⟨⟨y, hy⟩, mem_iUnion.2 ⟨i, hxy, fun h' => h ?_⟩⟩)
    exact mem_iUnion.1 h'
  have hex : ∃ i : ℕ, ∃ K : Idx i, x ∈ cell y r i K ∧ cell y r i K ⊆ openSquare z l := by
    obtain ⟨i, hi⟩ := exists_cell_subset_square hx r
    obtain ⟨K, hK⟩ := h3 i
    exact ⟨i, K, hK, hi y K hK⟩
  classical
  obtain ⟨K, hK, hKV⟩ := Nat.find_spec hex
  refine hx' (mem_iUnion.2 ⟨⟨Nat.find hex, ⟨(⟨y, hy⟩, K), hKV, fun j hj K' hKK' hV => ?_⟩⟩, hK⟩)
  exact Nat.find_min hex hj ⟨K', hKK' hK, hV⟩

/-- The area of the squares of one generation, §6.2. -/
lemma tsum_volume_sel (hl : 0 < l) (hr : 0 < r)
    (hI : ∀ y ∈ I, ∀ y' ∈ I, y ≠ y' → Disjoint (openSquare y r) (openSquare y' r))
    {m : ℕ} (hm : r / l ≤ 3 ^ m) (i : ℕ) :
    ∑' s : sel z l r I i, volume (cell (s.1.1 : Plane) r i s.1.2) ≤
      ENNReal.ofReal (12 * 3 ^ m / 3 ^ i) * ENNReal.ofReal (l ^ 2) := by
  have hm' : ∀ s : sel z l r I i, MeasurableSet (cell (s.1.1 : Plane) r i s.1.2) := fun s =>
    measurableSet_cell _
  have hd : Pairwise (Function.onFun Disjoint
      fun s : sel z l r I i => cell (s.1.1 : Plane) r i s.1.2) := fun s s' hne =>
    wcell_disjoint hr hI (i := ⟨i, s⟩) (j := ⟨i, s'⟩) fun h => hne (by simpa using h)
  rw [← measure_iUnion hd hm']
  have hV : volume (openSquare z l) = ENNReal.ofReal (l ^ 2) := by
    rw [Hoelder.volume_openSquare, ENNReal.ofReal_pow hl.le]
  have hsub : (⋃ s : sel z l r I i, cell (s.1.1 : Plane) r i s.1.2) ⊆ openSquare z l :=
    iUnion_subset fun s => s.2.1
  have h3m : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine (measure_mono hsub).trans (hV.le.trans ?_)
    refine le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 ?_)
    rw [pow_zero, div_one]; linarith
  set u := r / 3 ^ i with hu
  have hu0 : 0 < u := by positivity
  have hul : u ≤ 3 ^ m / 3 ^ i * l := by
    rw [div_le_iff₀ hl] at hm
    rw [hu, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hm (by positivity)
  have hstrip : (⋃ s : sel z l r I i, cell (s.1.1 : Plane) r i s.1.2) ⊆
      openSquare z l \ openSquare z (l - 6 * u) := by
    refine fun x hx => ⟨hsub hx, fun hx' => ?_⟩
    obtain ⟨⟨⟨y, K⟩, h1, h2⟩, hxs⟩ := mem_iUnion.1 hx
    obtain ⟨L, hL⟩ := exists_cell_subset (z := (y : Plane)) hr (Nat.sub_le i 1) K
    refine h2 (i - 1) (by omega) L hL fun w hw d => ?_
    have h3 := abs_sub_lt_of_mem_cell (hL hxs) hw d
    have h4 : r / 3 ^ (i - 1) = 3 * u := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
      simp only [zero_add, Nat.add_sub_cancel, hu, pow_succ]
      field_simp
    have h5 := abs_add_le (w d - x d) (x d - z d)
    rw [sub_add_sub_cancel] at h5
    have h6 := hx' d
    linarith
  have harea : volume (openSquare z l \ openSquare z (l - 6 * u)) ≤
      ENNReal.ofReal (12 * u * l) := by
    rcases le_total (l - 6 * u) 0 with h0 | h0
    · refine (measure_mono sdiff_subset).trans (hV.le.trans (ENNReal.ofReal_le_ofReal ?_))
      nlinarith
    · have hsq : openSquare z (l - 6 * u) ⊆ openSquare z l := fun x hx d =>
        (hx d).trans_le (by linarith)
      rw [measure_sdiff hsq (measurableSet_openSquare _ _).nullMeasurableSet
        (Spaces.volume_openSquare_ne_top _ _), hV, Hoelder.volume_openSquare,
        ← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_sub _ (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_nonneg u]
  refine ((measure_mono hstrip).trans harea).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 12 * u * l ≤ 12 * (3 ^ m / 3 ^ i * l) * l := by gcongr
    _ = 12 * 3 ^ m / 3 ^ i * l ^ 2 := by ring

/-- There are no squares of the first generations if `r` is larger than `l`. -/
lemma sel_empty (hl : 0 < l) {i : ℕ} (hi : 3 ^ i < r / l) :
    IsEmpty (sel z l r I i) := by
  refine ⟨fun s => ?_⟩
  have h := measure_mono (μ := volume) s.2.1
  rw [cell, Hoelder.volume_openSquare, Hoelder.volume_openSquare,
    ENNReal.pow_le_pow_left_iff two_ne_zero,
    ENNReal.ofReal_le_ofReal_iff hl.le, div_le_iff₀ (by positivity)] at h
  rw [lt_div_iff₀ hl] at hi
  linarith

end PlanarDrift.CoarsePf
