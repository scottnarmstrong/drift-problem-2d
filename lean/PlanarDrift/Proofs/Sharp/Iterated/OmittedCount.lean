module

public import PlanarDrift.Defs.SharpBlocks
public import PlanarDrift.Statements.Sharp.Main
public import PlanarDrift.Proofs.Residual.LeadingA.Block

/-! For `Sharp.Omitted`, §13.2: the points omitted in the blocks which meet the disk `B_ρ`. If
`h n ≤ 1` there are at most `C h⁻² N / n` of them, and `S_r(φ) - S_r'` is the sum over them. -/

public section

open MeasureTheory Set

namespace PlanarDrift.Omitted

open LeadingLocal

variable {S : Scales}

/-- The block with the index `k`. -/
@[expose] noncomputable def full (S : Scales) (k : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  cube S.n fun i => S.n * k i

/-- The omitted points of the blocks which meet the disk `B_ρ`. -/
@[expose] noncomputable def omitted (S : Scales) (ρ : ℝ) : Finset (Fin 2 → ℤ) :=
  (S.blocks ρ).biUnion fun k => full S k \ S.innerBlock k

lemma innerBlock_subset (k : Fin 2 → ℤ) : S.innerBlock k ⊆ full S k := by
  intro z hz
  simp only [Scales.innerBlock, full, cube, Fintype.mem_piFinset, Finset.mem_Ico] at hz ⊢
  intro i
  have := hz i
  lia

lemma card_omitted_block (k : Fin 2 → ℤ) :
    ((full S k \ S.innerBlock k).card : ℝ) ≤ 4 * S.n * S.N := by
  have h1 := Finset.card_sdiff_add_card_eq_card (innerBlock_subset (S := S) k)
  have h2 : (S.innerBlock k).card = (S.n - 2 * S.N) ^ 2 := by
    rw [Scales.innerBlock, Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Ico, Int.card_Ico, sq]
    congr 1 <;> lia
  rw [full, card_cube, h2] at h1
  have h3 : (((S.n - 2 * S.N : ℕ) : ℝ)) ≥ S.n - 2 * S.N := by
    have : S.n ≤ (S.n - 2 * S.N) + 2 * S.N := by lia
    have : (S.n : ℝ) ≤ ((S.n - 2 * S.N : ℕ) : ℝ) + 2 * S.N := by exact_mod_cast this
    linarith
  have h4 : ((full S k \ S.innerBlock k).card : ℝ) + ((S.n - 2 * S.N : ℕ) : ℝ) ^ 2 =
      (S.n : ℝ) ^ 2 := by exact_mod_cast h1
  have h5 : (0 : ℝ) ≤ S.n := by positivity
  have h6 : (0 : ℝ) ≤ ((S.n - 2 * S.N : ℕ) : ℝ) := by positivity
  nlinarith [sq_nonneg ((S.n : ℝ) - ((S.n - 2 * S.N : ℕ) : ℝ))]

lemma disjoint_full {k l : Fin 2 → ℤ} (h : k ≠ l) : Disjoint (full S k) (full S l) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  refine h (funext fun i => ?_)
  simp only [full, cube, Fintype.mem_piFinset, Finset.mem_Ico] at hz hz'
  have h1 := hz i
  have h2 := hz' i
  have hn : (0 : ℤ) < S.n := by lia
  have h3 : S.n * k i < S.n * (l i + 1) := by linarith
  have h4 : S.n * l i < S.n * (k i + 1) := by linarith
  have h5 := lt_of_mul_lt_mul_left h3 hn.le
  have h6 := lt_of_mul_lt_mul_left h4 hn.le
  lia

/-- The number of the omitted points, §13.2. -/
lemma card_omitted {ρ : ℝ} (hh : 0 < S.h) (hn : 0 < S.n) (h1 : S.h * S.n ≤ 1) :
    ((omitted S ρ).card : ℝ) ≤ (2 * |ρ| + 5) ^ 2 * 4 * S.N / (S.h ^ 2 * S.n) := by
  have hn' : (0 : ℝ) < S.n := by exact_mod_cast hn
  have ht : 0 < S.h * S.n := by positivity
  have h2 : ((omitted S ρ).card : ℝ) ≤ (S.blocks ρ).card * (4 * S.n * S.N) := by
    calc ((omitted S ρ).card : ℝ) ≤ ∑ k ∈ S.blocks ρ, ((full S k \ S.innerBlock k).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ _ := by
          rw [← nsmul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ fun k _ => card_omitted_block k
  have h3 : ((S.blocks ρ).card : ℝ) = (2 * ⌈ρ / (S.h * S.n)⌉₊ + 3) ^ 2 := by
    have : (S.blocks ρ).card = (2 * ⌈ρ / (S.h * S.n)⌉₊ + 3) ^ 2 := by
      rw [Scales.blocks, Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Icc, sq]
      congr 1 <;> lia
    rw [this]
    push_cast
    rfl
  have h4 : (⌈ρ / (S.h * S.n)⌉₊ : ℝ) ≤ |ρ| / (S.h * S.n) + 1 :=
    (Nat.cast_le.2 (Nat.ceil_mono (by gcongr; exact le_abs_self ρ))).trans
      (Nat.ceil_lt_add_one (by positivity)).le
  have h5 : 2 * (⌈ρ / (S.h * S.n)⌉₊ : ℝ) + 3 ≤ (2 * |ρ| + 5) / (S.h * S.n) := by
    have h6 : 1 ≤ 1 / (S.h * S.n) := (one_le_div ht).2 h1
    have e : (2 * |ρ| + 5) / (S.h * S.n) =
      2 * (|ρ| / (S.h * S.n)) + 5 * (1 / (S.h * S.n)) := by ring
    rw [e]
    linarith
  rw [h3] at h2
  refine h2.trans ?_
  calc _ ≤ ((2 * |ρ| + 5) / (S.h * S.n)) ^ 2 * (4 * S.n * S.N) := by gcongr
    _ = _ := by field_simp

/-- The blocks contain the support. -/
lemma mem_full {ρ : ℝ} (hh : 0 < S.h) (hn : 0 < S.n) {z : Fin 2 → ℤ}
    (hz : ‖S.h • latticePoint z‖ < ρ) : z ∈ (S.blocks ρ).biUnion (full S) := by
  have hn' : (0 : ℝ) < S.n := by exact_mod_cast hn
  have hnz : (0 : ℤ) < S.n := by exact_mod_cast hn
  refine Finset.mem_biUnion.2 ⟨fun i => z i / S.n, ?_, ?_⟩
  · simp only [Scales.blocks, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h1 : |S.h * (z i : ℝ)| < ρ := by
      refine lt_of_le_of_lt ?_ hz
      simpa [latticePoint] using PiLp.norm_apply_le (S.h • latticePoint z) i
    rw [abs_mul, abs_of_pos hh] at h1
    have h2 : |(z i : ℝ)| < S.n * ⌈ρ / (S.h * S.n)⌉₊ := by
      have h3 := Nat.le_ceil (ρ / (S.h * S.n))
      rw [div_le_iff₀ (by positivity)] at h3
      refine lt_of_mul_lt_mul_left (h1.trans_le (h3.trans_eq ?_)) hh.le
      ring
    have h4 : |z i| < S.n * ⌈ρ / (S.h * S.n)⌉₊ := by exact_mod_cast h2
    generalize ((⌈ρ / (S.h * S.n)⌉₊ : ℕ) : ℤ) = c at h4 ⊢
    obtain ⟨h5, h6⟩ := abs_lt.1 h4
    constructor
    · refine (Int.le_ediv_iff_mul_le hnz).2 ?_
      nlinarith
    · refine (Int.ediv_lt_of_lt_mul hnz ?_).le
      nlinarith
  · simp only [full, cube, Fintype.mem_piFinset, Finset.mem_Ico]
    intro i
    have h1 := Int.emod_add_mul_ediv (z i) S.n
    have h2 := Int.emod_nonneg (z i) hnz.ne'
    have h3 := Int.emod_lt_of_pos (z i) hnz
    constructor <;> linarith

section Sums

variable {ω φ : Plane → ℝ} {ρ : ℝ}

/-- One term of the sum `S_r(φ)`, without the expectation. -/
@[expose] noncomputable def term (S : Scales) (ω φ : Plane → ℝ) (z : Fin 2 → ℤ) (b : Drift) : ℝ :=
  S.h * φ (S.h • latticePoint z) * S.localCell ω (EuclideanSpace.single 0 1) z b

lemma term_sub (z : Fin 2 → ℤ) (b : Drift) :
    term S ω φ z b - ∫ d, term S ω φ z d ∂S.μ =
      S.h * (φ (S.h • latticePoint z) * S.centeredCell ω z b) := by
  simp only [term, Scales.centeredCell]
  rw [integral_const_mul]
  ring

lemma testSum_eq (hh : 0 < S.h) (hn : 0 < S.n) (hρ : tsupport φ ⊆ Metric.ball 0 ρ) (b : Drift) :
    S.testSum ω φ b = ∑ k ∈ S.blocks ρ, ∑ z ∈ full S k,
      (term S ω φ z b - ∫ d, term S ω φ z d ∂S.μ) := by
  rw [← Finset.sum_biUnion fun k _ l _ h => disjoint_full h, Scales.testSum,
    finsum_eq_sum_of_support_subset (s := (S.blocks ρ).biUnion (full S)), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun z _ => (term_sub z b).symm
  · intro z hz
    have h1 : φ (S.h • latticePoint z) ≠ 0 := left_ne_zero_of_mul hz
    have h2 := hρ (subset_tsupport φ h1)
    exact Finset.mem_coe.2 (mem_full hh hn (by simpa using h2))

lemma mainSum_eq (b : Drift) :
    S.mainSum ω φ ρ b = ∑ k ∈ S.blocks ρ, ∑ z ∈ S.innerBlock k,
      (term S ω φ z b - ∫ d, term S ω φ z d ∂S.μ) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Scales.blockPart, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => (term_sub z b).symm

/-- The omitted part of `S_r(φ)`. -/
lemma testSum_sub_mainSum (hh : 0 < S.h) (hn : 0 < S.n) (hρ : tsupport φ ⊆ Metric.ball 0 ρ)
    (b : Drift) : S.testSum ω φ b - S.mainSum ω φ ρ b =
      ∑ z ∈ omitted S ρ, (term S ω φ z b - ∫ d, term S ω φ z d ∂S.μ) := by
  rw [testSum_eq hh hn hρ, mainSum_eq, ← Finset.sum_sub_distrib, omitted,
    Finset.sum_biUnion fun k _ l _ h =>
      (disjoint_full h).mono Finset.sdiff_subset Finset.sdiff_subset]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sdiff (innerBlock_subset k), add_sub_cancel_right]

end Sums

end PlanarDrift.Omitted
