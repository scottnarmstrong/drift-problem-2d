module

public import PlanarDrift.Proofs.Residual.LeadingB.Cell
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Bg.Prob.SeparatedIndep

/-! `u.CU.bernstein`, §11.4: the division of `ℤ²` into squares of `n²` points, the four classes
of squares, and the independence of the variables of one class by (P2). -/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace PlanarDrift.LeadingB

variable {S : Scales}

/-- The corner of the block with the index `k`. -/
@[expose] noncomputable def corner (S : Scales) (k : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i => (S.n : ℤ) * k i

/-- The index of the block which contains `z`. -/
@[expose] noncomputable def blockOf (S : Scales) (z : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i => z i / (S.n : ℤ)

lemma mem_block_corner {z k : Fin 2 → ℤ} : z ∈ S.block (corner S k) ↔
    ∀ i, (S.n : ℤ) * k i ≤ z i ∧ z i < S.n * k i + S.n := by
  simp only [Scales.block, corner, Fintype.mem_piFinset, Finset.mem_Ico]

lemma mem_block_iff (hn : 0 < S.n) {z k : Fin 2 → ℤ} :
    z ∈ S.block (corner S k) ↔ blockOf S z = k := by
  have hn' : (0 : ℤ) < S.n := by exact_mod_cast hn
  rw [mem_block_corner, funext_iff]
  refine forall_congr' fun i => ?_
  rw [blockOf, Int.ediv_eq_iff_of_pos hn']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma card_block (a : Fin 2 → ℤ) : ((S.block a).card : ℝ) = (S.n : ℝ) ^ 2 := by
  have : (S.block a).card = S.n ^ 2 := by
    rw [Scales.block, Fintype.card_piFinset, Fin.prod_univ_two]
    simp [sq]
  rw [this]; push_cast; rfl

/-- The sum over the plane as a sum over blocks. -/
lemma sum_blocks (hn : 0 < S.n) {s : Finset (Fin 2 → ℤ)} {f : (Fin 2 → ℤ) → ℝ}
    (hf : ∀ z ∉ s, f z = 0) :
    ∑ z ∈ s, f z = ∑ k ∈ s.image (blockOf S), ∑ z ∈ S.block (corner S k), f z := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := blockOf S) (t := s.image (blockOf S))
    fun z hz => Finset.mem_image_of_mem _ hz]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_subset (fun z hz => ?_) fun z hz hz' => ?_
  · exact (mem_block_iff hn).2 (Finset.mem_filter.1 hz).2
  · by_contra h
    exact hz' (Finset.mem_filter.2 ⟨by_contra fun h' => h (hf z h'), (mem_block_iff hn).1 hz⟩)

lemma image_subset_near (hn : 0 < S.n) (c : Plane) (ρ : ℝ) :
    (near c ρ).image (blockOf S) ⊆ near ((S.n : ℝ)⁻¹ • c) (ρ / S.n + 1) := by
  intro k hk
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hk
  have hn' : (0 : ℝ) < S.n := by exact_mod_cast hn
  refine mem_near.2 fun i => ?_
  have h1 := mem_near.1 hz i
  obtain ⟨h2, h3⟩ := mem_block_corner.1 ((mem_block_iff hn).2 (rfl : blockOf S z = _)) i
  have h2' : (S.n : ℝ) * (blockOf S z i : ℝ) ≤ z i := by exact_mod_cast h2
  have h3' : (z i : ℝ) < S.n * (blockOf S z i : ℝ) + S.n := by exact_mod_cast h3
  have h4 : |(S.n : ℝ) * (blockOf S z i : ℝ) - c i| ≤ ρ + S.n := by
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  have e : (blockOf S z i : ℝ) - ((S.n : ℝ)⁻¹ • c) i =
      (S.n : ℝ)⁻¹ * ((S.n : ℝ) * (blockOf S z i : ℝ) - c i) := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hn'), inv_mul_le_iff₀ hn']
  refine h4.trans_eq ?_
  field_simp

/-- The four classes. -/
@[expose] def colour (k : Fin 2 → ℤ) : Fin 2 → Bool := fun i => decide (k i % 2 = 0)

lemma card_colour : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by
  norm_num [Fintype.card_bool]

/-- The points of the plane which matter for a block. -/
@[expose] def blockSet (S : Scales) (k : Fin 2 → ℤ) : Set Plane :=
  ⋃ z ∈ S.block (corner S k), S.haloAt z

lemma isOpen_blockSet (k : Fin 2 → ℤ) : IsOpen (blockSet S k) :=
  isOpen_biUnion fun z _ => isOpen_haloAt z

lemma one_le_dist_blockSet (hr : 1 ≤ S.r₀) (hN : (S.N : ℝ) ≤ S.n) {k k' : Fin 2 → ℤ}
    (hne : k ≠ k') (hc : colour k = colour k') {y y' : Plane} (hy : y ∈ blockSet S k)
    (hy' : y' ∈ blockSet S k') : 1 ≤ dist y y' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hci : (k i % 2 = 0) ↔ (k' i % 2 = 0) := by
    simpa [colour] using congrFun hc i
  simp only [blockSet, mem_iUnion] at hy hy'
  obtain ⟨z, hz, hy⟩ := hy
  obtain ⟨z', hz', hy'⟩ := hy'
  have h1 := mem_block_corner.1 hz i
  have h2 := mem_block_corner.1 hz' i
  have a1 := hy i
  have a2 := hy' i
  simp only [PiLp.smul_apply, latticePoint, smul_eq_mul] at a1 a2
  have hgap : (S.n : ℤ) + 1 ≤ |z i - z' i| := by
    have hn0 : (0 : ℤ) ≤ S.n := Int.natCast_nonneg _
    rcases lt_or_gt_of_ne hi with h | h
    · have h3 : k i + 2 ≤ k' i := by omega
      have h4 : (S.n : ℤ) * (k i + 2) ≤ S.n * k' i := mul_le_mul_of_nonneg_left h3 hn0
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have h3 : k' i + 2 ≤ k i := by omega
      have h4 : (S.n : ℤ) * (k' i + 2) ≤ S.n * k i := mul_le_mul_of_nonneg_left h3 hn0
      exact le_trans (by linarith) (le_abs_self _)
  have hgap' : (S.n : ℝ) + 1 ≤ |(z i : ℝ) - z' i| := by exact_mod_cast hgap
  have hr0 : 0 < S.r₀ := by linarith
  have h5 : S.r₀ * |(z i : ℝ) - z' i| ≤ |y i - y' i| + S.N * S.r₀ := by
    rw [← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0]
    have e : S.r₀ * ((z i : ℝ) - z' i) =
        (y i - y' i) - (y i - S.r₀ * z i) + (y' i - S.r₀ * z' i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := abs_sub (y i - y' i) (y i - S.r₀ * z i)
    linarith
  have h6 : |y i - y' i| ≤ dist y y' := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (y - y') i
  have h7 : S.r₀ * ((S.n : ℝ) + 1) ≤ S.r₀ * |(z i : ℝ) - z' i| :=
    mul_le_mul_of_nonneg_left hgap' hr0.le
  have h8 : (S.N : ℝ) * S.r₀ ≤ S.n * S.r₀ := mul_le_mul_of_nonneg_right hN hr0.le
  linarith

/-- (P2) for the blocks of one class. -/
lemma iIndepFun_blocks (hμ : IsDriftLaw S.μ S.Q) (hr : 1 ≤ S.r₀) (hN : (S.N : ℝ) ≤ S.n)
    {X : (Fin 2 → ℤ) → Drift → ℝ} (hX : ∀ k, Measurable[Drift.sigma (blockSet S k)] (X k))
    (c : Fin 2 → Bool) :
    iIndepFun (fun k : {k : Fin 2 → ℤ // colour k = c} => X k) S.μ := by
  refine (Bg.SeparatedIndep.proof Drift {k : Fin 2 → ℤ // colour k = c} S.μ
    (fun U => Drift.sigma U)
    (fun U U' hU => Drift.sigma_mono U.isOpen.measurableSet U'.isOpen.measurableSet hU)
    (fun U U' hU => hμ.independent U U' U.isOpen U'.isOpen hU)
    (fun k => ⟨blockSet S k, isOpen_blockSet _⟩) ?_).2 (fun _ => ℝ) _ fun k => hX k
  intro k k' hne x hx y hy
  exact one_le_dist_blockSet hr hN (fun h => hne (Subtype.ext h)) (k.2.trans k'.2.symm) hx hy

end PlanarDrift.LeadingB
