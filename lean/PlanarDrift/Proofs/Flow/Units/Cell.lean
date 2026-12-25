module

public import PlanarDrift.Proofs.Bg.Mean.Cells
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import PlanarDrift.Proofs.Flow.Series.Weights

/-! Integrals of functions with the periods `ℤ²` over period cells, for `Flow.Units` and
`Flow.Observables` (§7.1, §7.4, §7.7): the half-open unit square, the open unit square
with centre `0` and a square of side `n` in units of `n` give the same integral. The functions need
not be measurable. -/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise
open PlanarDrift.FlowSeries (latticePoint_add)

namespace PlanarDrift.FlowUnits

/-! ### Cells around the points of the lattice -/

/-- The half-open unit square with centre `k ∈ ℤ²`. -/
def halfCell (k : Fin 2 → ℤ) : Set Plane := {x | ∀ i, ⌊x i + 1 / 2⌋ = k i}

theorem measurableSet_halfCell (k : Fin 2 → ℤ) : MeasurableSet (halfCell k) := by
  have h : halfCell k = ⋂ i : Fin 2, (fun x : Plane => ⌊x i + 1 / 2⌋) ⁻¹' {k i} := by
    ext x
    simp [halfCell]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  exact (Int.measurable_floor.comp (by fun_prop : Continuous fun x : Plane =>
    x i + 1 / 2).measurable) (measurableSet_singleton _)

theorem pairwise_disjoint_halfCell : Pairwise (Function.onFun Disjoint halfCell) := by
  intro k l hkl
  refine Set.disjoint_left.2 fun x hk hl => hkl (funext fun i => ?_)
  rw [← hk i, ← hl i]

theorem iUnion_halfCell : ⋃ k, halfCell k = univ :=
  eq_univ_of_forall fun x => mem_iUnion.2 ⟨fun i => ⌊x i + 1 / 2⌋, fun _ => rfl⟩

/-- The open square and the half-open square differ by a null set. -/
theorem openSquare_ae_eq (k : Fin 2 → ℤ) :
    (openSquare (latticePoint k) 1 : Set Plane) =ᵐ[volume] halfCell k := by
  have h1 : openSquare (latticePoint k) 1 = WithLp.ofLp ⁻¹'
      univ.pi fun i => Ioo ((k i : ℝ) - 1 / 2) (k i + 1 / 2) := by
    ext x
    simp only [openSquare, latticePoint, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ioo,
      abs_lt]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have h2 : halfCell k = WithLp.ofLp ⁻¹'
      univ.pi fun i => Ico ((k i : ℝ) - 1 / 2) (k i + 1 / 2) := by
    ext x
    simp only [halfCell, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ico, Int.floor_eq_iff]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [h1, h2]
  refine (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving.preimage_ae_eq ?_
  exact Measure.univ_pi_Ioo_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm

theorem latticePoint_zero : latticePoint 0 = 0 := by
  ext i
  simp [latticePoint]

/-! ### The group of the periods -/

/-- The group `ℤ²` of translations of the plane. -/
private noncomputable def latticeHom : (Fin 2 → ℤ) →+ Plane where
  toFun := latticePoint
  map_zero' := latticePoint_zero
  map_add' := latticePoint_add

private instance : Countable latticeHom.range :=
  (Set.countable_range latticeHom).to_subtype

private theorem isDomain_of_floor {s : Set Plane} (hs : NullMeasurableSet s volume) (t : ℝ)
    (h : ∀ x, x ∈ s ↔ ∀ i, ⌊x i + t⌋ = 0) : IsAddFundamentalDomain latticeHom.range s volume := by
  refine IsAddFundamentalDomain.mk' hs fun x => ?_
  have h0 (k : Fin 2 → ℤ) (i : Fin 2) :
      ⌊(latticePoint k + x) i + t⌋ = k i + ⌊x i + t⌋ := by
    have : (latticePoint k + x) i + t = (k i : ℤ) + (x i + t) := by
      simp [latticePoint, add_assoc]
    rw [this, Int.floor_intCast_add]
  refine ⟨⟨latticePoint fun i => -⌊x i + t⌋, ⟨_, rfl⟩⟩, ?_, ?_⟩
  · refine (h _).2 fun i => ?_
    exact (h0 _ i).trans (neg_add_cancel _)
  · rintro ⟨_, k, rfl⟩ hk
    refine Subtype.ext (congrArg latticePoint (funext fun i => ?_))
    have h1 := ((h0 k i).symm.trans ((h _).1 hk i))
    exact eq_neg_of_add_eq_zero_left h1

private theorem isDomain_unitCell :
    IsAddFundamentalDomain latticeHom.range unitCell volume := by
  refine isDomain_of_floor BgMean.measurableSet_unitCell.nullMeasurableSet 0 fun x => ?_
  refine forall_congr' fun i => ?_
  rw [add_zero, Int.floor_eq_iff]
  simp

private theorem isDomain_halfCell :
    IsAddFundamentalDomain latticeHom.range (halfCell 0) volume :=
  isDomain_of_floor (measurableSet_halfCell 0).nullMeasurableSet (1 / 2) fun _ => Iff.rfl

theorem openSquare_zero_ae_eq : (openSquare 0 1 : Set Plane) =ᵐ[volume] halfCell 0 := by
  have h := openSquare_ae_eq 0
  rwa [latticePoint_zero] at h

/-- The integral of a periodic function over the unit square with centre `0`. -/
theorem setIntegral_openSquare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Plane → E} (hg : ∀ k x, g (x + latticePoint k) = g x) :
    ∫ x in openSquare 0 1, g x = ∫ x in unitCell, g x := by
  rw [setIntegral_congr_set openSquare_zero_ae_eq]
  refine isDomain_halfCell.setIntegral_eq isDomain_unitCell ?_
  rintro ⟨_, k, rfl⟩ x
  exact (congrArg g (add_comm _ _)).trans (hg k x)

theorem setLIntegral_openSquare {g : Plane → ℝ≥0∞} (hg : ∀ k x, g (x + latticePoint k) = g x) :
    ∫⁻ x in openSquare 0 1, g x = ∫⁻ x in unitCell, g x := by
  rw [setLIntegral_congr openSquare_zero_ae_eq]
  refine isDomain_halfCell.setLIntegral_eq isDomain_unitCell g ?_
  rintro ⟨_, k, rfl⟩ x
  exact (congrArg g (add_comm _ _)).trans (hg k x)

/-! ### The cells of a square of side `n` -/

/-- The lattice points of the square `[0,n)²`. -/
private def cells (n : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Ico 0 (n : ℤ)

private theorem card_cells (n : ℕ) : (cells n).card = n ^ 2 := by
  simp [cells, Fintype.card_piFinset]

private theorem smul_mem_iff {n : ℕ} (hn : 0 < n) (x : Plane) :
    x ∈ unitCell ↔ (n : ℝ) • x ∈ ⋃ k ∈ cells n, BgMean.cellAt k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) • x ∈ ⋃ k ∈ cells n, BgMean.cellAt k ↔
      ∀ i, 0 ≤ ⌊(n : ℝ) * x i⌋ ∧ ⌊(n : ℝ) * x i⌋ < n := by
    simp only [mem_iUnion, BgMean.mem_cellAt, cells, Fintype.mem_piFinset, Finset.mem_Ico,
      exists_prop]
    constructor
    · rintro ⟨k, hk, h⟩ i
      have := hk i
      rwa [← h i] at this
    · exact fun h => ⟨_, h, fun _ => rfl⟩
  rw [h1]
  refine forall_congr' fun i => and_congr ?_ ?_
  · rw [Int.floor_nonneg, mul_nonneg_iff_of_pos_left hn']
  · rw [Int.floor_lt, Int.cast_natCast]
    exact (mul_lt_iff_lt_one_right hn').symm

private theorem smul_unitCell {n : ℕ} (hn : 0 < n) :
    (n : ℝ) • unitCell = ⋃ k ∈ cells n, BgMean.cellAt k := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ hn', smul_mem_iff hn, smul_inv_smul₀ hn']

/-- The integral of a periodic function over a square of side `n`, in units of `n`. -/
theorem setIntegral_smul {g : Plane → ℝ} (hg : ∀ k x, g (x + latticePoint k) = g x) {n : ℕ}
    (hn : 0 < n) : ∫ x in unitCell, g ((n : ℝ) • x) = ∫ x in unitCell, g x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Measure.setIntegral_comp_smul_of_pos volume g _ hn', smul_unitCell hn,
    finrank_euclideanSpace_fin, smul_eq_mul]
  have h0 (k : Fin 2 → ℤ) : ∫ x in BgMean.cellAt k, g x = ∫ x in unitCell, g x := by
    rw [BgMean.setIntegral_cellAt_eq]
    simp only [hg]
  have h1 (k : Fin 2 → ℤ) : IntegrableOn g (BgMean.cellAt k) ↔ IntegrableOn g unitCell := by
    have h := (measurePreserving_add_right volume (latticePoint k)).integrableOn_comp_preimage
      (MeasurableEquiv.addRight (latticePoint k)).measurableEmbedding (f := g)
      (s := BgMean.cellAt k)
    rw [BgMean.preimage_add_cellAt] at h
    rw [← h]
    exact integrableOn_congr_fun (fun x _ => hg k x) BgMean.measurableSet_unitCell
  by_cases hi : IntegrableOn g unitCell
  · rw [integral_biUnion_finset _ (fun k _ => BgMean.measurableSet_cellAt k)
      (BgMean.pairwise_disjoint_cellAt.set_pairwise _) fun k _ => (h1 k).2 hi]
    simp only [h0, Finset.sum_const, card_cells, nsmul_eq_mul]
    push_cast
    field_simp
  · have h2 : ¬IntegrableOn g (⋃ k ∈ cells n, BgMean.cellAt k) := fun h =>
      hi ((h1 0).1 ((integrableOn_finset_iUnion.1 h) 0 (by simp [cells, hn])))
    rw [integral_undef h2, integral_undef hi, mul_zero]

theorem setLIntegral_smul {g : Plane → ℝ≥0∞} (hg : ∀ k x, g (x + latticePoint k) = g x) {n : ℕ}
    (hn : 0 < n) : ∫⁻ x in unitCell, g ((n : ℝ) • x) = ∫⁻ x in unitCell, g x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : MeasurableEmbedding fun x : Plane => (n : ℝ) • x :=
    (Homeomorph.smulOfNeZero (n : ℝ) hn'.ne').measurableEmbedding
  have hp : (fun x : Plane => (n : ℝ) • x) ⁻¹' (⋃ k ∈ cells n, BgMean.cellAt k) = unitCell :=
    ext fun x => (smul_mem_iff hn x).symm
  have h0 (k : Fin 2 → ℤ) : ∫⁻ x in BgMean.cellAt k, g x = ∫⁻ x in unitCell, g x := by
    have h := (measurePreserving_add_right volume (latticePoint k)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight (latticePoint k)).measurableEmbedding g (BgMean.cellAt k)
    rw [BgMean.preimage_add_cellAt] at h
    rw [← h]
    simp only [hg]
  have h1 : ∫⁻ x in unitCell, g ((n : ℝ) • x) =
      ∫⁻ x in ⋃ k ∈ cells n, BgMean.cellAt k, g x
        ∂(volume.map fun x : Plane => (n : ℝ) • x) := by
    rw [he.restrict_map, he.lintegral_map, hp]
  rw [h1, Measure.map_addHaar_smul _ hn'.ne', finrank_euclideanSpace_fin, Measure.restrict_smul,
    lintegral_smul_measure, lintegral_biUnion_finset
      (BgMean.pairwise_disjoint_cellAt.set_pairwise _) fun k _ => BgMean.measurableSet_cellAt k]
  simp only [h0, Finset.sum_const, card_cells, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc]
  have h2 : ENNReal.ofReal |((n : ℝ) ^ 2)⁻¹| * ((n ^ 2 : ℕ) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [h2, one_mul]

end PlanarDrift.FlowUnits
