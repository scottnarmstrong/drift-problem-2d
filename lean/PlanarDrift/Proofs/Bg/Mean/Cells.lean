module

public import PlanarDrift.Defs.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Period cells of the lattice `ℤ²`, for node `b.stationary.mean` (§12.4): the plane
is the disjoint union of the translates of the unit cell, the integral of a periodic function over
finitely many cells is their number times the integral over one cell, and a square is squeezed
between two unions of cells. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.BgMean

/-- The translate of the unit cell by a lattice point. -/
def cellAt (k : Fin 2 → ℤ) : Set Plane := (fun x => x - latticePoint k) ⁻¹' unitCell

theorem mem_cellAt {x : Plane} {k : Fin 2 → ℤ} : x ∈ cellAt k ↔ ∀ i, ⌊x i⌋ = k i := by
  have h : ∀ i, (x - latticePoint k) i = x i - (k i : ℝ) := fun i => by
    simp [latticePoint]
  refine forall_congr' fun i => ?_
  rw [h i, Int.floor_eq_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem preimage_add_cellAt (k : Fin 2 → ℤ) :
    (fun x => x + latticePoint k) ⁻¹' cellAt k = unitCell := by
  ext x
  simp [cellAt]

theorem locallyIntegrable_norm {E : Type*} [NormedAddCommGroup E] {m : Plane → E}
    (hm : LocallyIntegrable m volume) : LocallyIntegrable (fun x => ‖m x‖) volume := fun x =>
  let ⟨s, hs, h⟩ := hm x
  ⟨s, hs, h.norm⟩

theorem measurableSet_unitCell : MeasurableSet unitCell := by
  have h : unitCell = ⋂ i : Fin 2, (fun x : Plane => x i) ⁻¹' Ico 0 1 := by
    ext x
    simp [unitCell]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (by fun_prop : Continuous fun x : Plane => x i).measurable

theorem measurableSet_cellAt (k : Fin 2 → ℤ) : MeasurableSet (cellAt k) :=
  measurableSet_unitCell.preimage (measurable_id.sub_const _)

theorem pairwise_disjoint_cellAt : Pairwise (Function.onFun Disjoint cellAt) := by
  intro k l hkl
  refine Set.disjoint_left.2 fun x hk hl => hkl (funext fun i => ?_)
  rw [← mem_cellAt.1 hk i, ← mem_cellAt.1 hl i]

theorem iUnion_cellAt : ⋃ k, cellAt k = univ :=
  eq_univ_of_forall fun x => mem_iUnion.2 ⟨fun i => ⌊x i⌋, mem_cellAt.2 fun _ => rfl⟩

theorem norm_le_of_mem_unitCell {x : Plane} (hx : x ∈ unitCell) : ‖x‖ ≤ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by norm_num)]
  have h : ∀ i, ‖x i‖ ^ 2 ≤ 1 := fun i => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]
    exact pow_le_one₀ (hx i).1 (hx i).2.le
  linarith [h 0, h 1]

theorem isBounded_cellAt (k : Fin 2 → ℤ) : Bornology.IsBounded (cellAt k) := by
  refine (Metric.isBounded_closedBall (x := latticePoint k) (r := 2)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_le_of_mem_unitCell hx

theorem integrableOn_cellAt {E : Type*} [NormedAddCommGroup E] {m : Plane → E}
    (hm : LocallyIntegrable m volume) (k : Fin 2 → ℤ) : IntegrableOn m (cellAt k) :=
  (hm.integrableOn_isCompact (isBounded_cellAt k).isCompact_closure).mono_set subset_closure

theorem integrableOn_unitCell {E : Type*} [NormedAddCommGroup E] {m : Plane → E}
    (hm : LocallyIntegrable m volume) : IntegrableOn m unitCell := by
  have h : cellAt 0 = unitCell := by
    ext x
    have h0 : latticePoint (0 : Fin 2 → ℤ) = 0 := by
      ext i
      simp [latticePoint]
    simp [cellAt, h0]
  exact h ▸ integrableOn_cellAt hm 0

theorem volume_real_unitCell : volume.real unitCell = 1 := by
  have h : unitCell = WithLp.ofLp ⁻¹' univ.pi fun _ : Fin 2 => Ico (0 : ℝ) 1 := by
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
  rw [h, measureReal_def, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

/-- The area of the unit cell. -/
theorem volume_unitCell : volume unitCell = 1 := by
  have h := volume_real_unitCell
  rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h

/-- The area measure of the unit cell is a probability measure. -/
instance isProbabilityMeasure_cell : IsProbabilityMeasure (volume.restrict unitCell) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCell]⟩

/-- An integral over a translated cell is an integral of the translate over the unit cell. -/
theorem setIntegral_cellAt_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Plane → E) (k : Fin 2 → ℤ) :
    ∫ x in cellAt k, m x = ∫ x in unitCell, m (x + latticePoint k) := by
  have h := (measurePreserving_add_right volume (latticePoint k)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (latticePoint k)).measurableEmbedding m (cellAt k)
  rw [preimage_add_cellAt] at h
  exact h.symm

theorem setIntegral_cellAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Plane → E} {k : Fin 2 → ℤ} (hper : ∀ᵐ x, m (x + latticePoint k) = m x) :
    ∫ x in cellAt k, m x = ∫ x in unitCell, m x := by
  rw [setIntegral_cellAt_eq]
  exact setIntegral_congr_ae measurableSet_unitCell (hper.mono fun x hx _ => hx)

/-- The integral of a periodic function over finitely many cells. -/
theorem setIntegral_biUnion_cellAt {m : Plane → ℝ} (hm : LocallyIntegrable m volume)
    (hper : ∀ k : Fin 2 → ℤ, ∀ᵐ x, m (x + latticePoint k) = m x) (S : Finset (Fin 2 → ℤ)) :
    ∫ x in ⋃ k ∈ S, cellAt k, m x = S.card * ∫ x in unitCell, m x := by
  rw [integral_biUnion_finset S (fun k _ => measurableSet_cellAt k)
    (pairwise_disjoint_cellAt.set_pairwise _) fun k _ => integrableOn_cellAt hm k]
  simp only [setIntegral_cellAt (hper _), Finset.sum_const, nsmul_eq_mul]

theorem integrableOn_biUnion_cellAt {E : Type*} [NormedAddCommGroup E] {m : Plane → E}
    (hm : LocallyIntegrable m volume) (S : Finset (Fin 2 → ℤ)) :
    IntegrableOn m (⋃ k ∈ S, cellAt k) :=
  (integrableOn_finset_iUnion).2 fun k _ => integrableOn_cellAt hm k

/-- The cells which lie inside the square with centre `z` and side `r`. -/
noncomputable def innerCells (z : Plane) (r : ℝ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun i => Finset.Ioc ⌊z i - r / 2⌋ (⌊z i - r / 2 + r⌋ - 1)

/-- The cells which cover the square with centre `z` and side `r`. -/
noncomputable def outerCells (z : Plane) (r : ℝ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc ⌊z i - r / 2⌋ ⌊z i - r / 2 + r⌋

theorem biUnion_innerCells_subset (z : Plane) (r : ℝ) :
    ⋃ k ∈ innerCells z r, cellAt k ⊆ openSquare z r := by
  refine iUnion₂_subset fun k hk x hx i => ?_
  simp only [innerCells, Fintype.mem_piFinset, Finset.mem_Ioc] at hk
  have hf := mem_cellAt.1 hx i
  have h1 : z i - r / 2 < x i := by
    have : z i - r / 2 < (k i : ℝ) := Int.floor_lt.1 (hk i).1
    have := Int.floor_le (x i)
    rw [hf] at this
    linarith
  have h2 : x i < z i - r / 2 + r := by
    have : k i + 1 ≤ ⌊z i - r / 2 + r⌋ := by have := (hk i).2; omega
    have h3 : ((k i + 1 : ℤ) : ℝ) ≤ z i - r / 2 + r := Int.le_floor.1 this
    have := Int.lt_floor_add_one (x i)
    rw [hf] at this
    push_cast at h3
    linarith
  rw [abs_lt]
  constructor <;> linarith

theorem openSquare_subset_biUnion_outerCells (z : Plane) (r : ℝ) :
    openSquare z r ⊆ ⋃ k ∈ outerCells z r, cellAt k := by
  intro x hx
  refine mem_iUnion₂.2 ⟨fun i => ⌊x i⌋, ?_, mem_cellAt.2 fun _ => rfl⟩
  simp only [outerCells, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  obtain ⟨h1, h2⟩ := abs_lt.1 (hx i)
  exact ⟨Int.floor_le_floor (by linarith), Int.floor_le_floor (by linarith)⟩

/-- Numbers of inner and outer cells: they differ by at most `8r`, and `r²` lies between. -/
theorem card_cells (z : Plane) {r : ℝ} (hr : 1 ≤ r) :
    ((innerCells z r).card : ℝ) ≤ r ^ 2 ∧ r ^ 2 ≤ (outerCells z r).card ∧
      ((outerCells z r).card : ℝ) - (innerCells z r).card ≤ 8 * r ∧
      ((outerCells z r).card : ℝ) ≤ (r + 2) ^ 2 := by
  set d : Fin 2 → ℤ := fun i => ⌊z i - r / 2 + r⌋ - ⌊z i - r / 2⌋ with hd
  have hd1 : ∀ i, 1 ≤ d i := fun i => by
    have : ⌊z i - r / 2⌋ + 1 ≤ ⌊z i - r / 2 + r⌋ := by
      rw [← Int.floor_add_one]
      exact Int.floor_le_floor (by linarith)
    simp only [hd]
    omega
  have hdl : ∀ i, r - 1 < d i := fun i => by
    have h1 := Int.lt_floor_add_one (z i - r / 2 + r)
    have h2 := Int.floor_le (z i - r / 2)
    simp only [hd]
    push_cast
    linarith
  have hdu : ∀ i, (d i : ℝ) < r + 1 := fun i => by
    have h1 := Int.floor_le (z i - r / 2 + r)
    have h2 := Int.lt_floor_add_one (z i - r / 2)
    simp only [hd]
    push_cast
    linarith
  have hin : ((innerCells z r).card : ℝ) = ((d 0 : ℝ) - 1) * ((d 1 : ℝ) - 1) := by
    have h : ∀ i, ((Finset.Ioc ⌊z i - r / 2⌋ (⌊z i - r / 2 + r⌋ - 1)).card : ℝ)
        = (d i : ℝ) - 1 := fun i => by
      have h0 : ((Finset.Ioc ⌊z i - r / 2⌋ (⌊z i - r / 2 + r⌋ - 1)).card : ℤ) = d i - 1 := by
        have := hd1 i
        rw [Int.card_Ioc, Int.toNat_of_nonneg (by simp only [hd] at this; omega)]
        simp only [hd]
        omega
      exact_mod_cast h0
    rw [innerCells, Fintype.card_piFinset, Fin.prod_univ_two, Nat.cast_mul, h 0, h 1]
  have hout : ((outerCells z r).card : ℝ) = ((d 0 : ℝ) + 1) * ((d 1 : ℝ) + 1) := by
    have h : ∀ i, ((Finset.Icc ⌊z i - r / 2⌋ ⌊z i - r / 2 + r⌋).card : ℝ)
        = (d i : ℝ) + 1 := fun i => by
      have h0 : ((Finset.Icc ⌊z i - r / 2⌋ ⌊z i - r / 2 + r⌋).card : ℤ) = d i + 1 := by
        have := hd1 i
        rw [Int.card_Icc, Int.toNat_of_nonneg (by simp only [hd] at this; omega)]
        simp only [hd]
        omega
      exact_mod_cast h0
    rw [outerCells, Fintype.card_piFinset, Fin.prod_univ_two, Nat.cast_mul, h 0, h 1]
  have h1 : ∀ i, (1 : ℝ) ≤ d i := fun i => by exact_mod_cast hd1 i
  rw [hin, hout]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sq]
    exact mul_le_mul (by linarith [hdu 0]) (by linarith [hdu 1]) (by linarith [h1 1])
      (by linarith)
  · rw [sq]
    exact mul_le_mul (by linarith [hdl 0]) (by linarith [hdl 1]) (by linarith)
      (by linarith [h1 0])
  · linarith [hdu 0, hdu 1]
  · rw [sq]
    exact mul_le_mul (by linarith [hdu 0]) (by linarith [hdu 1]) (by linarith [h1 1])
      (by linarith)

end PlanarDrift.BgMean
