module

public import PlanarDrift.Proofs.Bg.FracNorms.Duality

/-! Norms in `L^q` of fields which are constant on the cells of one generation, and the sum over the
generations: a rate `3^{-ti}` in `L²` for the distances from the averages gives the rate
`3^{-(t-1+2/q)i}` in `L^q`. For `Bg.FracLp` and `Bg.FracMul`, node `b.frac.products` (§6.4,
§12.3). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.FracNorms

variable {E : Type} [NormedAddCommGroup E] {z : Plane} {l : ℝ}

lemma measurableSet_cell (i : ℕ) (k : Fin 2 → Fin (3 ^ i)) : MeasurableSet (cell z l i k) :=
  (Norms.isOpen_openSquare _ _).measurableSet

lemma cell_subset (hC : Bg.Cells.Stmt) (hl : 0 < l) (i : ℕ) (k : Fin 2 → Fin (3 ^ i)) :
    cell z l i k ⊆ openSquare z l := by
  have h := (((hC z l hl).1 (3 ^ i) (by positivity)).2.1 k).1
  push_cast at h
  exact h

lemma volume_real_cell (hC : Bg.Cells.Stmt) (hl : 0 < l) (i : ℕ) (k : Fin 2 → Fin (3 ^ i)) :
    volume.real (cell z l i k) = (l / 3 ^ i) ^ 2 := by
  have h := (((hC z l hl).1 (3 ^ i) (by positivity)).2.1 k).2
  push_cast at h
  exact h

lemma volume_real_openSquare (hC : Bg.Cells.Stmt) (hl : 0 < l) :
    volume.real (openSquare z l) = l ^ 2 := by
  have h := (((hC z l hl).1 1 one_pos).2.1 fun _ => 0).2
  have e : subCentre z l 1 (fun _ => 0) = z := by
    ext i; simp [subCentre]; ring
  simpa [e] using h

lemma squareMeasure_cell (hC : Bg.Cells.Stmt) (hl : 0 < l) (i : ℕ) (k : Fin 2 → Fin (3 ^ i)) :
    squareMeasure z l (cell z l i k) = (ENNReal.ofReal ((3 : ℝ) ^ i) ^ 2)⁻¹ := by
  have h1 : volume (cell z l i k) = ENNReal.ofReal ((l / 3 ^ i) ^ 2) := by
    rw [← volume_real_cell (z := z) hC hl i k, cell,
      ofReal_measureReal (Spaces.volume_openSquare_ne_top _ _)]
  have h2 : volume (openSquare z l) = ENNReal.ofReal (l ^ 2) := by
    rw [← volume_real_openSquare hC hl, ofReal_measureReal (Spaces.volume_openSquare_ne_top _ _)]
  rw [squareMeasure, Measure.smul_apply, Measure.restrict_apply (measurableSet_cell i k),
    inter_eq_left.2 (cell_subset hC hl i k), h1, h2, smul_eq_mul,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp

variable [NormedSpace ℝ E]

lemma cellMean_of_mem (hC : Bg.Cells.Stmt) (hl : 0 < l) {i : ℕ} {K : Fin 2 → Fin (3 ^ i)}
    {x : Plane} (hx : x ∈ cell z l i K) (G : Plane → E) :
    cellMean z l i G x = ⨍ y in cell z l i K, G y := by
  have hd : Pairwise fun k k' => Disjoint (cell z l i k) (cell z l i k') := by
    have h := ((hC z l hl).1 (3 ^ i) (by positivity)).1
    push_cast at h
    exact h
  rw [cellMean, Finset.sum_eq_single K (fun K' _ h => indicator_of_notMem (fun h' =>
    (hd h).notMem_of_mem_left h' hx) _) (by simp), indicator_of_mem hx]

/-- A field which is constant on the cells of generation `m` is bounded by its norm in `L²`. -/
lemma enorm_cellMean_le (hC : Bg.Cells.Stmt) (hl : 0 < l) (m : ℕ) (F : Plane → E) (x : Plane) :
    ‖cellMean z l m F x‖ₑ ≤ ENNReal.ofReal ((3 : ℝ) ^ m) * avgNorm 2 z l (cellMean z l m F) := by
  by_cases hx : ∃ K, x ∈ cell z l m K
  · obtain ⟨K, hK⟩ := hx
    refine le_of_sq_le ?_
    have h1 := mul_meas_ge_le_pow_eLpNorm' (squareMeasure z l) (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top (f := cellMean z l m F) ‖cellMean z l m F x‖ₑ
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h1
    have h2 : (ENNReal.ofReal ((3 : ℝ) ^ m) ^ 2)⁻¹ ≤
        squareMeasure z l {y | ‖cellMean z l m F x‖ₑ ≤ ‖cellMean z l m F y‖ₑ} := by
      rw [← squareMeasure_cell hC hl m K]
      exact measure_mono fun y hy => by
        rw [mem_ofPred_eq, cellMean_of_mem hC hl hK, cellMean_of_mem hC hl hy]
    have h3 : (ENNReal.ofReal ((3 : ℝ) ^ m) ^ 2) ≠ 0 := by
      rw [← ENNReal.ofReal_pow (by positivity)]; simp
    have h4 : (ENNReal.ofReal ((3 : ℝ) ^ m) ^ 2) ≠ ∞ := by finiteness
    calc ‖cellMean z l m F x‖ₑ ^ 2
        = ENNReal.ofReal ((3 : ℝ) ^ m) ^ 2 * (‖cellMean z l m F x‖ₑ ^ 2 *
            (ENNReal.ofReal ((3 : ℝ) ^ m) ^ 2)⁻¹) := by
          rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel h3 h4, mul_one]
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ m) ^ 2 * avgNorm 2 z l (cellMean z l m F) ^ 2 := by
          gcongr
          exact (mul_le_mul' le_rfl h2).trans h1
      _ = _ := (mul_pow _ _ _).symm
  · have h0 : cellMean z l m F x = 0 :=
      Finset.sum_eq_zero fun K _ => indicator_of_notMem (fun h => hx ⟨K, h⟩) _
    rw [h0, enorm_zero]; exact zero_le

omit [NormedSpace ℝ E] in
/-- Interpolation between `L²` and `L^∞`. -/
lemma avgNorm_le_of_bound {f : Plane → E} {q T : ℝ} (hq : 2 ≤ q) (hT : 0 ≤ T)
    (h : ∀ x, ‖f x‖ₑ ≤ ENNReal.ofReal T * avgNorm 2 z l f) :
    avgNorm (ENNReal.ofReal q) z l f ≤
      ENNReal.ofReal (T ^ (1 - 2 / q)) * avgNorm 2 z l f := by
  by_cases hf : AEStronglyMeasurable f (squareMeasure z l)
  swap
  · have : avgNorm 2 z l f = ∞ := eLpNorm_of_not_aestronglyMeasurable hf
    rcases eq_or_lt_of_le hT with rfl | hT
    · have h0 : f = 0 := funext fun x => by simpa using h x
      exact absurd (h0 ▸ aestronglyMeasurable_zero) hf
    · rw [this, ENNReal.mul_top (by simpa using Real.rpow_pos_of_pos hT _)]
      exact le_top
  have hq0 : 0 < q := by linarith
  have hθ : 0 ≤ 1 - 2 / q := by rw [sub_nonneg, div_le_one hq0]; exact hq
  set N := avgNorm 2 z l f with hN
  have h2 : N ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂squareMeasure z l := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
    norm_num at h
    exact h
  rw [avgNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq0.le]
  calc (∫⁻ x, ‖f x‖ₑ ^ q ∂squareMeasure z l) ^ (1 / q)
      ≤ (∫⁻ x, (ENNReal.ofReal T * N) ^ (q - 2) * ‖f x‖ₑ ^ 2 ∂squareMeasure z l) ^ (1 / q) := by
        gcongr with x
        calc ‖f x‖ₑ ^ q = ‖f x‖ₑ ^ (q - 2) * ‖f x‖ₑ ^ (2 : ℝ) := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]; congr 1; ring
          _ ≤ _ := by
              rw [ENNReal.rpow_two]
              gcongr
              exact h x
    _ = ((ENNReal.ofReal T * N) ^ (q - 2) * N ^ (2 : ℝ)) ^ (1 / q) := by
        rw [lintegral_const_mul'' _ (hf.enorm.pow_const 2), ENNReal.rpow_two, h2]
    _ = ENNReal.ofReal T ^ (1 - 2 / q) * (N ^ (1 - 2 / q) * N ^ (2 / q)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (q - 2) * (1 / q) = 1 - 2 / q by field_simp, show 2 * (1 / q) = 2 / q by ring,
          ENNReal.mul_rpow_of_nonneg _ _ hθ, mul_assoc]
    _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hθ (by positivity), sub_add_cancel, ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hT hθ]

lemma cellMean_sub (hC : Bg.Cells.Stmt) (hl : 0 < l) (i : ℕ) {F G : Plane → E}
    (hF : MemLp F 2 (volume.restrict (openSquare z l)))
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) :
    cellMean z l i (fun x => F x - G x) = fun x => cellMean z l i F x - cellMean z l i G x := by
  funext x
  have hi : ∀ {H : Plane → E}, MemLp H 2 (volume.restrict (openSquare z l)) →
      ∀ K, IntegrableOn H (cell z l i K) := fun hH K =>
    IntegrableOn.mono_set (hH.integrable one_le_two) (cell_subset hC hl i K)
  by_cases hx : ∃ K, x ∈ cell z l i K
  · obtain ⟨K, hK⟩ := hx
    simp only [cellMean_of_mem hC hl hK]
    rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_sub (hi hF K) (hi hG K), smul_sub]
  · have h0 : ∀ H : Plane → E, cellMean z l i H x = 0 := fun H =>
      Finset.sum_eq_zero fun K _ => indicator_of_notMem (fun h => hx ⟨K, h⟩) _
    simp [h0]

/-- The norm in `L^q` of a field which is constant on the cells of generation `m`. -/
lemma avgNorm_le_of_const (hC : Bg.Cells.Stmt) (hl : 0 < l) {q : ℝ} (hq : 2 ≤ q) (m : ℕ)
    {f : Plane → E} (hf : cellMean z l m f =ᵐ[volume] f) :
    avgNorm (ENNReal.ofReal q) z l f ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((1 - 2 / q) * m)) * avgNorm 2 z l f := by
  have h := avgNorm_le_of_bound hq (by positivity) (enorm_cellMean_le (z := z) hC hl m f)
  rw [avgNorm_congr hf, avgNorm_congr hf] at h
  rwa [mul_comm (1 - 2 / q), Real.rpow_mul (by norm_num), Real.rpow_natCast]

end PlanarDrift.FracNorms
