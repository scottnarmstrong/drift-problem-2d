module

public import PlanarDrift.Proofs.Elliptic.Coarse.Sum
public import PlanarDrift.Proofs.Elliptic.Coarse.Whitney
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `TK.SquaresCover`, §6.2, proof §§6.2–6.3: the subadditivity `TK.SquaresSum` for
the partition of `Whitney.lean`, whose squares of generation `i` have the defect `3^{i/96} δ` at
most and cover little area. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.CoarsePf

open NormsGrid

variable {z : Plane} {l r σ : ℝ} {ρ k : Plane → ℝ} {I : Finset Plane}

/-- The defect of a cell, from the excess. -/
lemma defect_cell_le (z : Plane) (l : ℝ) (ρ k : Plane → ℝ) (σ : ℝ) (i : ℕ) (K : Idx i) :
    defect (cell z l i K) ρ k σ ≤ ENNReal.ofReal ((3 : ℝ) ^ ((i : ℝ) / 96)) * excess z l ρ k σ := by
  have h : ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 96)) * defect (cell z l i K) ρ k σ ≤
      excess z l ρ k σ := le_iSup₂_of_le i K le_rfl
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num), neg_div,
    add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- The ratio of the geometric series of §6.2. -/
noncomputable def qq : ℝ := (3 : ℝ) ^ (1 / 48 : ℝ) / 3

lemma qq_pos : 0 < qq := by unfold qq; positivity

lemma qq_lt_one : qq < 1 := by
  rw [qq, div_lt_one (by norm_num)]
  calc (3 : ℝ) ^ (1 / 48 : ℝ) < 3 ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = 3 := Real.rpow_one _

lemma weight_eq (m j : ℕ) : 12 * (3 : ℝ) ^ m / 3 ^ (m + j) * (3 ^ (((m + j : ℕ) : ℝ) / 96)) ^ 2 =
    12 * (3 : ℝ) ^ ((m : ℝ) / 48) * qq ^ j := by
  have h1 : ((3 : ℝ) ^ (((m + j : ℕ) : ℝ) / 96)) ^ 2 =
      3 ^ ((m : ℝ) / 48) * (3 ^ (1 / 48 : ℝ)) ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (3 ^ _) j,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  rw [h1, qq, div_pow, pow_add]
  field_simp

/-- The bound of the defect, §§6.2–6.3. -/
theorem defect_cover_sq (hl : 0 < l) (hr : 0 < r) (hσ : 0 < σ)
    (hc : IsCoeff (openSquare z l) ρ k)
    (hI : ∀ y ∈ I, ∀ y' ∈ I, y ≠ y' → Disjoint (openSquare y r) (openSquare y' r))
    (hcov : volume (openSquare z l \ ⋃ y ∈ I, openSquare y r) = 0) {δ : ℝ≥0∞}
    (hδ : ∀ y ∈ I, excess y r ρ k σ ≤ δ) {m : ℕ} (hm : r / l ≤ 3 ^ m)
    (hm' : ∀ i < m, 3 ^ i < r / l) :
    defect (openSquare z l) ρ k σ ^ 2 ≤
      ENNReal.ofReal (12 * (3 : ℝ) ^ ((m : ℝ) / 48) * (1 - qq)⁻¹) * δ ^ 2 := by
  have h1 := TK.SquaresSum.proof z l σ ρ k hl hσ hc (WIdx z l r I)
    (fun s => subCentre (s.2.1.1 : Plane) r (3 ^ s.1) s.2.1.2) (fun s => r / 3 ^ s.1)
    (fun s => by positivity) (fun s => s.2.2.1) (wcell_disjoint hr hI)
    (volume_sdiff_wcell hr hcov)
  refine h1.trans ?_
  rw [ENNReal.tsum_sigma']
  set A : ℕ → ℝ≥0∞ := fun i => ∑' s : sel z l r I i, ENNReal.ofReal ((r / 3 ^ i / l) ^ 2) *
    defect (openSquare (subCentre (s.1.1 : Plane) r (3 ^ i) s.1.2) (r / 3 ^ i)) ρ k σ ^ 2 with hA
  have hAi : ∀ i, A i ≤ ENNReal.ofReal (12 * 3 ^ m / 3 ^ i * (3 ^ ((i : ℝ) / 96)) ^ 2) * δ ^ 2 := by
    intro i
    have h2 : ∀ s : sel z l r I i, ENNReal.ofReal ((r / 3 ^ i / l) ^ 2) *
        defect (openSquare (subCentre (s.1.1 : Plane) r (3 ^ i) s.1.2) (r / 3 ^ i)) ρ k σ ^ 2 ≤
        (ENNReal.ofReal (l ^ 2)⁻¹ * (ENNReal.ofReal ((3 : ℝ) ^ ((i : ℝ) / 96)) * δ) ^ 2) *
          volume (cell (s.1.1 : Plane) r i s.1.2) := by
      intro s
      have h3 := (defect_cell_le (s.1.1 : Plane) r ρ k σ i s.1.2).trans
        (mul_le_mul' le_rfl (hδ _ s.1.1.2))
      have h4 : ENNReal.ofReal ((r / 3 ^ i / l) ^ 2) =
          ENNReal.ofReal (l ^ 2)⁻¹ * volume (cell (s.1.1 : Plane) r i s.1.2) := by
        rw [cell, Hoelder.volume_openSquare, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      rw [h4, mul_right_comm]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h3 2) _) _
    refine (ENNReal.tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl (tsum_volume_sel hl hr hI hm i)).trans (le_of_eq ?_)
    have h5 : ENNReal.ofReal (l ^ 2)⁻¹ * ENNReal.ofReal (l ^ 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
        ENNReal.ofReal_one]
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (p := (3 : ℝ) ^ ((i : ℝ) / 96)) (by positivity)]
    calc _ = (ENNReal.ofReal (l ^ 2)⁻¹ * ENNReal.ofReal (l ^ 2)) *
          (ENNReal.ofReal (12 * 3 ^ m / 3 ^ i) *
            ENNReal.ofReal ((3 : ℝ) ^ ((i : ℝ) / 96)) ^ 2 * δ ^ 2) := by ring
      _ = _ := by rw [h5, one_mul]
  have hA0 : ∀ i < m, A i = 0 := fun i hi => by
    have := sel_empty (z := z) (I := I) hl (hm' i hi)
    exact tsum_empty
  have hsupp : Function.support A ⊆ range fun j => m + j := fun i hi => by
    rcases lt_or_ge i m with h | h
    · exact absurd (hA0 i h) hi
    · exact ⟨i - m, by simp only; omega⟩
  change ∑' i, A i ≤ _
  rw [← (add_right_injective m).tsum_eq hsupp]
  have hq := qq_pos
  have hgeo : ∑' j : ℕ, ENNReal.ofReal (12 * (3 : ℝ) ^ ((m : ℝ) / 48) * qq ^ j) =
      ENNReal.ofReal (12 * (3 : ℝ) ^ ((m : ℝ) / 48) * (1 - qq)⁻¹) := by
    have hs := (hasSum_geometric_of_lt_one hq.le qq_lt_one).mul_left
      (12 * (3 : ℝ) ^ ((m : ℝ) / 48))
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs.summable]
  rw [← hgeo, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun j => (hAi (m + j)).trans (le_of_eq ?_)
  rw [weight_eq]

/-- The universal constant of `TK.SquaresCover`. -/
noncomputable def cc : ℝ := √(12 * (3 : ℝ) ^ (1 / 48 : ℝ) * (1 - qq)⁻¹)

lemma cc_pos : 0 < cc := by
  have : 0 < 1 - qq := sub_pos.2 qq_lt_one
  unfold cc; positivity

theorem defect_cover (hl : 0 < l) (hr : 0 < r) (hσ : 0 < σ)
    (hc : IsCoeff (openSquare z l) ρ k)
    (hI : ∀ y ∈ I, ∀ y' ∈ I, y ≠ y' → Disjoint (openSquare y r) (openSquare y' r))
    (hcov : volume (openSquare z l \ ⋃ y ∈ I, openSquare y r) = 0) {δ : ℝ≥0∞}
    (hδ : ∀ y ∈ I, excess y r ρ k σ ≤ δ) :
    defect (openSquare z l) ρ k σ ≤
      ENNReal.ofReal (cc * max 1 (r / l) ^ (1 / 96 : ℝ)) * δ := by
  classical
  have hex : ∃ m : ℕ, r / l ≤ 3 ^ m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r / l) (by norm_num : (1 : ℝ) < 3)
    exact ⟨m, hm.le⟩
  set m := Nat.find hex with hmd
  have hm : r / l ≤ 3 ^ m := Nat.find_spec hex
  have hm' : ∀ i < m, 3 ^ i < r / l := fun i hi => not_le.1 (Nat.find_min hex hi)
  set R := max 1 (r / l) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have h3 : (3 : ℝ) ^ m ≤ 3 * R := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, pow_zero]; linarith
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h0
      have := hm' j (by omega)
      rw [hj, zero_add, pow_succ]
      linarith [le_max_right 1 (r / l)]
  have hq : 0 < 1 - qq := sub_pos.2 qq_lt_one
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1
    ((defect_cover_sq hl hr hσ hc hI hcov hδ hm hm').trans ?_)
  rw [mul_pow, ← ENNReal.ofReal_pow (mul_nonneg cc_pos.le (by positivity)), mul_pow, cc,
    Real.sq_sqrt (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have h4 : (3 : ℝ) ^ ((m : ℝ) / 48) ≤ 3 ^ (1 / 48 : ℝ) * R ^ (1 / 48 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity), div_eq_mul_one_div,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) h3 (by norm_num)
  have h5 : (R ^ (1 / 96 : ℝ)) ^ 2 = R ^ (1 / 48 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h5]
  calc 12 * (3 : ℝ) ^ ((m : ℝ) / 48) * (1 - qq)⁻¹
      ≤ 12 * (3 ^ (1 / 48 : ℝ) * R ^ (1 / 48 : ℝ)) * (1 - qq)⁻¹ := by gcongr
    _ = _ := by ring

end PlanarDrift.CoarsePf

namespace PlanarDrift

open CoarsePf NormsGrid

/-- Lemma 6.2 (iii), §6.2. -/
theorem TK.SquaresCover.proof : TK.SquaresCover.Stmt := by
  refine ⟨cc, cc_pos, fun z l r σ δ ρ k I hl hr hσ hc hI hcov hδ => ?_⟩
  refine iSup_le fun i => iSup_le fun K => ?_
  have hsub := NormsGrid.cell_subset (z := z) hl K
  have h3 : (0 : ℝ) < 3 ^ i := by positivity
  have h1 := defect_cover (z := subCentre z l (3 ^ i) K) (l := l / 3 ^ i) (by positivity) hr hσ
    (hc.mono hsub) hI (measure_mono_null (sdiff_subset_sdiff_left hsub) hcov) hδ
  refine (mul_le_mul' le_rfl h1).trans ?_
  have hC := cc_pos
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_right_comm,
    ENNReal.ofReal_mul (p := cc * _) (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have h4 : max 1 (r / (l / 3 ^ i)) ≤ 3 ^ i * max 1 (r / l) := by
    refine max_le ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_max_left _ _)
    · calc r / (l / 3 ^ i) = 3 ^ i * (r / l) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) h3.le
  have h5 : max 1 (r / (l / 3 ^ i)) ^ (1 / 96 : ℝ) ≤
      (3 : ℝ) ^ ((i : ℝ) / 96) * max 1 (r / l) ^ (1 / 96 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) h4 (by norm_num)).trans (le_of_eq ?_)
    rw [Real.mul_rpow h3.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_one_div]
  calc _ ≤ (3 : ℝ) ^ (-(i : ℝ) / 96) *
        (cc * ((3 : ℝ) ^ ((i : ℝ) / 96) * max 1 (r / l) ^ (1 / 96 : ℝ))) := by gcongr
    _ = ((3 : ℝ) ^ (-(i : ℝ) / 96) * (3 : ℝ) ^ ((i : ℝ) / 96)) *
        (cc * max 1 (r / l) ^ (1 / 96 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add (by norm_num), neg_div, neg_add_cancel, Real.rpow_zero, one_mul]

end PlanarDrift
