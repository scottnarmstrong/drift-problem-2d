module

public import PlanarDrift.Defs.Coarse

/-! A finite net in a disk, for the assertions which hold for all points `a` in the event of the
proof of Proposition 9.7 (§9.3). -/

public section

open Set Metric

namespace PlanarDrift

namespace DensShell

/-- A disk of radius `T` contains at most `64 (T/h)²` points such that every point of the disk has a
distance less than `h` from one of them. -/
lemma exists_net {T h : ℝ} (hh : 0 < h) (hT : h ≤ T) :
    ∃ N : Finset Plane, (∀ x ∈ N, ‖x‖ ≤ T) ∧ (N.card : ℝ) ≤ 64 * (T / h) ^ 2 ∧
      ∀ a : Plane, ‖a‖ ≤ T → ∃ x ∈ N, dist a x < h := by
  classical
  have hT0 : 0 < T := hh.trans_le hT
  let cell : Plane → Fin 2 → ℤ := fun a i => ⌊2 * a i / h⌋
  let sel : (Fin 2 → ℤ) → Plane := fun k =>
    if hk : ∃ a : Plane, ‖a‖ ≤ T ∧ cell a = k then hk.choose else 0
  set M : ℤ := ⌊2 * T / h⌋ with hM
  have hM0 : 0 ≤ M := Int.floor_nonneg.2 (by positivity)
  refine ⟨(Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(M + 1)) M).image sel, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    by_cases hk : ∃ a : Plane, ‖a‖ ≤ T ∧ cell a = k
    · simp only [sel, dite_eq_left hk]; exact hk.choose_spec.1
    · simp only [sel, dite_eq_right hk, norm_zero]; exact hT0.le
  · have h1 : ((Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(M + 1)) M).card : ℝ) =
        (2 * M + 2 : ℝ) ^ 2 := by
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      congr 1
      have h2 : ((M + 1 - -(M + 1)).toNat : ℤ) = 2 * M + 2 := by
        rw [Int.toNat_of_nonneg (by linarith)]; ring
      exact_mod_cast h2
    have h3 : (M : ℝ) ≤ 2 * (T / h) := (Int.floor_le _).trans_eq (by ring)
    have h4 : 1 ≤ T / h := (one_le_div hh).2 hT
    have h5 : (0 : ℝ) ≤ M := by exact_mod_cast hM0
    calc _ ≤ ((Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(M + 1)) M).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
      _ = _ := h1
      _ ≤ (8 * (T / h)) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          linarith
      _ = _ := by ring
  · intro a ha
    have hk : ∃ a' : Plane, ‖a'‖ ≤ T ∧ cell a' = cell a := ⟨a, ha, rfl⟩
    refine ⟨sel (cell a), Finset.mem_image.2 ⟨cell a, ?_, rfl⟩, ?_⟩
    · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
      have h1 : |a i| ≤ T := (PiLp.norm_apply_le a i).trans ha
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      refine ⟨Int.le_floor.2 ?_, Int.floor_mono (by gcongr)⟩
      have h4 := Int.lt_floor_add_one (2 * T / h)
      push_cast
      have h5 : -(2 * T / h) ≤ 2 * a i / h := by
        rw [← neg_div]; gcongr; linarith
      rw [← hM] at h4
      linarith
    · have h1 : sel (cell a) = hk.choose := by simp only [sel, dite_eq_left hk]
      have h2 : ∀ i, |(a - sel (cell a)) i| ≤ h / 2 := fun i => by
        have h3 : ⌊2 * a i / h⌋ = ⌊2 * hk.choose i / h⌋ := (congrFun hk.choose_spec.2 i).symm
        have h4 := Int.abs_sub_lt_one_of_floor_eq_floor h3
        rw [h1, PiLp.sub_apply]
        rw [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh, ← mul_sub, abs_mul, abs_two] at h4
        linarith
      rw [dist_eq_norm, ← abs_of_nonneg (norm_nonneg _), ← abs_of_pos hh, ← sq_lt_sq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h5 := pow_le_pow_left₀ (abs_nonneg _) (h2 0) 2
      have h6 := pow_le_pow_left₀ (abs_nonneg _) (h2 1) 2
      simp only [Real.norm_eq_abs]
      nlinarith

end DensShell

end PlanarDrift
