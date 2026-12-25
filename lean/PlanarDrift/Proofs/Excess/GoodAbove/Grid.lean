module

public import PlanarDrift.Defs.Good
public import PlanarDrift.Proofs.Elliptic.NormsBasic

/-! For `Drift.GoodAbove` (§4.6): the squares of side `r` with centres in `(r/2)ℤ²`
which meet the square of side `2r`. Two points of the square of side `S < 2r` at a distance less
than `r/2` lie in one of them; hence the Hölder norm in the square of side `S` is bounded by the
norms in these squares. -/

public section

open Set
open scoped ENNReal

namespace PlanarDrift.GoodAbove

/-- The indices of the squares of Step 1. -/
def gridIndex : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-2) 2

lemma card_gridIndex : gridIndex.card = 25 := by
  simp [gridIndex]

lemma mem_gridIndex {z : Fin 2 → ℤ} : z ∈ gridIndex ↔ ∀ i, -2 ≤ z i ∧ z i ≤ 2 := by
  simp [gridIndex]

private lemma exists_index {a b r : ℝ} (hr : 0 < r) (ha : |a| < r) (hb : |b| < r)
    (hab : |a - b| < r / 2) :
    ∃ n : ℤ, (-2 ≤ n ∧ n ≤ 2) ∧ |a - r / 2 * n| < r / 2 ∧ |b - r / 2 * n| < r / 2 := by
  rw [abs_lt] at ha hb hab
  have hr2 : 0 < r / 2 := half_pos hr
  have h1 := Int.floor_le (max a b / (r / 2))
  have h2 := Int.lt_floor_add_one (max a b / (r / 2))
  set n := ⌊max a b / (r / 2)⌋
  rw [le_div_iff₀ hr2] at h1
  rw [div_lt_iff₀ hr2] at h2
  have m1 := le_max_left a b
  have m2 := le_max_right a b
  have m3 : max a b < r := max_lt ha.2 hb.2
  have m4 : max a b < a + r / 2 := max_lt (by linarith) (by linarith)
  have m5 : max a b < b + r / 2 := max_lt (by linarith) (by linarith)
  refine ⟨n, ⟨?_, ?_⟩, abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · have h : (-3 : ℝ) * (r / 2) < n * (r / 2) := by linarith
    have h' : ((-3 : ℤ) : ℝ) < n := by push_cast; exact lt_of_mul_lt_mul_right h hr2.le
    have := Int.cast_lt.1 h'
    omega
  · have h : (n : ℝ) * (r / 2) < 2 * (r / 2) := by linarith
    have h' : (n : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; exact lt_of_mul_lt_mul_right h hr2.le
    exact (Int.cast_lt.1 h').le

/-- Two points at a distance less than `r/2` lie in one square of the grid. -/
theorem exists_square {r S : ℝ} (hr : 0 < r) (hS : S ≤ 2 * r) {x y : Plane}
    (hx : x ∈ openSquare 0 S) (hy : y ∈ openSquare 0 S) (hxy : ‖x - y‖ < r / 2) :
    ∃ z ∈ gridIndex, x ∈ openSquare ((r / 2) • latticePoint z) r ∧
      y ∈ openSquare ((r / 2) • latticePoint z) r := by
  have key : ∀ i, ∃ n : ℤ, (-2 ≤ n ∧ n ≤ 2) ∧ |x i - r / 2 * n| < r / 2 ∧
      |y i - r / 2 * n| < r / 2 := fun i => by
    have h1 : |x i| < S / 2 := by simpa using hx i
    have h2 : |y i| < S / 2 := by simpa using hy i
    have h3 : |x i - y i| ≤ ‖x - y‖ := by simpa using PiLp.norm_apply_le (x - y) i
    exact exists_index hr (by linarith) (by linarith) (h3.trans_lt hxy)
  choose z hz h1 h2 using key
  exact ⟨z, mem_gridIndex.2 hz, fun i => by simpa [latticePoint] using h1 i,
    fun i => by simpa [latticePoint] using h2 i⟩

/-- The squares of Definition 3.5 belong to the grid. -/
theorem lattice_mem_grid {r S : ℝ} (hr : 0 < r) (hS : S < 2 * r) {z : Fin 2 → ℤ}
    (hz : (openSquare (0 + r • latticePoint z) r ∩ openSquare 0 S).Nonempty) :
    ∃ w ∈ gridIndex, (0 : Plane) + r • latticePoint z = (r / 2) • latticePoint w := by
  obtain ⟨y, hy, hy'⟩ := hz
  refine ⟨fun i => 2 * z i, mem_gridIndex.2 fun i => ?_, ?_⟩
  · have a1 := abs_lt.1 (hy i)
    have a2 := abs_lt.1 (hy' i)
    simp only [latticePoint, PiLp.smul_apply, PiLp.zero_apply, zero_add, smul_eq_mul,
      sub_zero] at a1 a2
    have a3 : r * (z i : ℝ) < r * 2 := by linarith only [a1.1, a2.2, hS, hr]
    have a4 : r * (-2) < r * (z i : ℝ) := by linarith only [a1.2, a2.1, hS, hr]
    have a5 : (z i : ℝ) < 2 := lt_of_mul_lt_mul_left a3 hr.le
    have a6 : (-2 : ℝ) < z i := lt_of_mul_lt_mul_left a4 hr.le
    have a7 : z i < 2 := by exact_mod_cast a5
    have a8 : -2 < z i := by exact_mod_cast a6
    omega
  · ext i
    simp only [latticePoint, PiLp.smul_apply, zero_add, smul_eq_mul]
    push_cast
    ring

/-- The Hölder norm in the square of side `S ∈ [r, 2r)`, from the squares of the grid. -/
theorem holderNorm_le_of_grid {r S K : ℝ} {e : Plane → Plane} (hr : 0 < r) (hrS : r ≤ S)
    (hS : S < 2 * r) (hK : 0 ≤ K)
    (h : ∀ z ∈ gridIndex, holderNorm (99 / 100) ((r / 2) • latticePoint z) r
      (fun y => r • e y) ≤ ENNReal.ofReal K) :
    ENNReal.ofReal S * holderNorm (1 / 8) 0 S e ≤ ENNReal.ofReal (18 * K) := by
  have hS0 : 0 < S := hr.trans_le hrS
  have b0 : ∀ x ∈ openSquare 0 S, S * ‖e x‖ ≤ 2 * K := fun x hx => by
    obtain ⟨z, hz, h1, -⟩ := exists_square hr hS.le hx hx (by simpa using hr)
    have h2 := (Norms.holderNorm_bounds hr hK (h z hz)).1 x h1
    rw [norm_smul, Real.norm_of_nonneg hr.le] at h2
    calc S * ‖e x‖ ≤ 2 * r * ‖e x‖ := by gcongr
      _ = 2 * (r * ‖e x‖) := by ring
      _ ≤ _ := by gcongr
  have b1 : ∀ x ∈ openSquare 0 S, ∀ y ∈ openSquare 0 S,
      S ^ (1 / 8 : ℝ) * (S * ‖e x - e y‖) ≤ 16 * K * ‖x - y‖ ^ (1 / 8 : ℝ) := by
    intro x hx y hy
    set t := ‖x - y‖ / r with ht
    have ht0 : 0 ≤ t := by positivity
    have e1 : ‖x - y‖ ^ (1 / 8 : ℝ) = r ^ (1 / 8 : ℝ) * t ^ (1 / 8 : ℝ) := by
      rw [← Real.mul_rpow hr.le ht0, ht, mul_div_cancel₀ _ hr.ne']
    have e2 : S ^ (1 / 8 : ℝ) ≤ 2 * r ^ (1 / 8 : ℝ) := by
      calc S ^ (1 / 8 : ℝ) ≤ (2 * r) ^ (1 / 8 : ℝ) := by gcongr
        _ = 2 ^ (1 / 8 : ℝ) * r ^ (1 / 8 : ℝ) := Real.mul_rpow zero_le_two hr.le
        _ ≤ 2 ^ (1 : ℝ) * r ^ (1 / 8 : ℝ) := by gcongr <;> norm_num
        _ = _ := by rw [Real.rpow_one]
    have e3 : S * ‖e x - e y‖ ≤ 4 * K * (2 * t ^ (1 / 8 : ℝ)) := by
      rcases lt_or_ge ‖x - y‖ (r / 2) with hd | hd
      · obtain ⟨z, hz, h1, h2⟩ := exists_square hr hS.le hx hy hd
        have h3 := (Norms.holderNorm_bounds hr hK (h z hz)).2 x h1 y h2
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le] at h3
        have ht1 : t ≤ 1 := by rw [ht, div_le_one hr]; linarith
        have h4 : t ^ (99 / 100 : ℝ) ≤ t ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 (by norm_num) (by norm_num)
        calc S * ‖e x - e y‖ ≤ 2 * r * ‖e x - e y‖ := by gcongr
          _ = 2 * (r * ‖e x - e y‖) := by ring
          _ ≤ 2 * (K * t ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hK)) zero_le_two
          _ ≤ _ := by
            have : 0 ≤ K * t ^ (1 / 8 : ℝ) := by positivity
            linarith only [this]
      · have ht1 : 1 / 2 ≤ t := by rw [ht, le_div_iff₀ hr]; linarith
        have h4 : (1 / 2 : ℝ) ≤ t ^ (1 / 8 : ℝ) := by
          calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (1 / 2) ^ (1 / 8 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
            _ ≤ _ := by gcongr
        calc S * ‖e x - e y‖ ≤ S * (‖e x‖ + ‖e y‖) := by gcongr; exact norm_sub_le _ _
          _ = S * ‖e x‖ + S * ‖e y‖ := mul_add _ _ _
          _ ≤ 4 * K * (2 * (1 / 2)) := by linarith only [b0 x hx, b0 y hy]
          _ ≤ _ := by gcongr
    rw [e1]
    calc _ ≤ 2 * r ^ (1 / 8 : ℝ) * (4 * K * (2 * t ^ (1 / 8 : ℝ))) := by gcongr
      _ = _ := by ring
  have en : ∀ v : Plane, ENNReal.ofReal S * ‖v‖ₑ = ENNReal.ofReal (S * ‖v‖) := fun v => by
    rw [ENNReal.ofReal_mul hS0.le, ofReal_norm]
  unfold holderNorm
  rw [show 18 * K = 2 * K + 16 * K by ring, ENNReal.ofReal_add (by positivity) (by positivity),
    mul_add]
  gcongr
  · simp_rw [ENNReal.mul_iSup, en]
    exact iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal (b0 y hy)
  · simp_rw [ENNReal.mul_iSup]
    refine iSup₂_le fun y hy => iSup₂_le fun y' hy' => ?_
    rw [mul_left_comm, ← mul_div_assoc, en, ← mul_div_assoc]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm (y - y'), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (b1 y hy y' hy')

end PlanarDrift.GoodAbove
