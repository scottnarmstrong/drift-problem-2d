module

public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Proofs.Excess.FluxDefect.Sum

/-! The grids of Lemma 8.2 and Lemma 8.3, §8.1: the squares of side `r`
with centres in `x + rℤ²` cover the square `□` up to a null set, and those with centres in
`x + (r/2)ℤ²` contain any two points of `□` at a distance less than `r/4`. The bound of the
normalized Hölder norm in `□` from the bounds in the squares of side `r`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace GoodSquares

variable {x : Plane} {r S : ℝ}

lemma mem_gridSquare {w : Plane} {s a : ℝ} {z : Fin 2 → ℤ} :
    w ∈ openSquare (x + s • latticePoint z) a ↔ ∀ i, |w i - (x i + s * z i)| < a / 2 := by
  simp [openSquare, latticePoint]

/-- The coordinates of the lattice points near `□`. -/
noncomputable def gridIndex (S r : ℝ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(⌈S / r⌉ + 1)) (⌈S / r⌉ + 1)

lemma mem_gridIndex {z : Fin 2 → ℤ} (h : ∀ i, |(z i : ℝ)| ≤ S / r + 1) : z ∈ gridIndex S r := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h1 : |(z i : ℝ)| ≤ ((⌈S / r⌉ + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [h i, Int.le_ceil (S / r)]
  exact abs_le.1 (by exact_mod_cast h1)

lemma card_gridIndex_le (hr : 0 < r) (hrS : r ≤ S) :
    ((gridIndex S r).card : ℝ) ≤ 49 * (S / r) ^ 2 := by
  have h1 : 1 ≤ S / r := (one_le_div hr).2 hrS
  have h2 : (0 : ℤ) ≤ 2 * ⌈S / r⌉ + 3 := by have := Int.ceil_nonneg (zero_le_one.trans h1); omega
  have h3 : ((gridIndex S r).card : ℝ) = (2 * (⌈S / r⌉ : ℝ) + 3) ^ 2 := by
    rw [gridIndex, Fintype.card_piFinset_const, Int.card_Icc,
      show (⌈S / r⌉ + 1 + 1 - -(⌈S / r⌉ + 1) : ℤ) = 2 * ⌈S / r⌉ + 3 by ring, Nat.cast_pow]
    congr 1
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h2]
    push_cast
    ring
  rw [h3, show 49 * (S / r) ^ 2 = (7 * (S / r)) ^ 2 by ring]
  have h4 := Int.ceil_lt_add_one (S / r)
  have h5 : (0 : ℝ) ≤ 2 * ⌈S / r⌉ + 3 := by exact_mod_cast h2
  gcongr
  linarith

/-- Each point of `□` is within `s/2` of a lattice point, in each coordinate. -/
lemma exists_gridPoint {s : ℝ} (hs : 0 < s) (w : Plane) : ∃ z : Fin 2 → ℤ,
    ∀ i, |w i - (x i + s * z i)| ≤ s / 2 := by
  refine ⟨fun i => round ((w i - x i) / s), fun i => ?_⟩
  have h := abs_sub_round ((w i - x i) / s)
  have e : w i - (x i + s * (round ((w i - x i) / s) : ℝ)) =
      s * ((w i - x i) / s - round ((w i - x i) / s)) := by field_simp; ring
  rw [e, abs_mul, abs_of_pos hs]
  nlinarith

lemma side_le_of_subset {y : Plane} {h : ℝ} (hh : 0 < h) (hS : 0 < S)
    (hsub : openSquare y h ⊆ openSquare x S) : h ≤ S := by
  have h1 := measure_mono (μ := volume) hsub
  rw [Norms.volume_openSquare y hh.le, Norms.volume_openSquare x hS.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact (pow_le_pow_iff_left₀ hh.le hS.le two_ne_zero).1 h1

/-- Two different squares of the grid with side `r` are disjoint. -/
lemma gridSquare_disjoint (hr : 0 < r) {z z' : Fin 2 → ℤ} (h : z ≠ z') :
    Disjoint (openSquare (x + r • latticePoint z) r) (openSquare (x + r • latticePoint z') r) := by
  refine disjoint_left.2 fun w hw hw' => h (funext fun i => ?_)
  have h1 := abs_lt.1 (mem_gridSquare.1 hw i)
  have h2 := abs_lt.1 (mem_gridSquare.1 hw' i)
  have key : ∀ a b : ℤ, r * a - r * b < r → a ≤ b := fun a b hab => by
    have : (a : ℝ) - b < 1 := by
      by_contra hc
      nlinarith [not_lt.1 hc]
    have : a - b < 1 := by exact_mod_cast this
    omega
  exact le_antisymm (key _ _ (by linarith)) (key _ _ (by linarith))

open Classical in
/-- The centres of the squares of Definition d.good. -/
noncomputable def goodCentres (x : Plane) (S r : ℝ) : Finset Plane :=
  ((gridIndex S r).filter fun z =>
    (openSquare (x + r • latticePoint z) r ∩ openSquare x S).Nonempty).image
      fun z => x + r • latticePoint z

lemma mem_goodCentres {y : Plane} (h : y ∈ goodCentres x S r) : ∃ z, y = x + r • latticePoint z ∧
    (openSquare (x + r • latticePoint z) r ∩ openSquare x S).Nonempty := by
  classical
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
  exact ⟨z, rfl, (Finset.mem_filter.1 hz).2⟩

/-- The squares of Definition 3.5 cover `□` up to a null set. -/
lemma volume_diff_goodCentres (hr : 0 < r) :
    volume (openSquare x S \ ⋃ y ∈ goodCentres x S r, openSquare y r) = 0 := by
  classical
  refine measure_mono_null (t := ⋃ (d : Fin 2) (n : ℤ), {w : Plane | w d = x d + r * (n + 1 / 2)})
    (fun w hw => ?_) (measure_iUnion_null fun d => measure_iUnion_null fun n =>
      FluxDefect.volume_line d _)
  by_contra hline
  simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hline
  obtain ⟨z, hz⟩ := exists_gridPoint (x := x) hr w
  have hmem : w ∈ openSquare (x + r • latticePoint z) r := by
    refine mem_gridSquare.2 fun i => (hz i).lt_of_ne fun he => ?_
    rcases abs_choice (w i - (x i + r * z i)) with h | h <;> rw [h] at he
    · exact hline i (z i) (by linarith)
    · exact hline i (z i - 1) (by push_cast; linarith)
  refine hw.2 (mem_biUnion (x := x + r • latticePoint z) ?_ hmem)
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨mem_gridIndex fun i => ?_,
    w, hmem, hw.1⟩, rfl⟩)
  have h1 := abs_lt.1 (hw.1 i)
  have h2 := abs_le.1 (hz i)
  have h3 : r * |(z i : ℝ)| ≤ S + r := by
    rw [show r * |(z i : ℝ)| = |r * z i| by rw [abs_mul, abs_of_pos hr]]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [← sub_nonneg, show S / r + 1 - |(z i : ℝ)| = (S + r - r * |(z i : ℝ)|) / r by field_simp]
  exact div_nonneg (by linarith) hr.le

/-! ### Hölder norms -/

lemma holderNorm_le {E : Type*} [NormedAddCommGroup E] {α l A B : ℝ} {z : Plane} {f : Plane → E}
    (hl : 0 < l) (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : ∀ y ∈ openSquare z l, ‖f y‖ ≤ A)
    (h2 : ∀ y ∈ openSquare z l, ∀ y' ∈ openSquare z l, ‖f y - f y'‖ ≤ B * (‖y - y'‖ / l) ^ α) :
    holderNorm α z l f ≤ ENNReal.ofReal (A + B) := by
  have hlα : 0 < l ^ α := Real.rpow_pos_of_pos hl α
  rw [ENNReal.ofReal_add hA hB]
  refine add_le_add (iSup₂_le fun y hy => ?_) ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h1 y hy)
  · have : ENNReal.ofReal B = ENNReal.ofReal (l ^ α) * ENNReal.ofReal (B / l ^ α) := by
      rw [← ENNReal.ofReal_mul hlα.le]
      congr 1
      field_simp
    rw [this]
    refine mul_le_mul' le_rfl (iSup₂_le fun y hy => iSup₂_le fun y' hy' => ?_)
    rcases eq_or_ne y y' with rfl | hne
    · simp
    have hn : 0 < ‖y - y'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hn,
      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hn α)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hn α)]
    refine (h2 y hy y' hy').trans_eq ?_
    rw [Real.div_rpow hn.le hl.le]
    ring

/-- §8.1: the residual in `□` from the residual in the squares with side `r` and centres in
`x + (r/2)ℤ²`. -/
lemma holderNorm_patch {K : ℝ} (hr : 0 < r) (hrS : r ≤ S) (hK : 0 ≤ K) {e : Plane → Plane}
    (h : ∀ z ∈ gridIndex S r, holderNorm (99 / 100) (x + (r / 2) • latticePoint z) r
      (fun y => r • e y) ≤ ENNReal.ofReal K) :
    ENNReal.ofReal S * holderNorm (1 / 8) x S e ≤
      ENNReal.ofReal (9 * (S / r) ^ (9 / 8 : ℝ) * K) := by
  have hS : 0 < S := hr.trans_le hrS
  have hs1 : 1 ≤ S / r := (one_le_div hr).2 hrS
  -- the square of the grid around a point of `□`
  have hcell : ∀ y ∈ openSquare x S, ∃ z ∈ gridIndex S r,
      ∀ i, |y i - (x i + r / 2 * z i)| ≤ r / 4 := by
    intro y hy
    obtain ⟨z, hz⟩ := exists_gridPoint (x := x) (half_pos hr) y
    refine ⟨z, mem_gridIndex fun i => ?_, fun i => (hz i).trans_eq (by ring)⟩
    have h1 := abs_lt.1 (hy i)
    have h2 := abs_le.1 (hz i)
    have h3 : r / 2 * |(z i : ℝ)| ≤ (S + r) / 2 := by
      rw [show r / 2 * |(z i : ℝ)| = |r / 2 * z i| by rw [abs_mul, abs_of_pos (half_pos hr)]]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [← sub_nonneg, show S / r + 1 - |(z i : ℝ)| =
      ((S + r) / 2 - r / 2 * |(z i : ℝ)|) / (r / 2) by field_simp]
    exact div_nonneg (by linarith) (by positivity)
  have hsup : ∀ y ∈ openSquare x S, ‖e y‖ ≤ K / r := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := hcell y hy
    have h1 := (Norms.holderNorm_bounds hr hK (h z hz)).1 y
      (mem_gridSquare.2 fun i => (hyz i).trans_lt (by linarith))
    rw [norm_smul, Real.norm_of_nonneg hr.le] at h1
    rw [le_div_iff₀ hr]
    linarith
  have hosc : ∀ y ∈ openSquare x S, ∀ y' ∈ openSquare x S,
      ‖e y - e y'‖ ≤ 8 * (K / r) * (S / r) ^ (1 / 8 : ℝ) * (‖y - y'‖ / S) ^ (1 / 8 : ℝ) := by
    intro y hy y' hy'
    set t := ‖y - y'‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have e1 : (S / r) ^ (1 / 8 : ℝ) * (t / S) ^ (1 / 8 : ℝ) = (t / r) ^ (1 / 8 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [mul_assoc, e1]
    have hKr : 0 ≤ K / r := by positivity
    rcases lt_or_ge t (r / 4) with hlt | hge
    · obtain ⟨z, hz, hyz⟩ := hcell y hy
      have hy'z : y' ∈ openSquare (x + (r / 2) • latticePoint z) r := by
        refine mem_gridSquare.2 fun i => ?_
        have h1 : |y i - y' i| ≤ t := by
          have := PiLp.norm_apply_le (y - y') i
          rwa [PiLp.sub_apply, Real.norm_eq_abs] at this
        have h2 := abs_le.1 h1
        have h3 := abs_le.1 (hyz i)
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      have h1 := (Norms.holderNorm_bounds hr hK (h z hz)).2 y
        (mem_gridSquare.2 fun i => (hyz i).trans_lt (by linarith)) y' hy'z
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le] at h1
      have h2 : (t / r) ^ (99 / 100 : ℝ) ≤ (t / r) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' (by positivity) ((div_le_one hr).2 (by linarith))
          (by norm_num) (by norm_num)
      have h3 : ‖e y - e y'‖ ≤ K / r * (t / r) ^ (1 / 8 : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm]
        exact h1.trans (by gcongr)
      refine h3.trans ?_
      have : 0 ≤ K / r * (t / r) ^ (1 / 8 : ℝ) := by positivity
      linarith
    · have h1 : ‖e y - e y'‖ ≤ 2 * (K / r) := by
        linarith [norm_sub_le (e y) (e y'), hsup y hy, hsup y' hy']
      have h2 : 1 ≤ 4 * (t / r) ^ (1 / 8 : ℝ) := by
        have h3 : 1 ≤ (4 * (t / r)) ^ (1 / 8 : ℝ) := by
          refine Real.one_le_rpow ?_ (by norm_num)
          rw [← mul_div_assoc, one_le_div hr]
          linarith
        rw [Real.mul_rpow (by norm_num) (by positivity)] at h3
        have h4 : (4 : ℝ) ^ (1 / 8 : ℝ) ≤ 4 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num)
            (show (1 / 8 : ℝ) ≤ 1 by norm_num)
        exact h3.trans (by gcongr)
      nlinarith
  refine (mul_le_mul' le_rfl (holderNorm_le hS (by positivity) (by positivity) hsup hosc)).trans ?_
  rw [← ENNReal.ofReal_mul hS.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : (S / r) ^ (9 / 8 : ℝ) = S / r * (S / r) ^ (1 / 8 : ℝ) := by
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
  have e3 : 1 ≤ (S / r) ^ (1 / 8 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
  rw [e2]
  calc S * (K / r + 8 * (K / r) * (S / r) ^ (1 / 8 : ℝ))
      = S / r * K * (1 + 8 * (S / r) ^ (1 / 8 : ℝ)) := by ring
    _ ≤ S / r * K * (9 * (S / r) ^ (1 / 8 : ℝ)) := by gcongr; linarith
    _ = _ := by ring

end GoodSquares

end PlanarDrift
