module

public import PlanarDrift.Defs.Sobolev
import PlanarDrift.Proofs.Bg.SquareH2.Mean
import PlanarDrift.Proofs.Bg.Spaces.Test
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! A weak Harnack inequality in the unit square: a nonnegative weak supersolution of `-Δy = 0` is
bounded from below in the square of side `7/8` by a constant times its integral over that square.
Chains of small disks and the mean value inequality. For the target `Bg.GreenSquare` (§8.4). -/

public section

open MeasureTheory Filter Topology Set Metric
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.SquareH2

open Spaces

private theorem closedBall_subset_square {ρ l l' : ℝ} (h : l + 2 * ρ < l') {p : Plane}
    (hp : p ∈ openSquare 0 l) : closedBall p ρ ⊆ openSquare 0 l' := by
  intro z hz i
  have h1 := hp i
  have h2 : |z i - p i| ≤ ρ := by
    have h3 := PiLp.norm_apply_le (z - p) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h3
    exact h3.trans (by simpa [dist_eq_norm] using hz)
  have h4 := abs_sub_le (z i) (p i) ((0 : Plane) i)
  linarith

private theorem convex_square (l : ℝ) : Convex ℝ (openSquare 0 l) := by
  intro p hp q hq α β hα hβ hαβ i
  have h1 := hp i
  have h2 := hq i
  simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
  rcases hα.eq_or_lt with h | h
  · rw [← h] at hαβ ⊢
    rw [show β = 1 by linarith]
    linarith
  · have h3 : l / 2 = α * (l / 2) + β * (l / 2) := by rw [← add_mul, hαβ, one_mul]
    linarith [mul_lt_mul_of_pos_left h1 h, mul_le_mul_of_nonneg_left h2.le hβ]

/-- The weak Harnack inequality, with a constant which does not depend on the function. -/
theorem exists_weak_harnack : ∃ c : ℝ, 0 < c ∧ ∀ (y : Plane → ℝ) (r : Plane → Plane),
    IsH1 (openSquare 0 1) y r →
    (∀ φ, IsTest (openSquare 0 1) φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in openSquare 0 1, ⟪r x, ∇ φ x⟫) →
    (∀ᵐ x ∂volume.restrict (openSquare 0 1), 0 ≤ y x) →
    ∀ᵐ x ∂volume.restrict (openSquare 0 (7 / 8)),
      c * ∫ z in openSquare 0 (7 / 8), y z ≤ y x := by
  obtain ⟨c₁, hc₁, hmean⟩ := exists_mean_value (T := 1 / 32) (by norm_num)
  obtain ⟨P, hPs, hPf, hPc⟩ := finite_approx_of_totallyBounded
    ((isBounded_openSquare 0 (7 / 8)).isCompact_closure.totallyBounded.subset subset_closure)
    (1 / 256) (by norm_num)
  set v : ℝ := volume.real (closedBall (0 : Plane) (1 / 256)) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0 : Plane) (by norm_num)).ne' measure_closedBall_lt_top.ne
  have hvp : ∀ p : Plane, volume.real (closedBall p (1 / 256)) = v := fun p => by
    rw [hv, measureReal_def, measureReal_def, Measure.addHaar_closedBall_center]
  set δ : ℝ := c₁ * v with hδ
  have hδ0 : 0 < δ := mul_pos hc₁ hv0
  refine ⟨c₁ * δ ^ 512 / (hPf.toFinset.card + 1), by positivity, fun y r hy h hy0 => ?_⟩
  have hfin := isFiniteMeasure_openSquare 0 1
  have hyi : IntegrableOn y (openSquare 0 1) := hy.memLp.integrable one_le_two
  have hm := hmean _ y r (isOpen_openSquare 0 1) (isBounded_openSquare 0 1) hy h hy0
  have hpos : ∀ B ⊆ openSquare 0 1, 0 ≤ ∫ z in B, y z := fun B hB =>
    integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hB hy0)
  have hmono : ∀ {A B : Set Plane}, A ⊆ B → B ⊆ openSquare 0 1 →
      ∫ z in A, y z ≤ ∫ z in B, y z := fun {A B} hAB hB =>
    setIntegral_mono_set (hyi.mono_set hB) (ae_restrict_of_ae_restrict_of_subset hB hy0)
      hAB.eventuallyLE
  have hball : ∀ x ∈ openSquare 0 (29 / 32), closedBall x (1 / 32) ⊆ openSquare 0 1 :=
    fun x hx => closedBall_subset_square (by norm_num) hx
  -- the value near `p` controls the integral over a disk of a near point
  have hval : ∀ p ∈ openSquare 0 (7 / 8), ∀ q : Plane, dist q p ≤ 1 / 256 →
      ∀ᵐ x ∂volume.restrict (closedBall p (1 / 256)),
        c₁ * ∫ z in closedBall q (1 / 256), y z ≤ y x := by
    intro p hp q hq
    have hsub : closedBall p (1 / 256) ⊆ openSquare 0 (29 / 32) :=
      closedBall_subset_square (by norm_num) hp
    have hsub' : closedBall p (1 / 256) ⊆ openSquare 0 1 :=
      closedBall_subset_square (by norm_num) hp
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' hm,
      ae_restrict_mem isClosed_closedBall.measurableSet] with x hx hxp
    have hxb := hball x (hsub hxp)
    refine le_trans (mul_le_mul_of_nonneg_left (hmono ?_ ?_) hc₁.le) (hx hxb)
    · refine closedBall_subset_closedBall' ?_
      have h1 := dist_triangle q p x
      rw [mem_closedBall, dist_comm] at hxp
      linarith
    · exact (closedBall_subset_closedBall (by norm_num)).trans hxb
  have hstep : ∀ p ∈ openSquare 0 (7 / 8), ∀ q : Plane, dist q p ≤ 1 / 256 →
      δ * ∫ z in closedBall q (1 / 256), y z ≤ ∫ z in closedBall p (1 / 256), y z := by
    intro p hp q hq
    have hsub' : closedBall p (1 / 256) ⊆ openSquare 0 1 :=
      closedBall_subset_square (by norm_num) hp
    have hcI : IntegrableOn (fun _ : Plane => c₁ * ∫ z in closedBall q (1 / 256), y z)
        (closedBall p (1 / 256)) := integrableOn_const measure_closedBall_lt_top.ne
    have h1 := integral_mono_ae hcI
      (hyi.mono_set hsub') (hval p hp q hq)
    rw [setIntegral_const, hvp, smul_eq_mul] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [hδ]
    ring
  have hchain : ∀ p ∈ openSquare 0 (7 / 8), ∀ q ∈ openSquare 0 (7 / 8),
      δ ^ 512 * ∫ z in closedBall q (1 / 256), y z ≤ ∫ z in closedBall p (1 / 256), y z := by
    intro p hp q hq
    have hd : ‖q - p‖ ≤ 2 := by
      have h1 : ∀ i, |q i - p i| ≤ 1 := fun i => by
        have h2 := hq i
        have h3 := hp i
        have h4 := abs_sub (q i - (0 : Plane) i) (p i - (0 : Plane) i)
        rw [sub_sub_sub_cancel_right] at h4
        linarith
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs]
      nlinarith [h1 0, h1 1, abs_nonneg (q 0 - p 0), abs_nonneg (q 1 - p 1)]
    have key : ∀ n : ℕ, n ≤ 512 → δ ^ n *
        ∫ z in closedBall (p + ((n : ℝ) / 512) • (q - p)) (1 / 256), y z ≤
          ∫ z in closedBall p (1 / 256), y z := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        refine le_trans ?_ (ih (by omega))
        rw [pow_succ, mul_assoc]
        refine mul_le_mul_of_nonneg_left (hstep _ ?_ _ ?_) (pow_pos hδ0 n).le
        · have hn1 : (n : ℝ) / 512 ≤ 1 := by
            rw [div_le_one (by norm_num)]
            exact_mod_cast (by omega : n ≤ 512)
          exact (convex_square (7 / 8)).add_smul_sub_mem hp hq ⟨by positivity, hn1⟩
        · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
          rw [show ((n + 1 : ℕ) : ℝ) / 512 - n / 512 = 1 / 512 by push_cast; ring,
            abs_of_pos (by norm_num)]
          linarith
    have h1 := key 512 le_rfl
    rwa [show ((512 : ℕ) : ℝ) / 512 = 1 by norm_num, one_smul, add_sub_cancel] at h1
  have hsub : openSquare 0 (7 / 8) ⊆ openSquare (0 : Plane) 1 := fun x hx i =>
    (hx i).trans (by norm_num)
  have hcov : ∫ z in openSquare 0 (7 / 8), y z ≤
      ∑ q ∈ hPf.toFinset, ∫ z in closedBall q (1 / 256), y z := by
    have hB : ∀ q ∈ hPf.toFinset, closedBall q (1 / 256) ⊆ openSquare 0 1 := fun q hq =>
      closedBall_subset_square (by norm_num) (hPs (hPf.mem_toFinset.1 hq))
    have hi : ∀ q ∈ hPf.toFinset, Integrable ((closedBall q (1 / 256)).indicator y)
        (volume.restrict (openSquare 0 1)) := fun q _ =>
      hyi.integrable.indicator isClosed_closedBall.measurableSet
    have e : ∀ q ∈ hPf.toFinset, ∫ z in closedBall q (1 / 256), y z =
        ∫ z in openSquare 0 1, (closedBall q (1 / 256)).indicator y z := fun q hq => by
      rw [setIntegral_indicator isClosed_closedBall.measurableSet,
        inter_eq_self_of_subset_right (hB q hq)]
    have e0 : ∫ z in openSquare 0 (7 / 8), y z =
        ∫ z in openSquare 0 1, (openSquare 0 (7 / 8)).indicator y z := by
      rw [setIntegral_indicator (isOpen_openSquare 0 _).measurableSet,
        inter_eq_self_of_subset_right hsub]
    rw [Finset.sum_congr rfl e, ← integral_finsetSum _ hi, e0]
    refine integral_mono_ae (hyi.integrable.indicator (isOpen_openSquare 0 _).measurableSet)
      (integrable_finsetSum _ hi) ?_
    filter_upwards [hy0] with z hz
    have hn : ∀ q ∈ hPf.toFinset, 0 ≤ (closedBall q (1 / 256)).indicator y z := fun q _ =>
      indicator_apply_nonneg fun _ => hz
    by_cases hzP : z ∈ openSquare 0 (7 / 8)
    · rw [indicator_of_mem hzP]
      obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (hPc hzP)
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum hn (hPf.mem_toFinset.2 hq))
      rw [indicator_of_mem (ball_subset_closedBall hzq)]
    · rw [indicator_of_notMem hzP]
      exact Finset.sum_nonneg hn
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hm,
    ae_restrict_mem (isOpen_openSquare 0 (7 / 8)).measurableSet] with x hx hxP
  have hxb := closedBall_subset_square (ρ := 1 / 32) (l' := 1) (by norm_num) hxP
  have hx1 : c₁ * ∫ z in closedBall x (1 / 256), y z ≤ y x :=
    (mul_le_mul_of_nonneg_left (hmono (closedBall_subset_closedBall (by norm_num))
      ((closedBall_subset_closedBall (by norm_num)).trans hxb)) hc₁.le).trans (hx hxb)
  have hx0 : 0 ≤ y x := (mul_nonneg hc₁.le
    (hpos _ ((closedBall_subset_closedBall (by norm_num)).trans hxb))).trans hx1
  have hsum : c₁ * δ ^ 512 * ∑ q ∈ hPf.toFinset, ∫ z in closedBall q (1 / 256), y z ≤
      hPf.toFinset.card * y x := by
    rw [Finset.mul_sum, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun q hq => ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hchain x hxP q (hPs (hPf.mem_toFinset.1 hq)))
      hc₁.le).trans hx1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h9 := mul_le_mul_of_nonneg_left hcov (mul_pos hc₁ (pow_pos hδ0 512)).le
  linarith

end PlanarDrift.SquareH2
