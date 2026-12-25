module

public import PlanarDrift.Defs.Positive
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Elementary facts used in several places of the proofs on good squares and on the
density: squares, disks and annuli, continuous functions, and Stampacchia's iteration over level sets. -/

public section

open MeasureTheory Set Metric Filter Topology

namespace PlanarDrift

/-- An open square of side `l` lies in the disk of radius `l` around its centre. -/
theorem square_subset_ball (z : Plane) {l : ℝ} (hl : 0 < l) : openSquare z l ⊆ ball z l :=
  fun x hx => by
    rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_lt' hl]
    have h (i : Fin 2) : ‖(x - z) i‖ ^ 2 ≤ (l / 2) ^ 2 := by
      have := (hx i).le
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      gcongr
    nlinarith [h 0, h 1]

/-- The area of a disk. -/
theorem volume_real_ball (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, mul_comm]
  simp [Real.pi_pos.le]

/-- An open annulus is open. -/
theorem isOpen_annulus (a : Plane) (c d : ℝ) : IsOpen (annulus a c d) :=
  (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

/-- A closed annulus is compact. -/
theorem isCompact_closedAnnulus (z : Plane) (a c : ℝ) :
    IsCompact {y : Plane | a ≤ dist y z ∧ dist y z ≤ c} :=
  (isCompact_closedBall z c).of_isClosed_subset (IsClosed.and
    (isClosed_le continuous_const (by fun_prop)) (isClosed_le (by fun_prop) continuous_const))
    fun _ hx => hx.2

/-- Two coordinates bound the norm. -/
theorem norm_le_abs_add (v : Plane) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]

/-- An inequality almost everywhere between continuous functions in an open set holds
everywhere. -/
theorem forall_le_of_ae {U : Set Plane} (hU : IsOpen U) {f g : Plane → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (h : ∀ᵐ y ∂volume.restrict U, f y ≤ g y) :
    ∀ y ∈ U, f y ≤ g y := by
  have h1 : (fun y => max (f y) (g y)) =ᵐ[volume.restrict U] g :=
    h.mono fun y hy => max_eq_right hy
  have h2 := Measure.eqOn_open_of_ae_eq h1 hU (hf.sup hg) hg
  exact fun y hy => max_eq_right_iff.1 (h2 hy)

/-- Stampacchia's iteration over the levels, for the square root `y` of the measure of the level
sets. -/
theorem stampacchia {y : ℝ → ℝ} {L Y M : ℝ} (h0 : ∀ m, 0 ≤ y m) (hL : 0 ≤ L) (hM : 0 < M)
    (hY : y 0 ≤ Y) (h : ∀ m m', 0 ≤ m → m < m' → (m' - m) * y m' ≤ L * y m ^ 2)
    (hanti : Antitone y) (hLY : 4 * L * Y ≤ M) : y M = 0 := by
  have hY0 : 0 ≤ Y := (h0 0).trans hY
  have key : ∀ k : ℕ, y (M * (1 - (1 / 2) ^ k)) ≤ Y * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simpa using hY
    | succ k ih =>
      set q : ℝ := (1 / 2) ^ k with hq
      have hp : 0 < q := by positivity
      have hp1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hqs : (1 / 2 : ℝ) ^ (k + 1) = q / 2 := by rw [pow_succ]; ring
      rw [hqs]
      have h1 := h (M * (1 - q)) (M * (1 - q / 2)) (mul_nonneg hM.le (by linarith))
        (mul_lt_mul_of_pos_left (by linarith) hM)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 _) ih 2) hL)
      have h5 := mul_le_mul_of_nonneg_right hLY (show 0 ≤ Y * q ^ 2 / 4 by positivity)
      have h6 : M * (q / 2) * y (M * (1 - q / 2)) ≤ M * (q / 2) * (Y * (q / 2)) := by nlinarith
      exact le_of_mul_le_mul_left h6 (by positivity)
  have hlim : Tendsto (fun k : ℕ => Y * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul Y
  refine le_antisymm (ge_of_tendsto' hlim fun k => (hanti ?_).trans (key k)) (h0 M)
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  nlinarith

end PlanarDrift
