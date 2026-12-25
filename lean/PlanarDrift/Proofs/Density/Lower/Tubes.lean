module

public import PlanarDrift.Statements.Density.Disk
public import PlanarDrift.Proofs.Bg.Basic.Disk
public import PlanarDrift.Proofs.Closing.Model1

/-! The rectangles `tubeDomain d x` of Lemma 10.2 at the distances `d₀ / 32^i`, §10.2: the
events `𝒲_d(x)` at different distances of this sequence are independent. Elementary geometry of the
sets `U`, `K`, `K'` of §10.1. -/

public section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal

namespace PlanarDrift.DensLower

theorem isOpen_tubeDomain (d : ℝ) (x : Plane) : IsOpen (tubeDomain d x) := by
  have h : tubeDomain d x = {y | d / 4 < y 0 - x 0} ∩ ({y | y 0 - x 0 < 6 * d} ∩
      {y | |y 1 - x 1| < d}) := rfl
  rw [h]
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))

theorem abs_apply_sub_le (y z : Plane) (i : Fin 2) : |y i - z i| ≤ dist y z := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (y - z) i

theorem tubeDomain_subset_ball {d : ℝ} (hd : 0 < d) (x : Plane) :
    tubeDomain d x ⊆ ball x (8 * d) := by
  rintro y ⟨h1, h2, h3⟩
  rw [mem_ball, dist_eq_norm]
  have h := norm_le_abs_add (y - x)
  have h4 : |(y - x) 0| < 6 * d := by
    rw [abs_lt]; exact ⟨by simp only [PiLp.sub_apply]; linarith, by simpa using h2⟩
  have h5 : |(y - x) 1| < d := by simpa using h3
  linarith

theorem isBounded_tubeDomain {d : ℝ} (hd : 0 < d) (x : Plane) :
    Bornology.IsBounded (tubeDomain d x) :=
  isBounded_ball.subset (tubeDomain_subset_ball hd x)

/-- The point `x + t e₁`. -/
theorem add_single_apply (x : Plane) (t : ℝ) :
    (x + EuclideanSpace.single 0 t : Plane) 0 = x 0 + t ∧
      (x + EuclideanSpace.single 0 t : Plane) 1 = x 1 := by
  constructor <;> simp

/-- Disks with centres on the axis of the rectangle. -/
theorem ball_subset_tubeDomain {d t ρ : ℝ} (x : Plane) (h1 : d / 4 ≤ t - ρ) (h2 : t + ρ ≤ 6 * d)
    (h3 : ρ ≤ d) : ball (x + EuclideanSpace.single 0 t) ρ ⊆ tubeDomain d x := by
  intro y hy
  obtain ⟨e0, e1⟩ := add_single_apply x t
  have a := (abs_apply_sub_le y _ 0).trans_lt (mem_ball.1 hy)
  have b := (abs_apply_sub_le y _ 1).trans_lt (mem_ball.1 hy)
  rw [e0, abs_lt] at a
  rw [e1] at b
  exact ⟨by linarith [a.1], by linarith [a.2], by linarith⟩

theorem tubeTarget_subset {d : ℝ} (hd : 0 < d) (x : Plane) : tubeTarget d x ⊆ tubeDomain d x :=
  ball_subset_tubeDomain x (by linarith) (by linarith) (by linarith)

theorem tubeStart_subset {d : ℝ} (hd : 0 < d) (x : Plane) : tubeStart d x ⊆ tubeDomain d x :=
  ball_subset_tubeDomain x (by linarith) (by linarith) (by linarith)

theorem one_le_dist_tubeDomain {d d' : ℝ} (x : Plane) (h : 32 * d' ≤ d) (hd : 16 ≤ d) {y z : Plane}
    (hy : y ∈ tubeDomain d x) (hz : z ∈ tubeDomain d' x) : 1 ≤ dist y z := by
  refine le_trans ?_ (abs_apply_sub_le y z 0)
  refine le_trans ?_ (le_abs_self _)
  linarith [hy.1, hz.2.1]

/-- §10.2: `d_{i'} ≤ d_i / 32` for `i < i'`. -/
theorem scale_le {d₀ : ℝ} (hd : 0 ≤ d₀) {i j : ℕ} (h : i < j) :
    32 * (d₀ / 32 ^ j) ≤ d₀ / 32 ^ i := by
  have h1 : (32 : ℝ) ^ (i + 1) ≤ 32 ^ j := pow_le_pow_right₀ (by norm_num) h
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 32 * d₀ * 32 ^ i = d₀ * 32 ^ (i + 1) := by ring
    _ ≤ d₀ * 32 ^ j := by gcongr

/-- §10.2: the events `𝒲_{d_i}(x)`, `d_i = d₀ / 32^i ≥ 16`, are independent, so all of them fail
with a probability which is at most a power. -/
theorem measure_all_fail_le {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}
    (hμ : IsDriftLaw μ Q) {η γ d₀ : ℝ} {x : Plane} (hd₀ : 0 ≤ d₀) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 16 ≤ d₀ / 32 ^ i)
    (hW : ∀ i ∈ s, MeasurableSet[Drift.sigma (tubeDomain (d₀ / 32 ^ i) x)]
      (tubeEvent η γ (d₀ / 32 ^ i) x)) {q : ℝ≥0∞}
    (hq : ∀ i ∈ s, μ (tubeEvent η γ (d₀ / 32 ^ i) x)ᶜ ≤ q) :
    μ {b | ∀ i ∈ s, b ∉ tubeEvent η γ (d₀ / 32 ^ i) x} ≤ q ^ s.card := by
  have h := (Drift.Independent.proof μ Q hμ s (fun i => tubeDomain (d₀ / 32 ^ (i : ℕ)) x)
    (fun i => isOpen_tubeDomain _ x) fun i j hij y hy z hz => by
      rcases lt_or_gt_of_ne fun h => hij (Subtype.ext h) with h | h
      · exact one_le_dist_tubeDomain x (scale_le hd₀ h) (hs i i.2) hy hz
      · rw [dist_comm]
        exact one_le_dist_tubeDomain x (scale_le hd₀ h) (hs j j.2) hz hy).1
  have h2 := h.meas_iInter (s := fun i : s => (tubeEvent η γ (d₀ / 32 ^ (i : ℕ)) x)ᶜ)
    fun i => (hW i i.2).compl
  have e : {b | ∀ i ∈ s, b ∉ tubeEvent η γ (d₀ / 32 ^ i) x} =
      ⋂ i : s, (tubeEvent η γ (d₀ / 32 ^ (i : ℕ)) x)ᶜ := by
    ext b; simp
  rw [e, h2]
  calc _ ≤ ∏ _i : s, q := Finset.prod_le_prod fun i _ => hq i i.2
    _ = _ := by simp

end PlanarDrift.DensLower
