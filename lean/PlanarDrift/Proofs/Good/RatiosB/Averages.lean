module

public import PlanarDrift.Proofs.Bg.Harmonic.RingMean
public import PlanarDrift.Statements.Good.Ratios
public import PlanarDrift.Proofs.Bg.Spaces.Test

/-! Section 8, tools for `Good.Ring` (§8.5): integrals against the probability densities
`ψ_s` of `Good.RingDensity`, in units of `s`. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift.RatiosB

variable {A : Set Plane} {ψ u v : Plane → ℝ} {m ε : ℝ}

/-- A lower bound for an average. -/
theorem le_average (hA : IsOpen A) (hψ : IsTest A ψ) (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∫ x, ψ x = 1)
    (hu : ContinuousOn u A) (h : ∀ x ∈ A, m ≤ u x) : m ≤ ∫ x, u x * ψ x := by
  have i0 : Integrable ψ := hψ.contDiff.continuous.integrable_of_hasCompactSupport hψ.compact
  have e : ∫ x, m * ψ x = m := by rw [integral_const_mul, h1, mul_one]
  rw [← e]
  refine integral_mono (i0.const_mul m) (Harmonic.integrable_mul_test hA hu hψ) fun x => ?_
  by_cases hx : x ∈ A
  · exact mul_le_mul_of_nonneg_right (h x hx) (h0 x)
  · simp only [hψ.eq_zero_of_notMem hx, mul_zero, le_refl]

/-- The averages of two functions which are close to each other. -/
theorem abs_average_sub_le (hA : IsOpen A) (hψ : IsTest A ψ) (h0 : ∀ x, 0 ≤ ψ x)
    (h1 : ∫ x, ψ x = 1) (hu : ContinuousOn u A) (hv : ContinuousOn v A)
    (h : ∀ x ∈ A, |u x - v x| ≤ ε) : |(∫ x, u x * ψ x) - ∫ x, v x * ψ x| ≤ ε := by
  have iu := Harmonic.integrable_mul_test hA hu hψ
  have iv := Harmonic.integrable_mul_test hA hv hψ
  have e : (∫ x, u x * ψ x) - ∫ x, v x * ψ x = ∫ x, (u x - v x) * ψ x := by
    rw [← integral_sub iu iv]
    simp only [sub_mul]
  have e' : ∫ x, (v x - u x) * ψ x = -∫ x, (u x - v x) * ψ x := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have h2 := le_average hA hψ h0 h1 (u := fun x => u x - v x) (hu.sub hv)
    (m := -ε) fun x hx => (abs_le.1 (h x hx)).1
  have h3 := le_average hA hψ h0 h1 (u := fun x => v x - u x) (hv.sub hu)
    (m := -ε) fun x hx => by
    linarith [(abs_le.1 (h x hx)).2]
  rw [e'] at h3
  rw [e]
  exact abs_le.2 ⟨h2, by linarith⟩

/-- `ψ_{τs}(sx) = s⁻² ψ_τ(x)`. -/
theorem ringDensity_mul {s : ℝ} (hs : 0 < s) (τ : ℝ) (x : Plane) :
    ringDensity (τ * s) (s • x) = (s ^ 2)⁻¹ * ringDensity τ x := by
  have e : (τ * s)⁻¹ • s • x = τ⁻¹ • x := by
    rw [smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  rw [ringDensity, ringDensity, e, mul_pow, mul_inv]
  ring

/-- Averages in units of `s`. -/
theorem integral_ringDensity {s : ℝ} (hs : 0 < s) (τ : ℝ) (a : Plane) (F : Plane → ℝ) :
    ∫ y, F y * ringDensity (τ * s) (y - a) = ∫ x, F (a + s • x) * ringDensity τ x := by
  have h1 : ∫ y, F y * ringDensity (τ * s) (y - a) =
      ∫ y, F (a + y) * ringDensity (τ * s) y := by
    rw [← integral_add_left_eq_self (fun y => F y * ringDensity (τ * s) (y - a)) a]
    simp only [add_sub_cancel_left]
  have h2 := Measure.integral_comp_smul (volume : Measure Plane)
    (fun y => F (a + y) * ringDensity (τ * s) y) s
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ringDensity_mul hs] at h2
  rw [abs_of_pos (by positivity)] at h2
  have h3 : ∫ x, F (a + s • x) * ((s ^ 2)⁻¹ * ringDensity τ x) =
      (s ^ 2)⁻¹ * ∫ x, F (a + s • x) * ringDensity τ x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [h3] at h2
  rw [h1]
  exact (mul_left_cancel₀ (by positivity) h2).symm

/-- A number whose logarithm is small is close to one. -/
theorem abs_sub_one_le_of_log {q : ℝ} (hq : 0 < q) (hε : ε ≤ 1) (h : |Real.log q| ≤ ε) :
    |q - 1| ≤ 2 * ε := by
  have h1 := Real.abs_exp_sub_one_le (h.trans hε)
  rw [Real.exp_log hq] at h1
  linarith

end PlanarDrift.RatiosB
