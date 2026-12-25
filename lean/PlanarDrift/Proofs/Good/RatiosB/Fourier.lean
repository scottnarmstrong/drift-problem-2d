module

public import PlanarDrift.Proofs.Bg.Harmonic.FourierCircle

/-! `Bg.FourierCircle` for `N ≥ 5` instead of `N ≥ 8` (§8.5). `Good.Ring` needs it for
`N' = N - 1/2` with `N ≥ 8`, and the statement `Bg.FourierCircle.Stmt` has `8 ≤ N'`. The proof is
that of `Proofs/Bg/Harmonic/FourierCircle.lean`; it uses `4 ≤ N - 1` only. -/

public section

open MeasureTheory Set Filter Topology
open scoped Real Laplacian

namespace PlanarDrift.RatiosB

open Harmonic

variable {N ε : ℝ} {ψ h : Plane → ℝ}

/-- The constant for the annulus. -/
private noncomputable def cst (N : ℝ) : ℝ :=
  (3 + 4 * Real.log N) * (1 + N ^ 2) + N ^ 2 * Real.log N ^ 2

private theorem annulus_bound (hN : 5 ≤ N) (hψ : IsTest {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1} ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hrad : ∀ x y, ‖x‖ = ‖y‖ → ψ x = ψ y) (hψ1 : ∫ x, ψ x = 1)
    (hε : 0 ≤ ε) (h1 : |(∫ x, h x * ψ x) - 1| ≤ ε)
    (h2 : |(∫ x, h x * (ψ ((2 : ℝ)⁻¹ • x) / 4)) - 1| ≤ ε) (hh : ContDiffOn ℝ 2 h (annulus N))
    (hb : ∀ x ∈ annulus N, 0 ≤ h x ∧ |Δ h x| ≤ ε) {x : Plane} (hx : ‖x‖ = 1) :
    |h x - 1| ≤ 4 / (N - 1) +
      (3 * (1 + N ^ 2) + cst N + N ^ 2 * ∑' n : ℤ, 1 / (n : ℝ) ^ 2) * ε := by
  have hN0 : 0 < N := by linarith
  have hπ : (0 : ℝ) < 2 * π := Real.two_pi_pos
  set L := Real.log N with hLdef
  have hlogL : Real.log 2 < L := Real.log_lt_log two_pos (by linarith)
  have hL : 0 < L := (Real.log_pos one_lt_two).trans hlogL
  have h0L : (0 : ℝ) ∈ Ioo (-L) L := ⟨by linarith, hL⟩
  have hmem : ∀ x ∈ Ioo (-L) L, ∀ θ, pt 0 x θ ∈ annulus N := fun x hx θ => pt_mem hN0 hx θ
  have hd := fun (j : ℤ) (α : ℝ) (x : ℝ) (hx : x ∈ Ioo (-L) L) =>
    hasDerivAt_coeff (isOpen_annulus N) hh isOpen_Ioo hmem j α hx
  have hdd := fun (j : ℤ) (α : ℝ) (x : ℝ) (hx : x ∈ Ioo (-L) L) =>
    hasDerivAt_coeffD (isOpen_annulus N) hh isOpen_Ioo hmem j α hx
  have hsrc := fun (j : ℤ) (α : ℝ) (x : ℝ) (hx : x ∈ Ioo (-L) L) =>
    abs_source_le hN0 (fun x hx => (hb x hx).2) j α hx
  -- the mean over circles
  have hT : ∀ x, |x| < L → |coeff h 0 0 0 x - (coeff h 0 0 0 0 + coeffD h 0 0 0 0 * x)| ≤
      2 * π * (N ^ 2 * ε) * x ^ 2 := fun x hx =>
    abs_taylor_le (hd 0 0) (hdd 0 0) (fun x hx => by simpa using hsrc 0 0 x hx) hx
  have hset : {x : Plane | Real.exp (-L) < ‖x‖ ∧ ‖x‖ < Real.exp L} = annulus N := by
    rw [annulus, Real.exp_neg, hLdef, Real.exp_log hN0, one_div]
  have hmean := fun (x : ℝ) (hx : |x| < L) => mean_bounds (κ := N ^ 2 * ε) hlogL (by positivity) hε
    hψ hψ0 hrad hψ1 (hset ▸ hh.continuousOn)
    (fun x hx => (hd 0 0 x hx).continuousAt.continuousWithinAt) hT h1 h2 hx
  set A := 1 + cst N * ε with hA
  have hmeanA : ∀ x ∈ Ioo (-L) L, coeff h 0 0 0 x ≤ 2 * π * A := fun x hx => by
    have := (hmean x (abs_lt.2 hx)).2
    rw [inv_mul_le_iff₀ hπ] at this
    refine this.trans_eq ?_
    rw [hA, cst]; ring
  have hhc : ∀ x ∈ Ioo (-L) L, Continuous fun θ => h (pt 0 x θ) := fun x hx =>
    hh.continuousOn.comp_continuous ((continuous_pt 0).comp (Continuous.prodMk_right x)) (hmem x hx)
  have hle : ∀ (j : ℤ) (α : ℝ), ∀ x ∈ Ioo (-L) L, coeff h 0 j α x ≤ 2 * π * A := by
    intro j α x hx
    refine le_trans ?_ (hmeanA x hx)
    have hπ' : -π ≤ π := by linarith
    refine intervalIntegral.integral_mono_on hπ' ?_ ?_ fun θ _ => ?_
    · exact ((by fun_prop : Continuous fun θ : ℝ => Real.cos (j * θ - α)).mul
        (hhc x hx)).intervalIntegrable _ _
    · exact ((by fun_prop : Continuous fun θ : ℝ => Real.cos (((0 : ℤ) : ℝ) * θ - 0)).mul
        (hhc x hx)).intervalIntegrable _ _
    · have h3 := (hb _ (hmem x hx θ)).1
      simpa using mul_le_mul_of_nonneg_right (Real.cos_le_one (j * θ - α)) h3
  have hA0 : 0 ≤ A := by rw [hA, cst]; positivity
  -- the other coefficients on the unit circle
  have hcoef : ∀ j : ℤ, j ≠ 0 → ∀ α, ∫ θ in (-π)..π, Real.cos (j * θ - α) * h (pt 0 0 θ) ≤
      2 * π * (2 * A * (1 / N) ^ j.natAbs + N ^ 2 * ε * (1 / (j : ℝ) ^ 2)) := by
    intro j hj α
    have hj0 : 0 < |(j : ℝ)| := abs_pos.2 (by exact_mod_cast hj)
    have h3 := le_of_deriv2 (L := L) (j := |(j : ℝ)|) hL hj0 (hd j α)
      (fun x hx => by rw [sq_abs]; exact hdd j α x hx) (hsrc j α) (hle j α)
    refine h3.trans ?_
    have e1 : Real.exp (|(j : ℝ)| * L) = N ^ j.natAbs := by
      have : |(j : ℝ)| = (j.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [this, Real.exp_nat_mul, hLdef, Real.exp_log hN0]
    have h4 : N ^ j.natAbs / 2 ≤ Real.cosh (|(j : ℝ)| * L) := by
      rw [← e1, Real.cosh_eq]
      linarith [Real.exp_pos (-(|(j : ℝ)| * L))]
    have h5 : 2 * π * A / Real.cosh (|(j : ℝ)| * L) ≤ 2 * π * (2 * A * (1 / N) ^ j.natAbs) := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h4).trans_eq ?_
      rw [one_div_pow]; field_simp
    rw [sq_abs]
    refine (add_le_add_left h5 _).trans_eq ?_
    ring
  -- the Fourier series
  obtain ⟨θ, _, hθ⟩ := exists_angle x
  have hxθ : x = pt 0 0 θ := by rw [pt, Real.exp_zero, one_smul, zero_add, hθ, hx, one_smul]
  have hper : Function.Periodic (fun θ => h (pt 0 0 θ)) (2 * π) := fun θ => by
    simp only [pt, ang_add_two_pi]
  have hq1 : 1 / N < 1 := by rw [div_lt_one hN0]; linarith
  have h6 := abs_sub_mean_le (hhc 0 h0L) hper (by positivity) hq1 hcoef θ
  have h7 := (hmean 0 (by simpa using hL)).1
  have e2 : coeff h 0 0 0 0 = ∫ θ in (-π)..π, h (pt 0 0 θ) := by simp [coeff]
  rw [e2] at h7
  rw [hxθ]
  have hN1 : N - 1 ≠ 0 := by linarith
  have e3 : 1 / N / (1 - 1 / N) = 1 / (N - 1) := by field_simp
  have e4 : 2 * (2 * A) * (1 / (N - 1)) = 4 / (N - 1) + 4 / (N - 1) * (cst N * ε) := by
    rw [hA]; ring
  rw [e3, e4] at h6
  have h8 : 4 / (N - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h9 : 0 ≤ cst N * ε := by rw [cst]; positivity
  have h10 := mul_le_mul_of_nonneg_right h8 h9
  have h11 := abs_sub_le (h (pt 0 0 θ)) ((2 * π)⁻¹ * ∫ θ in (-π)..π, h (pt 0 0 θ)) 1
  linarith

/-- Almost harmonic functions near the unit circle and in the unit disk, §8.5. -/
theorem fourierCircle_of_five_le (N : ℝ) (ψ : Plane → ℝ) (hN : 5 ≤ N)
    (hψ : IsTest {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1} ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → ψ x = ψ y) (hψ1 : ∫ x, ψ x = 1) :
    ∃ C : ℝ, ∀ (ε : ℝ) (h : Plane → ℝ), 0 ≤ ε →
      |(∫ x, h x * ψ x) - 1| ≤ ε → |(∫ x, h x * (ψ ((2 : ℝ)⁻¹ • x) / 4)) - 1| ≤ ε →
      (ContDiffOn ℝ 2 h {x | 1 / N < ‖x‖ ∧ ‖x‖ < N} →
        (∀ x, 1 / N < ‖x‖ → ‖x‖ < N → 0 ≤ h x ∧ |Δ h x| ≤ ε) →
        ∀ x, ‖x‖ = 1 → |h x - 1| ≤ 4 / (N - 1) + C * ε) ∧
      (ContDiffOn ℝ 2 h (Metric.ball 0 N) → (∀ x, ‖x‖ < N → 0 ≤ h x ∧ |Δ h x| ≤ ε) →
        ∀ x, ‖x‖ ≤ 1 → |h x - 1| ≤ 4 / (N - 1) + C * ε) := by
  set C := 3 * (1 + N ^ 2) + cst N + N ^ 2 * ∑' n : ℤ, 1 / (n : ℝ) ^ 2 with hC
  refine ⟨C + 1 / 4, fun ε h hε h1 h2 => ⟨fun hh hb x hx => ?_, fun hh hb x hx => ?_⟩⟩
  · have h3 := annulus_bound hN hψ hψ0 hrad hψ1 hε h1 h2 hh (fun x hx => hb x hx.1 hx.2) hx
    linarith
  · have hsub : annulus N ⊆ Metric.ball 0 N := fun z hz => mem_ball_zero_iff.2 hz.2
    have hcirc : ∀ x, ‖x‖ = 1 → |h x - 1| ≤ 4 / (N - 1) + C * ε := fun x hx =>
      annulus_bound hN hψ hψ0 hrad hψ1 hε h1 h2 (hh.mono hsub) (fun x hx => hb x hx.2) hx
    have hV : Metric.closedBall (0 : Plane) 1 ⊆ Metric.ball 0 N :=
      Metric.closedBall_subset_ball (by linarith)
    have hΔ : ∀ x, ‖x‖ < 1 → |Δ h x| ≤ ε := fun x hx => (hb x (by linarith)).2
    have h3 := disk_bound (K := 1 + (4 / (N - 1) + C * ε)) Metric.isOpen_ball hV hh hε hΔ
      (fun z hz => by linarith [(abs_le.1 (hcirc z hz)).2]) hx
    have h4 := disk_bound (f := -h) (K := -1 + (4 / (N - 1) + C * ε)) Metric.isOpen_ball hV hh.neg
      hε (fun z hz => by
        rw [InnerProductSpace.laplacian_neg, Pi.neg_apply, abs_neg]; exact hΔ z hz)
      (fun z hz => by rw [Pi.neg_apply]; linarith [(abs_le.1 (hcirc z hz)).1]) hx
    rw [Pi.neg_apply] at h4
    exact abs_le.2 ⟨by linarith, by linarith⟩

end PlanarDrift.RatiosB
