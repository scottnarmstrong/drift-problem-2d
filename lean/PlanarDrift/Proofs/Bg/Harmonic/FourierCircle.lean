module

public import PlanarDrift.Statements.Bg.Harmonic
public import PlanarDrift.Proofs.Bg.Harmonic.FourierSeries
public import PlanarDrift.Proofs.Bg.Harmonic.MaxPrinciple
public import PlanarDrift.Proofs.Bg.Harmonic.RingMean

/-! `Bg.FourierCircle` (§8.5): a nonnegative almost harmonic function on an annulus, with two
averages almost one, is close to one on the unit circle. The mean over circles is almost affine in
`log |x|` (`RingMean.lean`); the other Fourier coefficients are at most the mean in absolute value,
and the maximum principle for `y'' = j² y + O(ε)` makes them small at `|x| = 1`. In the disk the
bound extends by the maximum principle for `h ± ε|x|²/4`. -/

public section

open MeasureTheory Set Filter Topology
open scoped Real Laplacian

namespace PlanarDrift.Harmonic

variable {N ε : ℝ} {ψ h : Plane → ℝ}

/-- The annulus of the statement. -/
@[expose] def annulus (N : ℝ) : Set Plane := {x | 1 / N < ‖x‖ ∧ ‖x‖ < N}

theorem isOpen_annulus (N : ℝ) : IsOpen (annulus N) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The norm of a point in logarithmic polar coordinates about `0`. -/
theorem norm_pt (x θ : ℝ) : ‖pt 0 x θ‖ = Real.exp x := by
  rw [pt, zero_add, norm_smul, norm_ang, mul_one, Real.norm_of_nonneg (Real.exp_pos x).le]

/-- Logarithmic polar coordinates of the annulus. -/
theorem pt_mem (hN : 0 < N) {x : ℝ} (hx : x ∈ Ioo (-Real.log N) (Real.log N)) (θ : ℝ) :
    pt 0 x θ ∈ annulus N := by
  refine ⟨?_, ?_⟩
  · rw [norm_pt, one_div, ← Real.exp_log hN, ← Real.exp_neg]
    exact Real.exp_lt_exp.2 hx.1
  · rw [norm_pt]
    exact (Real.lt_log_iff_exp_lt hN).1 hx.2

/-- The source of the equation of a Fourier coefficient on circles is small. -/
theorem abs_source_le (hN : 0 < N) (hΔ : ∀ x ∈ annulus N, |Δ h x| ≤ ε) (j : ℤ)
    (α : ℝ) {x : ℝ} (hx : x ∈ Ioo (-Real.log N) (Real.log N)) :
    |Real.exp x ^ 2 * ∫ θ in (-π)..π, Real.cos (j * θ - α) * Δ h (pt 0 x θ)| ≤
      2 * π * (N ^ 2 * ε) := by
  have h1 : |∫ θ in (-π)..π, Real.cos (j * θ - α) * Δ h (pt 0 x θ)| ≤ ε * (2 * π) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (C := ε)
      (f := fun θ => Real.cos (j * θ - α) * Δ h (pt 0 x θ)) fun θ _ => by
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans ?_
        exact hΔ _ (pt_mem hN hx θ)
    rwa [sub_neg_eq_add, ← two_mul, abs_of_pos Real.two_pi_pos] at this
  have h2 : Real.exp x < N := (Real.lt_log_iff_exp_lt hN).1 hx.2
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h3 : Real.exp x ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (Real.exp_pos x).le h2.le 2
  exact (mul_le_mul h3 h1 (abs_nonneg _) (sq_nonneg N)).trans_eq (by ring)

/-- The constant for the annulus. -/
private noncomputable def cst (N : ℝ) : ℝ :=
  (3 + 4 * Real.log N) * (1 + N ^ 2) + N ^ 2 * Real.log N ^ 2

private theorem annulus_bound (hN : 8 ≤ N) (hψ : IsTest {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1} ψ)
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

/-- The Laplacian of a multiple of `|x|²`. -/
theorem laplacian_norm_sq (c : ℝ) (x : Plane) :
    Δ (fun z : Plane => c * ‖z‖ ^ 2) x = 4 * c := by
  have e1 : (fderiv ℝ fun z : Plane => c * ‖z‖ ^ 2) = fun z => (2 * c) • innerSL ℝ z := by
    funext z
    rw [((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul c).fderiv, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    congr 1
    push_cast; ring
  have e2 : ∀ v : Plane, fderiv ℝ (fun z : Plane => (2 * c) • innerSL ℝ z) x v v =
      2 * c * ‖v‖ ^ 2 := fun v => by
    have : HasFDerivAt (fun z : Plane => (2 * c) • innerSL ℝ z) ((2 * c) • innerSL ℝ (E := Plane))
        x := ((innerSL ℝ (E := Plane)).hasFDerivAt).const_smul (2 * c)
    rw [this.fderiv]
    change 2 * c * inner ℝ v v = _
    rw [real_inner_self_eq_norm_sq]
  rw [Basic.laplacian_eq_sum, e1]
  simp only [e2, Fin.sum_univ_two]
  simp
  ring

/-- From the unit circle to the unit disk. -/
theorem disk_bound {V : Set Plane} (hV : IsOpen V) (hsub : Metric.closedBall 0 1 ⊆ V)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f V) (hε : 0 ≤ ε) (hΔ : ∀ x, ‖x‖ < 1 → |Δ f x| ≤ ε)
    {K : ℝ} (hK : ∀ x, ‖x‖ = 1 → f x ≤ K) {x : Plane} (hx : ‖x‖ ≤ 1) : f x ≤ K + ε / 4 := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hq : ContDiff ℝ 2 fun z : Plane => (ε / 4 + δ) * ‖z‖ ^ 2 :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have h1 := le_of_laplacian_pos (f := fun z => f z + (ε / 4 + δ) * ‖z‖ ^ 2) (K := K + ε / 4 + δ)
    hV hsub (hf.add hq.contDiffOn) (fun z hz => ?_) (fun z hz => ?_) hx
  · have : 0 ≤ (ε / 4 + δ) * ‖x‖ ^ 2 := by positivity
    linarith
  · have hzV : V ∈ 𝓝 z := hV.mem_nhds (hsub (mem_closedBall_zero_iff.2 hz.le))
    have h2 := (hf.contDiffAt hzV).laplacian_add hq.contDiffAt
    rw [laplacian_norm_sq] at h2
    have h3 := (abs_le.1 (hΔ z hz)).1
    refine lt_of_lt_of_eq ?_ h2.symm
    linarith
  · have := hK z hz
    simp only [hz]
    linarith

end PlanarDrift.Harmonic

namespace PlanarDrift

open Harmonic

/-- Almost harmonic functions near the unit circle and in the unit disk, §8.5. -/
theorem Bg.FourierCircle.proof : Bg.FourierCircle.Stmt := by
  intro N ψ hN hψ hψ0 hrad hψ1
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

end PlanarDrift
