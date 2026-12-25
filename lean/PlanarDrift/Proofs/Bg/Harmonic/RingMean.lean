module

public import PlanarDrift.Proofs.Bg.Harmonic.LogPolar
public import PlanarDrift.Defs.Sobolev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The mean of an almost harmonic function over circles, if its averages against the radial
functions `ψ` and `ψ(·/2)/4` are almost one. For `Bg.FourierCircle` (§8.5). -/

public section

open MeasureTheory Set Filter Topology
open scoped Real Laplacian

namespace PlanarDrift.Harmonic

/-- The annulus which contains the support of `ψ`. -/
@[expose] def ring : Set Plane := {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1}

/-- Taylor's formula with a bound of the second derivative. -/
theorem abs_taylor_le {L K : ℝ} {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo (-L) L, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (-L) L, HasDerivAt f' (f'' x) x)
    (hK : ∀ x ∈ Ioo (-L) L, |f'' x| ≤ K) {x : ℝ} (hx : |x| < L) :
    |f x - (f 0 + f' 0 * x)| ≤ K * x ^ 2 := by
  have hL : 0 < L := (abs_nonneg x).trans_lt hx
  have h0 : (0 : ℝ) ∈ Ioo (-L) L := ⟨by linarith, hL⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 h0)
  have h1 : ∀ t ∈ Ioo (-L) L, |f' t - f' 0| ≤ K * |t| := fun t ht => by
    have := (convex_Ioo (-L) L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hf' s hs).hasDerivWithinAt) (fun s hs => hK s hs) h0 ht
    simpa using this
  set r := |x| with hr
  have hsub : ∀ t ∈ Icc (-r) r, t ∈ Ioo (-L) L := fun t ht =>
    ⟨by linarith [ht.1], ht.2.trans_lt hx⟩
  have hd : ∀ t ∈ Icc (-r) r, HasDerivWithinAt (fun t => f t - f' 0 * t) (f' t - f' 0)
      (Icc (-r) r) t := fun t ht => by
    have := (hf t (hsub t ht)).sub ((hasDerivAt_id t).const_mul (f' 0))
    rw [mul_one] at this
    exact this.hasDerivWithinAt
  have h2 := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (C := K * r) (fun t ht => (h1 t (hsub t ht)).trans
      (mul_le_mul_of_nonneg_left (abs_le.2 ht) hK0))
    (x := 0) (y := x) ⟨by linarith [abs_nonneg x], abs_nonneg x⟩ (abs_le.1 le_rfl)
  simp only [Real.norm_eq_abs, mul_zero, sub_zero, ← hr] at h2
  calc |f x - (f 0 + f' 0 * x)| = |f x - f' 0 * x - f 0| := by ring_nf
    _ ≤ K * r * r := h2
    _ = K * x ^ 2 := by rw [mul_assoc, hr, abs_mul_abs_self, sq]

theorem integrable_mul_test {V : Set Plane} {g ψ : Plane → ℝ} (hV : IsOpen V)
    (hg : ContinuousOn g V) (hψ : IsTest V ψ) : Integrable fun x => g x * ψ x := by
  have hc : Continuous fun x => g x * ψ x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ V
    · exact (hg.continuousAt (hV.mem_nhds hx)).mul hψ.contDiff.continuous.continuousAt
    · have h0 : ψ =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hψ.support h)
      have h1 : (fun x => g x * ψ x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [h0] with z hz
        rw [hz, Pi.zero_apply, mul_zero]
      exact continuousAt_const.congr h1.symm
  exact hc.integrable_of_hasCompactSupport hψ.compact.mul_left

theorem isOpen_ring : IsOpen ring :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

variable {ψ : Plane → ℝ}

theorem test_eq_zero (hψ : IsTest ring ψ) {x : Plane} (hx : x ∉ ring) : ψ x = 0 := by
  by_contra h
  exact hx (hψ.support (subset_tsupport _ h))

/-- The integral against a radial function through the means over circles. -/
theorem integral_mul_radial (hψ : IsTest ring ψ) (hrad : ∀ x y, ‖x‖ = ‖y‖ → ψ x = ψ y)
    {h : Plane → ℝ} (hh : ContinuousOn h ring)
    (hm : ContinuousOn (fun x : Plane => coeff h 0 0 0 (Real.log ‖x‖)) ring) :
    ∫ x, h x * ψ x = ∫ x, (2 * π)⁻¹ * coeff h 0 0 0 (Real.log ‖x‖) * ψ x := by
  rw [integral_polar (integrable_mul_test isOpen_ring hh hψ) 0,
    integral_polar (integrable_mul_test isOpen_ring (hm.const_mul _) hψ) 0]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have hn : ∀ θ, ‖r • ang θ‖ = r := fun θ => by
    rw [norm_smul, norm_ang, mul_one, Real.norm_of_nonneg hr.le]
  have hψr : ∀ θ, ψ (r • ang θ) = ψ (r • ang 0) := fun θ => hrad _ _ (by rw [hn, hn])
  simp only [zero_add, hn, hψr, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const, smul_eq_mul]
  have e : coeff h 0 0 0 (Real.log r) = ∫ θ in (-π)..π, h (r • ang θ) := by
    simp [coeff, pt, Real.exp_log hr]
  rw [e]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- Averages of a function which is almost affine in `log |x|`. -/
theorem abs_average_le (hψ : IsTest ring ψ) (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∫ x, ψ x = 1)
    {p : Plane → ℝ} {a b κ : ℝ} (hp : ContinuousOn p ring)
    (h : ∀ x ∈ ring, |p x - (a + b * Real.log ‖x‖)| ≤ κ) :
    |(∫ x, p x * ψ x) - (a + b * ∫ x, Real.log ‖x‖ * ψ x)| ≤ κ := by
  have hlog : ContinuousOn (fun x : Plane => Real.log ‖x‖) ring :=
    continuous_norm.continuousOn.log fun x hx => by linarith [hx.1]
  have i0 : Integrable ψ := hψ.contDiff.continuous.integrable_of_hasCompactSupport hψ.compact
  have i1 := integrable_mul_test isOpen_ring hp hψ
  have i2 := integrable_mul_test isOpen_ring hlog hψ
  have i3 : Integrable fun x => a * ψ x + b * (Real.log ‖x‖ * ψ x) :=
    (i0.const_mul a).add (i2.const_mul b)
  have e : (∫ x, p x * ψ x) - (a + b * ∫ x, Real.log ‖x‖ * ψ x) =
      ∫ x, (p x * ψ x - (a * ψ x + b * (Real.log ‖x‖ * ψ x))) := by
    rw [integral_sub i1 i3, integral_add (i0.const_mul a) (i2.const_mul b), integral_const_mul,
      integral_const_mul, h1, mul_one]
  rw [e, ← mul_one κ, ← h1, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i0.const_mul κ) (.of_forall fun x => ?_)
  by_cases hx : x ∈ ring
  · rw [show p x * ψ x - (a * ψ x + b * (Real.log ‖x‖ * ψ x)) =
      (p x - (a + b * Real.log ‖x‖)) * ψ x by ring, norm_mul, Real.norm_of_nonneg (h0 x)]
    exact mul_le_mul_of_nonneg_right (h x hx) (h0 x)
  · simp [test_eq_zero hψ hx]

/-- The two averages determine an almost affine function: `m₀` is the mean over the unit circle. -/
theorem mean_bounds {L ε κ : ℝ} (hL : Real.log 2 < L) {h : Plane → ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (hψ : IsTest ring ψ) (hψ0 : ∀ x, 0 ≤ ψ x) (hrad : ∀ x y, ‖x‖ = ‖y‖ → ψ x = ψ y)
    (hψ1 : ∫ x, ψ x = 1) (hh : ContinuousOn h {x | Real.exp (-L) < ‖x‖ ∧ ‖x‖ < Real.exp L})
    {m' : ℝ → ℝ} (hc : ContinuousOn (coeff h 0 0 0) (Ioo (-L) L))
    (hT : ∀ x, |x| < L →
      |coeff h 0 0 0 x - (coeff h 0 0 0 0 + m' 0 * x)| ≤ 2 * π * κ * x ^ 2)
    (h1 : |(∫ x, h x * ψ x) - 1| ≤ ε)
    (h2 : |(∫ x, h x * (ψ ((2 : ℝ)⁻¹ • x) / 4)) - 1| ≤ ε) {x : ℝ} (hx : |x| < L) :
    |(2 * π)⁻¹ * coeff h 0 0 0 0 - 1| ≤ 3 * (ε + κ) ∧
      (2 * π)⁻¹ * coeff h 0 0 0 x ≤ 1 + (3 + 4 * L) * (ε + κ) + κ * L ^ 2 := by
  have hπ : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hl1 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog : ∀ x ∈ ring, -Real.log 2 < Real.log ‖x‖ ∧ Real.log ‖x‖ < 0 := fun x hx => by
    have h3 : (0 : ℝ) < 1 / 2 := by norm_num
    refine ⟨?_, Real.log_neg (h3.trans hx.1) hx.2⟩
    have := Real.log_lt_log h3 hx.1
    rwa [one_div, Real.log_inv] at this
  have hlogc : ContinuousOn (fun x : Plane => Real.log ‖x‖) ring :=
    continuous_norm.continuousOn.log fun x hx => by linarith [hx.1]
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have hL2 : 2 < Real.exp L := hexp2 ▸ Real.exp_lt_exp.2 hL
  have hL3 : Real.exp (-L) < 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ two_pos hL2
  -- the first average
  have c1 : ContinuousOn (fun x : Plane => coeff h 0 0 0 (Real.log ‖x‖)) ring :=
    hc.comp hlogc fun x hx => ⟨by linarith [(hlog x hx).1], by linarith [(hlog x hx).2]⟩
  have a1 := integral_mul_radial hψ hrad
    (hh.mono fun x hx => ⟨hL3.trans hx.1, by linarith [hx.2]⟩) c1
  -- the second average
  have hcoeff : ∀ x, coeff (fun z => h ((2 : ℝ) • z)) 0 0 0 x = coeff h 0 0 0 (x + Real.log 2) := by
    intro x
    simp only [coeff, pt, zero_add, Real.exp_add, hexp2, smul_smul, mul_comm]
  have c2 : ContinuousOn
      (fun x : Plane => coeff (fun z => h ((2 : ℝ) • z)) 0 0 0 (Real.log ‖x‖)) ring := by
    simp only [hcoeff]
    exact hc.comp (hlogc.add continuousOn_const) fun x hx =>
      ⟨by linarith [(hlog x hx).1], by linarith [(hlog x hx).2]⟩
  have a2 := integral_mul_radial (h := fun z => h ((2 : ℝ) • z)) hψ hrad
    (hh.comp (continuous_const_smul (2 : ℝ)).continuousOn fun x hx => by
      have : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by rw [norm_smul]; norm_num
      change Real.exp (-L) < ‖(2 : ℝ) • x‖ ∧ ‖(2 : ℝ) • x‖ < Real.exp L
      rw [this]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩) c2
  have e2 : ∫ x, h x * (ψ ((2 : ℝ)⁻¹ • x) / 4) = ∫ x, h ((2 : ℝ) • x) * ψ x := by
    have := Measure.integral_comp_smul (volume : Measure Plane)
      (fun x => h x * (ψ ((2 : ℝ)⁻¹ • x) / 4)) 2
    simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℝ)), one_smul,
      finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at this
    rw [show (fun x => h ((2 : ℝ) • x) * (ψ x / 4)) = fun x => h ((2 : ℝ) • x) * ψ x / 4 by
      funext x; ring, integral_div] at this
    norm_num at this
    linarith
  rw [a1] at h1
  rw [e2, a2] at h2
  simp only [hcoeff] at h2
  set a := (2 * π)⁻¹ * coeff h 0 0 0 0 with ha
  set b := (2 * π)⁻¹ * m' 0 with hb
  have hT' : ∀ x, |x| < L → |(2 * π)⁻¹ * coeff h 0 0 0 x - (a + b * x)| ≤ κ * x ^ 2 := by
    intro x hx
    have e : (2 * π)⁻¹ * coeff h 0 0 0 x - (a + b * x) =
        (2 * π)⁻¹ * (coeff h 0 0 0 x - (coeff h 0 0 0 0 + m' 0 * x)) := by rw [ha, hb]; ring
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hπ), inv_mul_le_iff₀ hπ]
    exact (hT x hx).trans_eq (by ring)
  have hsq : ∀ x, |x| ≤ Real.log 2 → κ * x ^ 2 ≤ κ := fun x hx => by
    have : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    nlinarith
  have t1 := abs_average_le (a := a) (b := b) (κ := κ) hψ hψ0 hψ1
    (c1.const_mul (2 * π)⁻¹) fun x hx => by
      have hx1 : |Real.log ‖x‖| ≤ Real.log 2 :=
        abs_le.2 ⟨(hlog x hx).1.le, by linarith [(hlog x hx).2]⟩
      exact (hT' _ (hx1.trans_lt hL)).trans (hsq _ hx1)
  have t2 := abs_average_le (a := a + b * Real.log 2) (b := b) (κ := κ) hψ hψ0 hψ1
    (p := fun x => (2 * π)⁻¹ * coeff h 0 0 0 (Real.log ‖x‖ + Real.log 2))
    (by simp only [hcoeff] at c2; exact c2.const_mul (2 * π)⁻¹) fun x hx => by
      have hx1 : |Real.log ‖x‖ + Real.log 2| ≤ Real.log 2 :=
        abs_le.2 ⟨by linarith [(hlog x hx).1], by linarith [(hlog x hx).2]⟩
      refine le_trans (le_of_eq ?_) ((hT' _ (hx1.trans_lt hL)).trans (hsq _ hx1))
      congr 1; ring
  have hlam : |∫ x, Real.log ‖x‖ * ψ x| ≤ Real.log 2 := by
    have := abs_average_le (a := 0) (b := 0) (κ := Real.log 2) hψ hψ0 hψ1 hlogc fun x hx => by
      simpa using abs_le.2 ⟨(hlog x hx).1.le, by linarith [(hlog x hx).2]⟩
    simpa using this
  set lam := ∫ x, Real.log ‖x‖ * ψ x with hlamdef
  have hbl : |b| * Real.log 2 ≤ 2 * (ε + κ) := by
    rw [← abs_of_pos (Real.log_pos one_lt_two), ← abs_mul]
    rw [abs_le] at *
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, h1.1, h1.2, h2.1, h2.2]
  have hbL : |b * lam| ≤ 2 * (ε + κ) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hlam (abs_nonneg b)).trans hbl
  have ha1 : |a - 1| ≤ 3 * (ε + κ) := by
    rw [abs_le] at *
    constructor <;> linarith [t1.1, t1.2, h1.1, h1.2, hbL.1, hbL.2]
  refine ⟨ha1, ?_⟩
  have hb4 : |b| ≤ 4 * (ε + κ) := by nlinarith [abs_nonneg b]
  have h5 := (abs_le.1 (hT' x hx)).2
  have h6 : b * x ≤ 4 * (ε + κ) * L := (le_abs_self _).trans <| by
    rw [abs_mul]; exact mul_le_mul hb4 hx.le (abs_nonneg x) (by positivity)
  have h7 : κ * x ^ 2 ≤ κ * L ^ 2 := by
    rw [← sq_abs x]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx.le 2) hκ
  linarith [(abs_le.1 ha1).2]

end PlanarDrift.Harmonic
