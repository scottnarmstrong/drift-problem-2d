module

public import PlanarDrift.Proofs.Bg.Harmonic.Conv
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Two maximum principles for `Bg.FourierCircle` (§8.5): the equation `y'' = j² y + O(ε)` on
an interval, with an explicit bound at the centre, and `Δf > 0` in the unit disk. -/

public section

open Set Filter Topology
open scoped Laplacian

namespace PlanarDrift.Harmonic

/-- The second derivative is not positive at a local maximum. -/
theorem second_deriv_nonpos {f f' : ℝ → ℝ} {a x : ℝ} (hm : IsLocalMax f x)
    (hf : ∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' a x) : a ≤ 0 := by
  by_contra! ha
  have e1 : deriv f =ᶠ[𝓝 x] f' := hf.mono fun t ht => ht.deriv
  have e2 : deriv (deriv f) x = a := by rw [e1.deriv_eq, hf'.deriv]
  have hmin := isLocalMin_of_deriv_deriv_pos (e2.symm ▸ ha) hm.deriv_eq_zero
    hf.self_of_nhds.continuousAt
  have e3 : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hm, hmin] with t h1 h2 using le_antisymm h1 h2
  have e4 : deriv f =ᶠ[𝓝 x] fun _ => 0 := by
    have := e3.deriv
    simpa using this
  rw [e4.deriv_eq, deriv_const] at e2
  exact ha.ne e2

/-- The maximum principle for `f'' ≥ k f`, `k > 0`. -/
private theorem nonpos_of_deriv2 {b k : ℝ} (hk : 0 < k) {f f' f'' : ℝ → ℝ}
    (hc : ContinuousOn f (Icc (-b) b)) (hf : ∀ x ∈ Ioo (-b) b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (-b) b, HasDerivAt f' (f'' x) x)
    (h : ∀ x ∈ Ioo (-b) b, k * f x ≤ f'' x) (h1 : f (-b) ≤ 0) (h2 : f b ≤ 0) {x : ℝ}
    (hx : x ∈ Icc (-b) b) : f x ≤ 0 := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hc
  refine (hmax hx).trans ?_
  by_contra! hpos
  have hzI : z ∈ Ioo (-b) b := by
    refine ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩ <;> rintro rfl <;> linarith
  have hn := Ioo_mem_nhds hzI.1 hzI.2
  have := second_deriv_nonpos (hmax.isLocalMax (Icc_mem_nhds hzI.1 hzI.2))
    (eventually_of_mem hn hf) (hf' z hzI)
  have := h z hzI
  have := mul_pos hk hpos
  linarith

/-- A solution of `f'' = j² f + g`, `|g| ≤ K`, which is at most `A` on `(-L, L)`, is at most
`A / cosh (jL) + K / j²` at the origin. -/
theorem le_of_deriv2 {L j A K : ℝ} (hL : 0 < L) (hj : 0 < j) {f f' g : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo (-L) L, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (-L) L, HasDerivAt f' (j ^ 2 * f x + g x) x)
    (hg : ∀ x ∈ Ioo (-L) L, |g x| ≤ K) (hA : ∀ x ∈ Ioo (-L) L, f x ≤ A) :
    f 0 ≤ A / Real.cosh (j * L) + K / j ^ 2 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hg 0 ⟨by linarith, hL⟩)
  have key : ∀ b ∈ Ioo 0 L, f 0 ≤ A / Real.cosh (j * b) + K / j ^ 2 := by
    intro b hb
    have hsub : ∀ x ∈ Icc (-b) b, x ∈ Ioo (-L) L := fun x hx =>
      ⟨by linarith [hx.1, hb.2], hx.2.trans_lt hb.2⟩
    have hsub' : ∀ x ∈ Ioo (-b) b, x ∈ Ioo (-L) L := fun x hx => hsub x (Ioo_subset_Icc_self hx)
    set q := A / Real.cosh (j * b) with hq
    have hqb : q * Real.cosh (j * b) = A := div_mul_cancel₀ _ (Real.cosh_pos _).ne'
    have hlin : ∀ x : ℝ, HasDerivAt (fun x => j * x) j x := fun x => by
      simpa using (hasDerivAt_id x).const_mul j
    have hB : ∀ x, HasDerivAt (fun x => q * Real.cosh (j * x) + K / j ^ 2)
        (q * (Real.sinh (j * x) * j)) x := fun x =>
      (((Real.hasDerivAt_cosh _).comp x (hlin x)).const_mul q).add_const _
    have hB' : ∀ x, HasDerivAt (fun x => q * (Real.sinh (j * x) * j))
        (q * (Real.cosh (j * x) * j * j)) x := fun x =>
      (((Real.hasDerivAt_sinh _).comp x (hlin x)).mul_const j).const_mul q
    have hd := fun x hx => (hf x hx).sub (hB x)
    have hend : ∀ x, x ∈ Icc (-b) b → Real.cosh (j * x) = Real.cosh (j * b) →
        f x - (q * Real.cosh (j * x) + K / j ^ 2) ≤ 0 := fun x hx hxb => by
      rw [hxb, hqb]
      have := hA x (hsub x hx)
      have : 0 ≤ K / j ^ 2 := by positivity
      linarith
    have h0 := nonpos_of_deriv2 (b := b) (k := j ^ 2) (by positivity)
      (f := fun x => f x - (q * Real.cosh (j * x) + K / j ^ 2))
      (fun x hx => (hd x (hsub x hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hsub' x hx)) (fun x hx => (hf' x (hsub' x hx)).sub (hB' x))
      (fun x hx => ?_) (hend _ ⟨le_rfl, by linarith [hb.1]⟩ ?_)
      (hend _ ⟨by linarith [hb.1], le_rfl⟩ rfl) (x := 0) ⟨by linarith [hb.1], hb.1.le⟩
    · simp only [mul_zero, Real.cosh_zero, mul_one] at h0
      linarith
    · have h1 := (abs_le.1 (hg x (hsub' x hx))).1
      have h2 : j ^ 2 * (K / j ^ 2) = K := by field_simp
      nlinarith
    · rw [mul_neg, Real.cosh_neg]
  have hlim : Tendsto (fun b => A / Real.cosh (j * b) + K / j ^ 2) (𝓝[<] L)
      (𝓝 (A / Real.cosh (j * L) + K / j ^ 2)) := by
    have : Continuous fun b => A / Real.cosh (j * b) + K / j ^ 2 :=
      (continuous_const.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
        fun b => (Real.cosh_pos _).ne').add continuous_const
    exact (this.tendsto L).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hL] with b hb using key b hb

/-- The maximum principle in the unit disk for `Δf > 0`. -/
theorem le_of_laplacian_pos {V : Set Plane} {f : Plane → ℝ} {K : ℝ} (hV : IsOpen V)
    (hsub : Metric.closedBall 0 1 ⊆ V) (hf : ContDiffOn ℝ 2 f V)
    (hΔ : ∀ x, ‖x‖ < 1 → 0 < Δ f x) (hK : ∀ x, ‖x‖ = 1 → f x ≤ K) {x : Plane} (hx : ‖x‖ ≤ 1) :
    f x ≤ K := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : Plane) 1).exists_isMaxOn
    ⟨x, mem_closedBall_zero_iff.2 hx⟩ (hf.continuousOn.mono hsub)
  refine (hmax (mem_closedBall_zero_iff.2 hx)).trans ?_
  rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h | h
  · exact hK z h
  refine absurd (hΔ z h) (not_lt.2 ?_)
  have hloc : IsLocalMax f z := hmax.isLocalMax
    (mem_of_superset (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h))
      Metric.ball_subset_closedBall)
  have hzV := hV.mem_nhds (hsub hz)
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) V := hf.fderiv_of_isOpen hV (by norm_num)
  rw [Basic.laplacian_eq_sum]
  refine Finset.sum_nonpos fun i _ => ?_
  set v : Plane := EuclideanSpace.single i 1
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hz0 : z + (0 : ℝ) • v = z := by simp
  have hcont : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    have := (hline 0).continuousAt.tendsto
    rwa [hz0] at this
  refine second_deriv_nonpos (f := fun t : ℝ => f (z + t • v))
    (f' := fun t => fderiv ℝ f (z + t • v) v) (x := 0) ?_ ?_ ?_
  · have := hcont.eventually hloc
    simpa [IsLocalMax, IsMaxFilter] using this
  · filter_upwards [hcont.eventually (hV.eventually_mem (hsub hz))] with t ht
    exact ((hf.contDiffAt (hV.mem_nhds ht)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
  · have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (z + (0 : ℝ) • v) := by
      rw [hz0]
      exact ((hf1.contDiffAt hzV).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • v)) (fderiv ℝ (fderiv ℝ f) z v) 0 :=
      h1.comp_hasDerivAt 0 (hline 0)
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h2

end PlanarDrift.Harmonic
