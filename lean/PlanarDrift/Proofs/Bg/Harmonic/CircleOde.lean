module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The equation `(s m')' = μ s m` of the circular means, for `Bg.CircleMean` (§11.3): the
solution which is bounded near zero is `m(0) ∑ₙ (μs²/4)ⁿ/(n!)²`. The proof iterates the integral
equation. -/

public section

open Set Filter Topology

namespace PlanarDrift.Harmonic

/-- A function which vanishes at zero is bounded by a primitive of a bound of its derivative. -/
private theorem abs_le_of_deriv {R : ℝ} {f f' B B' : ℝ → ℝ}
    (hf : ∀ s ∈ Ioo 0 R, HasDerivAt f (f' s) s) (hB : ∀ s ∈ Ioo 0 R, HasDerivAt B (B' s) s)
    (h : ∀ s ∈ Ioo 0 R, |f' s| ≤ B' s) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hB0 : Tendsto B (𝓝[>] 0) (𝓝 0)) {s : ℝ} (hs : s ∈ Ioo 0 R) : |f s| ≤ B s := by
  have key : ∀ g g' : ℝ → ℝ, (∀ s ∈ Ioo 0 R, HasDerivAt g (g' s) s) → (∀ s ∈ Ioo 0 R, 0 ≤ g' s) →
      Tendsto g (𝓝[>] 0) (𝓝 0) → 0 ≤ g s := by
    intro g g' hg hg' h0
    have hm : MonotoneOn g (Ioo 0 R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 R)
        (fun s hs => (hg s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
      · rw [interior_Ioo] at hs
        exact (hg s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Ioo] at hs
        rw [(hg s hs).deriv]; exact hg' s hs
    refine le_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsGT hs.1] with r hr
    exact hm ⟨hr.1, hr.2.trans hs.2⟩ hs hr.2.le
  have h1 := key (fun s => B s - f s) _ (fun s hs => (hB s hs).sub (hf s hs))
    (fun s hs => sub_nonneg.2 ((le_abs_self _).trans (h s hs))) (by simpa using hB0.sub hf0)
  have h2 := key (fun s => B s + f s) _ (fun s hs => (hB s hs).add (hf s hs))
    (fun s hs => by linarith [neg_abs_le (f' s), h s hs]) (by simpa using hB0.add hf0)
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem tendsto_right {g : ℝ → ℝ} {a : ℝ} (h : Continuous g) (h0 : g 0 = a) :
    Tendsto g (𝓝[>] 0) (𝓝 a) :=
  h0 ▸ (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The terms of the power series. -/
@[expose] noncomputable def besselTerm (μ s : ℝ) (n : ℕ) : ℝ :=
  (μ * s ^ 2 / 4) ^ n / (n.factorial : ℝ) ^ 2

theorem abs_besselTerm_le (μ s : ℝ) (n : ℕ) :
    |besselTerm μ s n| ≤ (|μ| * s ^ 2 / 4) ^ n / n.factorial := by
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  rw [besselTerm, abs_div, abs_pow, abs_div, abs_mul, abs_of_nonneg (sq_nonneg s),
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg (n.factorial : ℝ))]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

theorem summable_besselTerm (μ s : ℝ) : Summable (besselTerm μ s) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial _) (abs_besselTerm_le μ s)

private theorem hasDerivAt_term (μ : ℝ) (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s => besselTerm μ s n) (2 * n * besselTerm μ s n / s) s := by
  have h1 : HasDerivAt (fun s : ℝ => μ * s ^ 2 / 4) (μ * (2 * s) / 4) s := by
    simpa using ((hasDerivAt_pow 2 s).const_mul μ).div_const 4
  refine ((h1.pow n).div_const ((n.factorial : ℝ) ^ 2)).congr_deriv ?_
  unfold besselTerm
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ (μ * s ^ 2 / 4) n]
    field_simp

private theorem term_succ (μ : ℝ) (n : ℕ) (s : ℝ) :
    4 * ((n : ℝ) + 1) ^ 2 * besselTerm μ s (n + 1) = μ * s ^ 2 * besselTerm μ s n := by
  unfold besselTerm
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem tendsto_term (μ : ℝ) (n : ℕ) :
    Tendsto (fun s => besselTerm μ s (n + 1)) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous fun s => besselTerm μ s (n + 1) := by unfold besselTerm; fun_prop
  have h0 : besselTerm μ 0 (n + 1) = 0 := by simp [besselTerm]
  exact tendsto_right h h0

private theorem ode_approx {R μ c K : ℝ} {m p : ℝ → ℝ}
    (hm : ∀ s ∈ Ioo 0 R, HasDerivAt m (p s / s) s)
    (hp : ∀ s ∈ Ioo 0 R, HasDerivAt p (μ * s * m s) s) (hm0 : Tendsto m (𝓝[>] 0) (𝓝 c))
    (hp0 : Tendsto p (𝓝[>] 0) (𝓝 0)) (hK : ∀ s ∈ Ioo 0 R, |m s| ≤ K) (N : ℕ) :
    ∀ s ∈ Ioo 0 R, |m s - c * ∑ n ∈ Finset.range N, besselTerm μ s n| ≤
      K * besselTerm |μ| s N := by
  induction N with
  | zero => intro s hs; simpa [besselTerm] using hK s hs
  | succ N ih =>
    -- the function `s m'`
    set q : ℝ → ℝ := fun s => ∑ n ∈ Finset.range (N + 1), 2 * n * besselTerm μ s n with hq
    have hSd : ∀ s ∈ Ioo 0 R, HasDerivAt (fun s => ∑ n ∈ Finset.range (N + 1), besselTerm μ s n)
        (q s / s) s := by
      intro s hs
      refine (HasDerivAt.fun_sum fun n _ => hasDerivAt_term μ n hs.1.ne').congr_deriv ?_
      rw [hq, Finset.sum_div]
    have hqd : ∀ s ∈ Ioo 0 R, HasDerivAt q
        (μ * s * ∑ n ∈ Finset.range N, besselTerm μ s n) s := by
      intro s hs
      have hs0 := hs.1.ne'
      refine (HasDerivAt.fun_sum fun (n : ℕ) _ =>
        (hasDerivAt_term μ n hs0).const_mul (2 * (n : ℝ))).congr_deriv ?_
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun n _ => ?_
      have := term_succ μ n s
      push_cast
      field_simp
      linarith
    have hq0 : Tendsto q (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous q := by unfold q besselTerm; fun_prop
      have h0 : q 0 = 0 := by
        refine Finset.sum_eq_zero fun n _ => ?_
        rcases n with _ | n <;> simp [besselTerm]
      exact tendsto_right h h0
    have hS0 : Tendsto (fun s => ∑ n ∈ Finset.range (N + 1), besselTerm μ s n) (𝓝[>] 0) (𝓝 1) := by
      have h : Continuous fun s => ∑ n ∈ Finset.range (N + 1), besselTerm μ s n := by
        unfold besselTerm; fun_prop
      have h0 : ∑ n ∈ Finset.range (N + 1), besselTerm μ 0 n = 1 := by
        rw [Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => by simp [besselTerm]]
        simp [besselTerm]
      exact tendsto_right h h0
    have h1 : ∀ s ∈ Ioo 0 R, |p s - c * q s| ≤ K * (2 * ((N + 1 : ℕ) : ℝ) *
        besselTerm |μ| s (N + 1)) := by
      intro s hs
      refine abs_le_of_deriv (f := fun s => p s - c * q s)
        (fun s hs => (hp s hs).sub ((hqd s hs).const_mul c))
        (fun s hs => ((hasDerivAt_term |μ| (N + 1) hs.1.ne').const_mul
          (2 * ((N + 1 : ℕ) : ℝ))).const_mul K) (fun s hs => ?_)
        (by simpa using hp0.sub (hq0.const_mul c))
        (by simpa using ((tendsto_term |μ| N).const_mul (2 * ((N + 1 : ℕ) : ℝ))).const_mul K) hs
      have e1 : μ * s * m s - c * (μ * s * ∑ n ∈ Finset.range N, besselTerm μ s n) =
          μ * s * (m s - c * ∑ n ∈ Finset.range N, besselTerm μ s n) := by ring
      rw [e1, abs_mul, abs_mul, abs_of_pos hs.1]
      refine (mul_le_mul_of_nonneg_left (ih s hs)
        (mul_nonneg (abs_nonneg _) hs.1.le)).trans_eq ?_
      have := term_succ |μ| N s
      have hs0 := hs.1.ne'
      push_cast
      field_simp
      linear_combination (-K) * this
    intro s hs
    refine abs_le_of_deriv
      (f := fun s => m s - c * ∑ n ∈ Finset.range (N + 1), besselTerm μ s n)
      (fun s hs => (hm s hs).sub ((hSd s hs).const_mul c))
      (fun s hs => (hasDerivAt_term |μ| (N + 1) hs.1.ne').const_mul K) (fun s hs => ?_)
      (by simpa using hm0.sub (hS0.const_mul c))
      (by simpa using (tendsto_term |μ| N).const_mul K) hs
    have e1 : p s / s - c * (q s / s) = (p s - c * q s) / s := by ring
    rw [e1, abs_div, abs_of_pos hs.1, mul_div_assoc']
    exact div_le_div_of_nonneg_right (h1 s hs) hs.1.le

/-- The bounded solution of `(s m')' = μ s m` is a multiple of the power series. -/
theorem ode_solution {R μ c K : ℝ} {m p : ℝ → ℝ}
    (hm : ∀ s ∈ Ioo 0 R, HasDerivAt m (p s / s) s)
    (hp : ∀ s ∈ Ioo 0 R, HasDerivAt p (μ * s * m s) s) (hm0 : Tendsto m (𝓝[>] 0) (𝓝 c))
    (hp0 : Tendsto p (𝓝[>] 0) (𝓝 0)) (hK : ∀ s ∈ Ioo 0 R, |m s| ≤ K) {s : ℝ}
    (hs : s ∈ Ioo 0 R) : m s = c * ∑' n, besselTerm μ s n := by
  have h1 : Tendsto (fun N => m s - c * ∑ n ∈ Finset.range N, besselTerm μ s n) atTop
      (𝓝 (m s - c * ∑' n, besselTerm μ s n)) :=
    tendsto_const_nhds.sub ((summable_besselTerm μ s).hasSum.tendsto_sum_nat.const_mul c)
  have h2 : Tendsto (fun N => K * besselTerm |μ| s N) atTop (𝓝 0) := by
    simpa using (summable_besselTerm |μ| s).tendsto_atTop_zero.const_mul K
  exact sub_eq_zero.1 (tendsto_nhds_unique h1
    (squeeze_zero_norm (fun N => ode_approx hm hp hm0 hp0 hK N s hs) h2))

end PlanarDrift.Harmonic
