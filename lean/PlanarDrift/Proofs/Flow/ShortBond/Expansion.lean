module

public import PlanarDrift.Proofs.Flow.ShortBond.Integral

/-! For `Flow.ShortBond.Stmt` (Lemma 7.12, §7.6): the expansion
`∫_0^∞ e^{-s-a/s} ds = 1 + a log a + c a + O(a² (1 + |log a|))` for all `a > 0`. The function
`J = expInt 0` satisfies `a J'' = J`; the bounds are integrated from zero by monotonicity. -/

public section

open Set Filter Topology

namespace PlanarDrift.FlowShort

private theorem mono_of {f f' : ℝ → ℝ} (h : ∀ a, 0 < a → HasDerivAt f (f' a) a)
    (h0 : ∀ a, 0 < a → a ≤ 1 → 0 ≤ f' a) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    f a ≤ f b := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (h x (ha.trans_le hx.1)).continuousAt.continuousWithinAt) (fun x hx => ?_)
    (fun x hx => ?_) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  all_goals rw [interior_Icc] at hx
  · exact (h x (ha.trans hx.1)).differentiableAt.differentiableWithinAt
  · rw [(h x (ha.trans hx.1)).deriv]
    exact h0 x (ha.trans hx.1) (hx.2.le.trans hb)

/-- A function on `(0,1]` which increases is at least its limit at zero. -/
private theorem limit_le {f f' : ℝ → ℝ} {l : ℝ} (h : ∀ a, 0 < a → HasDerivAt f (f' a) a)
    (h0 : ∀ a, 0 < a → a ≤ 1 → 0 ≤ f' a) (hl : Tendsto f (𝓝[>] 0) (𝓝 l)) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) : l ≤ f a := by
  refine le_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with b hb
  exact mono_of h h0 hb.1 hb.2.le ha1

private theorem hasDerivAt_mul_log {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x => x * Real.log x) (Real.log a + 1) a := Real.hasDerivAt_mul_log ha.ne'

private theorem tendsto_mul_log : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem tendsto_id_zero : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem expInt_two_eq {a : ℝ} (ha : 0 < a) : expInt 2 a = expInt 0 a / a := by
  rw [← expInt_two ha]; field_simp

theorem expInt_zero_le {a : ℝ} (ha : 0 < a) : expInt 0 a ≤ 1 := by
  simpa using expInt_le 0 ha

/-- The derivative has a logarithm at zero. -/
theorem expInt_one_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : expInt 1 a ≤ 1 - Real.log a := by
  have h := mono_of (f := fun x => expInt 1 x + Real.log x)
    (fun x hx => (hasDerivAt_expInt 1 hx).add (Real.hasDerivAt_log hx.ne')) (fun x hx _ => by
      have e : -(expInt 0 x / x) + x⁻¹ = (1 - expInt 0 x) / x := by ring
      rw [expInt_two_eq hx, e]
      exact div_nonneg (sub_nonneg.2 (expInt_zero_le hx)) hx.le) ha ha1 le_rfl
  have h1 : expInt 1 1 ≤ 1 := by simpa using expInt_le 1 one_pos
  simp only [Real.log_one] at h
  linarith

theorem one_sub_expInt_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    1 - expInt 0 a ≤ 2 * a - a * Real.log a := by
  have h := limit_le (f := fun x => expInt 0 x + 2 * x - x * Real.log x) (l := 1)
    (fun x hx => ((hasDerivAt_expInt 0 hx).add ((hasDerivAt_id x).const_mul 2)).sub
      (hasDerivAt_mul_log hx)) (fun x hx hx1 => by
        have := expInt_one_le hx hx1
        simp only [zero_add]; linarith)
    (by simpa using (tendsto_expInt_zero.add (tendsto_id_zero.const_mul 2)).sub tendsto_mul_log)
    ha ha1
  linarith

private theorem hasDerivAt_slope {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x => -expInt 1 x - Real.log x - 1) ((expInt 0 a - 1) / a) a := by
  refine (((hasDerivAt_expInt 1 ha).neg.sub (Real.hasDerivAt_log ha.ne')).sub_const 1).congr_deriv
    ?_
  rw [expInt_two_eq ha]; ring

private theorem exists_slope : ∃ c : ℝ, ∀ a, 0 < a → a ≤ 1 →
    -expInt 1 a - Real.log a - 1 ≤ c ∧
      c ≤ -expInt 1 a - Real.log a - 1 + (3 * a - a * Real.log a) := by
  set H : ℝ → ℝ := fun x => -expInt 1 x - Real.log x - 1 with hH
  set W : ℝ → ℝ := fun x => 3 * x - x * Real.log x with hW
  have hW0 : ∀ a, 0 < a → a ≤ 1 → 0 ≤ W a := fun a ha ha1 => by
    have h1 := Real.log_nonpos ha.le ha1
    have h2 : a * Real.log a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le h1
    simp only [hW]; linarith
  have h1 : ∀ a b, 0 < a → a ≤ b → b ≤ 1 → H b ≤ H a := fun a b ha hab hb => by
    have h := mono_of (f := fun x => -H x) (fun x hx => (hasDerivAt_slope hx).neg)
      (fun x hx _ => by
        rw [← neg_div]
        exact div_nonneg (by linarith [expInt_zero_le hx]) hx.le) ha hab hb
    exact neg_le_neg_iff.1 h
  have h2 : ∀ a b, 0 < a → a ≤ b → b ≤ 1 → H a + W a ≤ H b + W b := fun a b ha hab hb =>
    mono_of (f := fun x => H x + W x) (fun x hx => (hasDerivAt_slope hx).add
      (((hasDerivAt_id x).const_mul 3).sub (hasDerivAt_mul_log hx))) (fun x hx hx1 => by
        have h3 := one_sub_expInt_le hx hx1
        have h4 : -(2 - Real.log x) ≤ (expInt 0 x - 1) / x := by
          rw [le_div_iff₀ hx]; linarith
        linarith) ha hab hb
  have h3 : ∀ a b, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → H a ≤ H b + W b := fun a b ha ha1 hb hb1 => by
    rcases le_total a b with h | h
    · linarith [h2 a b ha h hb1, hW0 a ha ha1]
    · linarith [h1 b a hb h ha1, hW0 b hb hb1]
  refine ⟨sInf ((fun x => H x + W x) '' Ioc 0 1), fun a ha ha1 => ⟨?_, ?_⟩⟩
  · refine le_csInf ⟨_, mem_image_of_mem _ (right_mem_Ioc.2 one_pos)⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    exact h3 a b ha ha1 hb.1 hb.2
  · refine csInf_le ⟨H 1, ?_⟩ (mem_image_of_mem _ ⟨ha, ha1⟩)
    rintro _ ⟨b, hb, rfl⟩
    exact h3 1 b one_pos le_rfl hb.1 hb.2

/-- The expansion of `expInt 0` at zero, with an error bound for all `a > 0`. -/
theorem exists_expansion : ∃ c C : ℝ, 0 < C ∧ ∀ a, 0 < a →
    |expInt 0 a - 1 - a * Real.log a - c * a| ≤ C * (a ^ 2 * (1 + |Real.log a|)) := by
  obtain ⟨c, hc⟩ := exists_slope
  refine ⟨c, 3 + |c|, by positivity, fun a ha => ?_⟩
  have hc0 := abs_nonneg c
  rcases le_total a 1 with ha1 | ha1
  · have hd : ∀ x, 0 < x → HasDerivAt (fun x => expInt 0 x - 1 - x * Real.log x - c * x)
        (-expInt 1 x - Real.log x - 1 - c) x := fun x hx =>
      ((((hasDerivAt_expInt 0 hx).sub_const 1).sub (hasDerivAt_mul_log hx)).sub
        ((hasDerivAt_id x).const_mul c)).congr_deriv (by simp only [zero_add]; ring)
    have hl : Tendsto (fun x => expInt 0 x - 1 - x * Real.log x - c * x) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_expInt_zero.sub_const 1).sub tendsto_mul_log).sub
        (tendsto_id_zero.const_mul c)
    have hl' := hl.neg
    rw [neg_zero] at hl'
    have h1 := limit_le (fun x hx => (hd x hx).neg)
      (fun x hx hx1 => by linarith [(hc x hx hx1).1]) hl' ha ha1
    have hV : Tendsto (fun x : ℝ => x * (3 * x - x * Real.log x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_id_zero.mul ((tendsto_id_zero.const_mul 3).sub tendsto_mul_log)
    have hVd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => x * (3 * x - x * Real.log x))
        (5 * x - 2 * (x * Real.log x)) x := fun x hx =>
      ((hasDerivAt_id x).mul (((hasDerivAt_id x).const_mul 3).sub
        (hasDerivAt_mul_log hx))).congr_deriv (by simp only [Pi.sub_apply, id]; ring)
    have hs := hl.add hV
    rw [add_zero] at hs
    have h2 := limit_le (fun x hx => (hd x hx).add (hVd x hx))
      (fun x hx hx1 => by
        have h3 := (hc x hx hx1).2
        have h4 : x * Real.log x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hx.le (Real.log_nonpos hx.le hx1)
        linarith) hs ha ha1
    simp only [Pi.neg_apply, Pi.add_apply] at h1 h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (Real.log_nonpos ha.le ha1)]
    have h5 : 0 ≤ a ^ 2 * (1 + -Real.log a) := by
      have := Real.log_nonpos ha.le ha1
      have : 0 ≤ 1 + -Real.log a := by linarith
      positivity
    have h6 : 0 ≤ a ^ 2 * -Real.log a := by
      have := neg_nonneg.2 (Real.log_nonpos ha.le ha1)
      positivity
    have h7 := mul_nonneg hc0 h5
    linarith
  · have h1 := expInt_nonneg 0 a
    have h2 := expInt_zero_le ha
    have h3 := Real.log_nonneg ha1
    have h4 : a ≤ a ^ 2 := by nlinarith
    rw [abs_of_nonneg h3]
    have h5 : |expInt 0 a - 1 - a * Real.log a - c * a| ≤ 1 + a * Real.log a + |c| * a := by
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_of_nonneg (by positivity)]
      · rw [abs_mul, abs_of_pos ha]
    have h6 : a * Real.log a ≤ a ^ 2 * Real.log a := by gcongr
    have h7 : |c| * a ≤ |c| * (a ^ 2 * (1 + Real.log a)) := by
      gcongr
      nlinarith [mul_nonneg (sq_nonneg a) h3]
    have h8 : 0 ≤ a ^ 2 * Real.log a := by positivity
    nlinarith

end PlanarDrift.FlowShort
