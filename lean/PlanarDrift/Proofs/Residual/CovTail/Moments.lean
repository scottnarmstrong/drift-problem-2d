module

public import PlanarDrift.Proofs.Bg.Kernels.ExpDecay
public import PlanarDrift.Proofs.Density.Octave.Minkowski
public import PlanarDrift.Proofs.Residual.CovTail.Killed

/-! For `Residual.CovTail`, §11.4: Proposition 4.5 and Minkowski's inequality bound the norms in
`L²(ℙ)` of `ξ̃ = ∫ 𝖯_r f` and of its difference from the localized variable `ξ = ∫ 𝖯_r^U f`, where
`U` is the disk of radius `d r` about `r a`, by `C K r²` and `C K r² e^{-cd}`. -/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.CovTail

/-- The conclusion of Proposition 4.5 at the length `r`. -/
@[expose] def Displaced (μ : Measure Drift) (η r C c : ℝ) : Prop :=
  ∀ n : ℝ, 1 ≤ n → ∀ x : Plane, ∃ F : Drift → ℝ≥0∞, Measurable F ∧ (∀ b, F b ≤ 1) ∧
    (∀ b : Drift, ∀ y ∈ openSquare x r,
      ENNReal.ofReal (exitProb (ball y (n * r)) η b r y) ≤ F b) ∧
    ∫⁻ b, F b ∂μ ≤ ENNReal.ofReal (C * Real.exp (-(c * n)))

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {η r C c K : ℝ}

/-- The second moment of a variable which is at most `K (w + t)`, where `w` is the probability to
leave a disk. -/
lemma second_moment_le (hD : Displaced μ η r C c) (hC : 0 ≤ C) (hr : 0 < r) {n t : ℝ} (hn : 1 ≤ n)
    (x : Plane) {T : Drift → ℝ}
    (hT : ∀ b : Drift, |T b| ≤ K * (exitProb (ball x (n * r)) η b r x + t)) :
    ∫⁻ b, ‖T b‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (2 * K ^ 2 * (C * Real.exp (-(c * n)) + t ^ 2)) := by
  obtain ⟨F, hF1, hF2, hF3, hF4⟩ := hD n hn x
  have hx : x ∈ openSquare x r := fun i => by simpa using hr
  have hp (b : Drift) : ‖T b‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * K ^ 2) * F b +
      ENNReal.ofReal (2 * K ^ 2 * t ^ 2) := by
    set e := exitProb (ball x (n * r)) η b r x with he
    have h1 : ENNReal.ofReal (e ^ 2) ≤ F b := by
      rcases le_total 0 e with h0 | h0
      · rw [ENNReal.ofReal_pow h0, sq]
        exact (mul_le_mul' (hF3 b x hx) (hF3 b x hx)).trans (mul_le_of_le_one_left' (hF2 b))
      · have h2 : e ≤ 1 := KilledB.exitProb_le_one _ _ _ _ _
        have h3 : 0 ≤ e := by
          have := KilledB.killedLaw_real_le_one (η := η) Resolvent.Law.proof hr b.measurable_coe
            b.norm_value_le (ball x (n * r)) x univ
          rw [he, exitProb]; linarith
        rw [le_antisymm h0 h3]; simp
    calc ‖T b‖ₑ ^ 2 = ENNReal.ofReal (|T b| ^ 2) := by
          rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _)]
      _ ≤ ENNReal.ofReal (2 * K ^ 2 * e ^ 2 + 2 * K ^ 2 * t ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc |T b| ^ 2 ≤ (K * (e + t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hT b) 2
            _ ≤ _ := by nlinarith [sq_nonneg (K * (e - t))]
      _ = ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal (e ^ 2) +
          ENNReal.ofReal (2 * K ^ 2 * t ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by gcongr
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hF1, lintegral_const,
    measure_univ, mul_one, mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := 2 * K ^ 2) (q := C * Real.exp (-(c * n))) (by positivity)]
  gcongr

section

variable (hS : Killed.Solves.Stmt) (hO : Killed.Order.Stmt) (hD : Displaced μ η r C c)
  (hC : 0 ≤ C) (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ) (hκc : 4 * κ ≤ c) (hκ8 : 8 * κ ≤ 1)
  {f : Drift → Plane → ℝ} (hf : Measurable fun q : Drift × Plane => f q.1 q.2) {a : Plane}
  (hK : ∀ b y, |f b y| ≤ K * Real.exp (-(1 / 4 * ‖r⁻¹ • y - a‖)))

include hS hO hD hC hr hκ hκc hκ8 hf hK in
/-- The second moment of `𝖯_r |f|(x)`. -/
lemma moment_mean_le (x : Plane) :
    ∫⁻ b, ‖resolventMean η b r (fun y => |f b y|) x‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (2 * K ^ 2 * (C + 1) * Real.exp (-(2 * κ * ‖r⁻¹ • x - a‖))) := by
  have hfb (b : Drift) : Measurable (f b) := hf.comp measurable_prodMk_left
  have h0 (b : Drift) : 0 ≤ resolventMean η b r (fun y => |f b y|) x :=
    integral_nonneg fun _ => abs_nonneg _
  set w := ‖r⁻¹ • x - a‖ with hw
  have hw0 : 0 ≤ w := norm_nonneg _
  rcases le_total 2 w with h2 | h2
  · refine (second_moment_le (n := w / 2) (K := K)
      (T := fun b : Drift => resolventMean η b r (fun y => |f b y|) x) hD hC hr (by linarith)
      (t := Real.exp (-(1 / 4 * (w - w / 2)))) x fun b => ?_).trans
        (ENNReal.ofReal_le_ofReal ?_)
    · rw [abs_of_nonneg (h0 b)]
      exact resolventMean_abs_le_exit hS hO hr b (hfb b) (hK b) x (w / 2)
    · have e1 : Real.exp (-(c * (w / 2))) ≤ Real.exp (-(2 * κ * w)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have e2 : Real.exp (-(1 / 4 * (w - w / 2))) ^ 2 ≤ Real.exp (-(2 * κ * w)) := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by push_cast; nlinarith)
      calc _ ≤ 2 * K ^ 2 * (C * Real.exp (-(2 * κ * w)) + Real.exp (-(2 * κ * w))) := by gcongr
        _ = _ := by ring
  · have h3 (b : Drift) : ‖resolventMean η b r (fun y => |f b y|) x‖ₑ ^ 2 ≤
        ENNReal.ofReal (K ^ 2) := by
      rw [Real.enorm_of_nonneg (h0 b), ← ENNReal.ofReal_pow (h0 b)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (h0 b)
        (resolventMean_abs_le hr b (hfb b) (hK b) x) 2)
    refine (lintegral_mono h3).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 1 / 2 ≤ Real.exp (-(2 * κ * w)) := by
      have := Real.add_one_le_exp (-(2 * κ * w))
      nlinarith
    have e2 : 1 ≤ 2 * (C + 1) * Real.exp (-(2 * κ * w)) := by nlinarith
    calc K ^ 2 = K ^ 2 * 1 := (mul_one _).symm
      _ ≤ K ^ 2 * (2 * (C + 1) * Real.exp (-(2 * κ * w))) := by gcongr
      _ = _ := by ring

include hS hO hD hC hr hκ hκc hκ8 hf hK in
/-- The second moment of `𝖯_r f(x) - 𝖯_r^U f(x)`. -/
lemma moment_sub_le {d : ℝ} (hd : 2 ≤ d) (x : Plane) :
    ∫⁻ b, ‖resolventMean η b r (f b) x - killedMean (ball (r • a) (d * r)) η b r (f b) x‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (8 * K ^ 2 * (C + 1) * Real.exp (-(κ * (‖r⁻¹ • x - a‖ + d / 2)))) := by
  have hfb (b : Drift) : Measurable (f b) := hf.comp measurable_prodMk_left
  set w := ‖r⁻¹ • x - a‖ with hw
  have hw0 : 0 ≤ w := norm_nonneg _
  have hUo : IsOpen (ball (r • a) (d * r)) := isOpen_ball
  rcases le_total (d / 2) w with h2 | h2
  · calc _ ≤ ∫⁻ b, 4 * ‖resolventMean η b r (fun y => |f b y|) x‖ₑ ^ 2 ∂μ := by
          refine lintegral_mono fun b => ?_
          have h0 : 0 ≤ resolventMean η b r (fun y => |f b y|) x :=
            integral_nonneg fun _ => abs_nonneg _
          have h3 := (abs_mean_sub_le (η := η) hO hr b (hfb b) (hK b) hUo x).1
          have h4 : ‖resolventMean η b r (f b) x -
              killedMean (ball (r • a) (d * r)) η b r (f b) x‖ₑ ≤
              2 * ‖resolventMean η b r (fun y => |f b y|) x‖ₑ := by
            rw [Real.enorm_eq_ofReal_abs, Real.enorm_of_nonneg h0]
            exact (ENNReal.ofReal_le_ofReal h3).trans_eq
              (by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat])
          exact (pow_le_pow_left' h4 2).trans_eq (by rw [mul_pow]; norm_num)
      _ = 4 * ∫⁻ b, ‖resolventMean η b r (fun y => |f b y|) x‖ₑ ^ 2 ∂μ :=
          lintegral_const_mul' _ _ (by norm_num)
      _ ≤ 4 * ENNReal.ofReal (2 * K ^ 2 * (C + 1) * Real.exp (-(2 * κ * w))) := by
          gcongr
          exact moment_mean_le hS hO hD hC hr hκ hκc hκ8 hf hK x
      _ ≤ _ := by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : Real.exp (-(2 * κ * w)) ≤ Real.exp (-(κ * (w + d / 2))) :=
            Real.exp_le_exp.2 (by nlinarith)
          calc _ = 8 * K ^ 2 * (C + 1) * Real.exp (-(2 * κ * w)) := by ring
            _ ≤ _ := by gcongr
  · have hsub : ball x (d / 2 * r) ⊆ ball (r • a) (d * r) := by
      refine ball_subset_ball' ?_
      have h3 : dist x (r • a) = w * r := by
        have e : x - r • a = r • (r⁻¹ • x - a) := by rw [smul_sub, smul_inv_smul₀ hr.ne']
        rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
      rw [h3]
      nlinarith
    refine (second_moment_le (n := d / 2) (K := K) (t := 0) (T := fun b : Drift =>
      resolventMean η b r (f b) x - killedMean (ball (r • a) (d * r)) η b r (f b) x) hD hC hr
      (by linarith) x fun b => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [add_zero]
      exact (abs_mean_sub_le (η := η) hO hr b (hfb b) (hK b) hUo x).2 _ hsub
    · have e1 : Real.exp (-(c * (d / 2))) ≤ Real.exp (-(κ * (w + d / 2))) :=
        Real.exp_le_exp.2 (by nlinarith)
      have e2 := Real.exp_pos (-(κ * (w + d / 2)))
      calc _ = 2 * K ^ 2 * (C * Real.exp (-(c * (d / 2)))) := by ring
        _ ≤ 2 * K ^ 2 * (C * Real.exp (-(κ * (w + d / 2)))) := by gcongr
        _ ≤ 8 * K ^ 2 * ((C + 1) * Real.exp (-(κ * (w + d / 2)))) := by
            gcongr <;> norm_num
        _ = _ := by ring

end

/-! ### Integration over the plane -/

/-- `∫ e^{-β|x|} dx`. -/
@[expose] noncomputable def expInt (β : ℝ) : ℝ := ∫ x : Plane, Real.exp (-(β * ‖x‖))

lemma expInt_nonneg (β : ℝ) : 0 ≤ expInt β := integral_nonneg fun _ => (Real.exp_pos _).le

private lemma lintegral_exp {β : ℝ} (hβ : 0 < β) (hr : 0 < r) (a : Plane) :
    ∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-(β * ‖r⁻¹ • x - a‖))) =
      ENNReal.ofReal (r ^ 2 * expInt β) := by
  have h1 : Integrable fun x : Plane => Real.exp (-(β * ‖x‖)) := by
    simpa using Kernels.integrable_norm_rpow_mul_exp (a := 0) (by norm_num) hβ
  have h2 : Integrable fun x : Plane => Real.exp (-(β * ‖r⁻¹ • x - a‖)) :=
    (h1.comp_sub_right a).comp_smul (inv_ne_zero hr.ne')
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun _ => (Real.exp_pos _).le)]
  congr 1
  have h3 := Measure.integral_comp_smul (volume : Measure Plane)
    (fun x : Plane => Real.exp (-(β * ‖x - a‖))) r⁻¹
  rw [h3, integral_sub_right_eq_self (μ := (volume : Measure Plane))
    (fun x : Plane => Real.exp (-(β * ‖x‖))) a, ← expInt, finrank_euclideanSpace_fin, inv_pow,
    inv_inv, abs_of_nonneg (by positivity), smul_eq_mul]

/-- Minkowski's inequality with an exponential bound. -/
private lemma norm_integral_le (hr : 0 < r) {κ L e : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    {a : Plane} {T : Drift → Plane → ℝ} (hT : Measurable fun q : Drift × Plane => T q.1 q.2)
    (h : ∀ x, ∫⁻ b, ‖T b x‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (L * K ^ 2 * Real.exp (-(κ * (‖r⁻¹ • x - a‖ + e))))) :
    eLpNorm (fun b => ∫ x, T b x) 2 μ ≤
      ENNReal.ofReal (√L * expInt (κ / 2) * (K * r ^ 2) * Real.exp (-(κ / 2 * e))) := by
  have hT' : StronglyMeasurable (Function.uncurry T) := hT.stronglyMeasurable
  refine (DensOctave.eLpNorm_integral_le (N := fun x => ENNReal.ofReal (√L * K *
    Real.exp (-(κ / 2 * e))) * ENNReal.ofReal (Real.exp (-(κ / 2 * ‖r⁻¹ • x - a‖)))) hT'
    (.of_forall fun x => (h x).trans_eq ?_)).trans_eq ?_
  · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    have e1 : Real.exp (-(κ * (‖r⁻¹ • x - a‖ + e))) =
        (Real.exp (-(κ / 2 * e)) * Real.exp (-(κ / 2 * ‖r⁻¹ • x - a‖))) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e1]
    nth_rw 1 [← Real.sq_sqrt hL]
    ring
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp (by positivity) hr,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

section

variable (hM : Model.Measurable.Stmt.{0}) (hS : Killed.Solves.Stmt) (hO : Killed.Order.Stmt)
  (hD : Displaced μ η r C c)
  (hC : 0 ≤ C) (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ) (hκc : 4 * κ ≤ c) (hκ8 : 8 * κ ≤ 1)
  {f : Drift → Plane → ℝ} (hf : Measurable fun q : Drift × Plane => f q.1 q.2) {a : Plane}
  (hK : ∀ b y, |f b y| ≤ K * Real.exp (-(1 / 4 * ‖r⁻¹ • y - a‖)))

include hM hO hr hf in
lemma measurable_resolventMean :
    Measurable fun q : Drift × Plane => resolventMean η q.1 r (f q.1) q.2 := by
  have h := measurable_killedMean (η := η) hM hr isOpen_univ hf
  simpa only [killedMean_univ hO hr] using h

include hM hS hO hD hC hr hκ hκc hκ8 hf hK in
/-- `‖ξ̃‖ ≤ C K r²`. -/
lemma eLpNorm_true_le : eLpNorm (fun b : Drift => ∫ x, resolventMean η b r (f b) x) 2 μ ≤
    ENNReal.ofReal (√(8 * (C + 1)) * expInt (κ / 2) * (K * r ^ 2)) := by
  have hK0 : 0 ≤ K := const_nonneg (hK 0)
  have h := norm_integral_le (μ := μ) (e := 0) (L := 8 * (C + 1)) (a := a)
    (T := fun b x => resolventMean η b r (f b) x) hr hκ hK0
    (by positivity) (measurable_resolventMean (η := η) hM hO hr hf) fun x => ?_
  · simpa using h
  refine (lintegral_mono fun b => ?_).trans
    ((moment_mean_le hS hO hD hC hr hκ hκc hκ8 hf hK x).trans (ENNReal.ofReal_le_ofReal ?_))
  · have h1 := abs_killedMean_le (η := η) hr b (hf.comp measurable_prodMk_left) (hK b) univ x
    rw [killedMean_univ hO hr] at h1
    gcongr 1
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (h1.trans (le_abs_self _))
  · have hw := norm_nonneg (r⁻¹ • x - a)
    have e1 : Real.exp (-(2 * κ * ‖r⁻¹ • x - a‖)) ≤ Real.exp (-(κ * (‖r⁻¹ • x - a‖ + 0))) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc _ = 2 * (K ^ 2 * (C + 1) * Real.exp (-(2 * κ * ‖r⁻¹ • x - a‖))) := by ring
      _ ≤ 8 * (K ^ 2 * (C + 1) * Real.exp (-(κ * (‖r⁻¹ • x - a‖ + 0)))) := by
          gcongr; norm_num
      _ = _ := by ring

include hM hS hO hD hC hr hκ hκc hκ8 hf hK in
/-- `‖ξ̃ - ξ‖ ≤ C K r² e^{-cd}`. -/
lemma eLpNorm_sub_le {d : ℝ} (hd : 2 ≤ d) :
    eLpNorm (fun b : Drift => ∫ x, (resolventMean η b r (f b) x -
      killedMean (ball (r • a) (d * r)) η b r (f b) x)) 2 μ ≤
    ENNReal.ofReal (√(8 * (C + 1)) * expInt (κ / 2) * (K * r ^ 2) *
      Real.exp (-(κ / 2 * (d / 2)))) := by
  refine norm_integral_le (a := a) (T := fun b x => resolventMean η b r (f b) x -
    killedMean (ball (r • a) (d * r)) η b r (f b) x) hr hκ (const_nonneg (hK 0)) (by positivity)
    ((measurable_resolventMean (η := η) hM hO hr hf).sub
      (measurable_killedMean (η := η) hM hr isOpen_ball hf)) fun x => ?_
  refine (moment_sub_le hS hO hD hC hr hκ hκc hκ8 hf hK hd x).trans_eq ?_
  congr 1
  ring

end

end PlanarDrift.CovTail
