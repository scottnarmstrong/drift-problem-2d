module

public import PlanarDrift.Proofs.Elliptic.SmallA.Scale
public import PlanarDrift.Statements.Model.Resolvent
import PlanarDrift.Proofs.Model.KilledB.Basic
import PlanarDrift.Proofs.Model.KilledB.Order

/-! Section 5, tools (§5.1): the resolvent of a function which is at most the distance to the
starting point. The difference of `P_r f(x)` and `G_r * f(x)` is of second order in the drift. The
paper proves this for `f(y) = β(y)·(y-x)`; here `f` is first cut off to a disk, so that only bounded
right sides occur in `Bg.YukawaConv` and `Resolvent.Unique`, and then the disk increases. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.SmallA

variable {η r : ℝ} {b : Plane → Plane}

/-- The first two moments of the law of `X_{T_r}`, in units of `r`. -/
theorem exists_law_moments (hL : Resolvent.Law.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ 1 → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → ∀ x, IsProbabilityMeasure (resolventLaw η b r x) ∧
      Integrable (fun y => ‖y - x‖) (resolventLaw η b r x) ∧
      Integrable (fun y => ‖y - x‖ ^ 2) (resolventLaw η b r x) ∧
      ∫ y, ‖y - x‖ ∂(resolventLaw η b r x) ≤ C * r := by
  obtain ⟨C, c, hc, h⟩ := hL 1
  refine ⟨(|C| + 1) / c, by positivity, fun η r b hη hr hA hb hb1 x => ?_⟩
  obtain ⟨hP, hE⟩ := (h η r b hη hr hA hb hb1).2 x
  set P := resolventLaw η b r x
  have hm : Continuous fun y : Plane => Real.exp (c * ‖y - x‖ / r) := by fun_prop
  have hi : Integrable (fun y => Real.exp (c * ‖y - x‖ / r)) P := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => (Real.exp_pos _).le)]
    exact hE.trans_lt ENNReal.ofReal_lt_top
  have hv : ∫ y, Real.exp (c * ‖y - x‖ / r) ∂P ≤ |C| := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => (Real.exp_pos _).le)
      hm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) (hE.trans ?_)
    exact ENNReal.ofReal_le_ofReal (le_abs_self C)
  have h1 (y : Plane) : ‖y - x‖ ≤ r / c * Real.exp (c * ‖y - x‖ / r) := by
    have h2 := Real.add_one_le_exp (c * ‖y - x‖ / r)
    calc ‖y - x‖ = r / c * (c * ‖y - x‖ / r) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 (y : Plane) : ‖y - x‖ ^ 2 ≤ 2 * (r / c) ^ 2 * Real.exp (c * ‖y - x‖ / r) := by
    have h3 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ c * ‖y - x‖ / r)
    have h4 : 0 ≤ c * ‖y - x‖ / r := by positivity
    calc ‖y - x‖ ^ 2 = 2 * (r / c) ^ 2 * ((c * ‖y - x‖ / r) ^ 2 / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨hP, (hi.const_mul (r / c)).mono' (by fun_prop) (.of_forall fun y => ?_),
    (hi.const_mul (2 * (r / c) ^ 2)).mono' (by fun_prop) (.of_forall fun y => ?_), ?_⟩
  · rw [norm_norm]; exact h1 y
  · rw [Real.norm_of_nonneg (by positivity)]; exact h2 y
  · calc _ ≤ ∫ y, r / c * Real.exp (c * ‖y - x‖ / r) ∂P :=
          integral_mono_of_nonneg (.of_forall fun y => norm_nonneg _) (hi.const_mul _)
            (.of_forall h1)
      _ ≤ r / c * |C| := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ (|C| + 1) / c * r := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) hc.le

/-- The identity `P_r f = v - r²η P_r (b·∇v)`, `v = G_r * f`, for a bounded function `f`,
§5.1. -/
theorem resolventMean_eq (hS : Resolvent.Solves.Stmt) (hU : Resolvent.Unique.Stmt) (hη : 0 ≤ η)
    (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {f v : Plane → ℝ} {M : ℝ}
    (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hv : ∀ x, v x = ∫ y, yukawa (r ^ 2)⁻¹ (x - y) * ((r ^ 2)⁻¹ * f y)) (x : Plane) :
    resolventMean η b r f x = v x - r ^ 2 * η * resolventMean η b r (fun y => ⟪b y, ∇ v y⟫) x := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨hv1, hvb, -, hvg, hvw⟩ := (Bg.YukawaConv.proof _ hθ).1 (fun y => (r ^ 2)⁻¹ * f y) v
    ((r ^ 2)⁻¹ * M) (hf.const_mul _).aestronglyMeasurable (.of_forall fun y => by
      rw [abs_mul, abs_of_pos hθ]; exact mul_le_mul_of_nonneg_left (hM y) hθ.le) hv
  set N := (r ^ 2)⁻¹ * M * (Real.pi / 2 / √(r ^ 2)⁻¹) with hN
  have hN0 : 0 ≤ N := by positivity
  have hgc : Continuous (∇ v) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hv1.continuous_fderiv one_ne_zero)
  have hgm : Measurable fun y => ⟪b y, ∇ v y⟫ :=
    (continuous_inner (𝕜 := ℝ)).measurable.comp (hb.prodMk hgc.measurable)
  have hgb (y : Plane) : |⟪b y, ∇ v y⟫| ≤ N := (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hb1 y)).trans (hvg y))
  obtain ⟨C, c, hc, hsol⟩ := hS (η * r)
  have hexp (B : ℝ) (hB : 0 ≤ B) (c' : ℝ) (hc' : 0 < c') (y : Plane) :
      B ≤ B * Real.exp (c' * ‖y - x‖ / r) :=
    le_mul_of_one_le_right hB (Real.one_le_exp (by positivity))
  have i1 := (hsol η r b hη hr le_rfl hb hb1 f x M hf.aestronglyMeasurable
    (.of_forall fun y => (hM y).trans (hexp M hM0 c hc y))).1
  have i2 := (hsol η r b hη hr le_rfl hb hb1 _ x N hgm.aestronglyMeasurable
    (.of_forall fun y => (hgb y).trans (hexp N hN0 c hc y))).1
  set F : Plane → ℝ := fun y => f y + r ^ 2 * η * ⟪b y, ∇ v y⟫ with hF
  have hFm : Measurable F := hf.add (hgm.const_mul _)
  set K := M + r ^ 2 * η * N with hK
  have hK0 : 0 ≤ K := by positivity
  have hFb (y : Plane) : |F y| ≤ K := by
    refine (abs_add_le _ _).trans (add_le_add (hM y) ?_)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hgb y) (by positivity)
  obtain ⟨-, hw1, hwb, hww⟩ := hsol η r b hη hr le_rfl hb hb1 F x K hFm.aestronglyMeasurable
    (.of_forall fun y => (hFb y).trans (hexp K hK0 c hc y))
  have hvw' : IsWeakDriftSol univ η b (r ^ 2)⁻¹ (fun y => (r ^ 2)⁻¹ * F y) v (∇ v) := by
    intro φ hφ
    have h1 := hvw φ hφ
    have j1 : Integrable fun y => (r ^ 2)⁻¹ * (v y * φ y) + ⟪∇ v y, ∇ φ y⟫ := by
      have h2 := KilledB.integrableOn_lhs (η := 0) (θ := (r ^ 2)⁻¹) isOpen_univ hb hb1
        (KilledB.isH1Loc_of_contDiff hv1) hφ
      rw [integrableOn_univ] at h2
      refine h2.congr (.of_forall fun y => ?_)
      simp only
      ring
    have j2 : Integrable fun y => η * ⟪b y, ∇ v y⟫ * φ y :=
      (hφ.contDiff.continuous.integrable_of_hasCompactSupport hφ.compact).bdd_mul (c := η * N)
        (hgm.const_mul η).aestronglyMeasurable (.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη]
          exact mul_le_mul_of_nonneg_left (hgb y) hη)
    have j3 : Integrable fun y => (r ^ 2)⁻¹ * f y * φ y :=
      (hφ.contDiff.continuous.integrable_of_hasCompactSupport hφ.compact).bdd_mul
        (c := (r ^ 2)⁻¹ * M) (hf.const_mul _).aestronglyMeasurable (.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθ]
          exact mul_le_mul_of_nonneg_left (hM y) hθ.le)
    simp only [Measure.restrict_univ]
    calc _ = ∫ y, (((r ^ 2)⁻¹ * (v y * φ y) + ⟪∇ v y, ∇ φ y⟫) + η * ⟪b y, ∇ v y⟫ * φ y) :=
          integral_congr_ae (.of_forall fun y => by simp only; ring)
      _ = ∫ y, ((r ^ 2)⁻¹ * f y * φ y + η * ⟪b y, ∇ v y⟫ * φ y) := by
          rw [integral_add j1 j2, h1, integral_add j3 j2]
      _ = _ := integral_congr_ae (.of_forall fun y => by simp only [hF]; field_simp)
  obtain ⟨c', hc', huniq⟩ := hU (η * r)
  set w := resolventMean η b r F with hw
  have hd := KilledB.weakSol_sub isOpen_univ hb hb1 (KilledB.isH1Loc_of_contDiff hv1)
    (KilledB.isH1Loc_of_contDiff hw1) hvw' hww
  have hwK (y : Plane) : |w y| ≤ C * K := by
    have h1 := ((hsol η r b hη hr le_rfl hb hb1 F y K hFm.aestronglyMeasurable
      (.of_forall fun u => (hFb u).trans (le_mul_of_one_le_right hK0
        (Real.one_le_exp (by positivity))))).2.2.1 y).1
    simpa using h1
  have hvM (y : Plane) : |v y| ≤ M := by
    refine (hvb y).trans (le_of_eq ?_)
    field_simp
  have h0 := huniq η r b hη hr le_rfl hb hb1 _ _ x (M + C * K) (KilledB.isH1Loc_sub
    (KilledB.isH1Loc_of_contDiff hv1) (KilledB.isH1Loc_of_contDiff hw1))
    (.of_forall fun y => ?_) (.inl hd)
  · have h1 : v x = w x := by
      have h2 := (Continuous.ae_eq_iff_eq volume (hv1.continuous.sub hw1.continuous)
        continuous_const).1 h0
      exact sub_eq_zero.1 (congrFun h2 x)
    have h2 : w x = resolventMean η b r f x +
        r ^ 2 * η * resolventMean η b r (fun y => ⟪b y, ∇ v y⟫) x := by
      simp only [hw, resolventMean, hF]
      rw [integral_add (i1 x) ((i2 x).const_mul _), integral_const_mul]
    linarith
  · have h1 : |v y - w y| ≤ M + C * K := (abs_sub _ _).trans (add_le_add (hvM y) (hwK y))
    exact h1.trans (hexp _ ((abs_nonneg _).trans h1) c' hc' y)

/-- `|P_r f(x) - G_r * f(x)| ≤ Cηr²` for bounded functions with `|f(y)| ≤ |y-x|`, §5.1. -/
theorem exists_bounded_comparison (hL : Resolvent.Law.Stmt) (hS : Resolvent.Solves.Stmt)
    (hU : Resolvent.Unique.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ 1 → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → ∀ (f : Plane → ℝ) (x : Plane) (M : ℝ), Measurable f → (∀ y, |f y| ≤ M) →
    (∀ y, |f y| ≤ ‖y - x‖) →
      |resolventMean η b r f x - ∫ y, smoothing r (x - y) * f y| ≤ C * (η * r ^ 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_law_moments hL
  obtain ⟨C₂, hC₂, h2⟩ := exists_moments
  refine ⟨C₂ + 2 * C₁, by positivity, fun η r b hη hr hA hb hb1 f x M hf hM hfx => ?_⟩
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  set v : Plane → ℝ := fun x => ∫ y, yukawa (r ^ 2)⁻¹ (x - y) * ((r ^ 2)⁻¹ * f y) with hv
  have hvx : v x = ∫ y, smoothing r (x - y) * f y :=
    integral_congr_ae (.of_forall fun y => by simp only [smoothing]; ring)
  obtain ⟨hP, hi1, -, hm1⟩ := h1 η r b hη hr hA hb hb1 x
  obtain ⟨-, hi2, hm2⟩ := h2 r hr
  have hK := (Kernels.integrable_gradient_yukawa hθ).norm
  have hK1 := Kernels.integral_norm_gradient_yukawa_le hθ
  rw [sqrt_inv_sq hr, div_inv_eq_mul] at hK1
  have hK2 : ∫ z : Plane, ‖∇ (yukawa (r ^ 2)⁻¹) z‖ ≤ 2 * r :=
    hK1.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) hr.le)
  have hg (y : Plane) : ‖∇ v y‖ ≤ C₂ + 2 / r * ‖y - x‖ := by
    rw [((Bg.YukawaConv.proof _ hθ).1 (fun y => (r ^ 2)⁻¹ * f y) v ((r ^ 2)⁻¹ * M)
      (hf.const_mul _).aestronglyMeasurable (.of_forall fun y => by
        rw [abs_mul, abs_of_pos hθ]
        exact mul_le_mul_of_nonneg_left (hM y) hθ.le) fun _ => rfl).2.2.1 y,
      ← integral_sub_left_eq_self _ volume y]
    simp only [sub_sub_cancel]
    calc _ ≤ ∫ z, (r ^ 2)⁻¹ * (‖z‖ * ‖∇ (yukawa (r ^ 2)⁻¹) z‖ +
          ‖y - x‖ * ‖∇ (yukawa (r ^ 2)⁻¹) z‖) := by
          refine norm_integral_le_of_norm_le ((hi2.add (hK.const_mul _)).const_mul _)
            (.of_forall fun z => ?_)
          have h3 : |f (y - z)| ≤ ‖z‖ + ‖y - x‖ := by
            refine (hfx _).trans ?_
            rw [show y - z - x = -z + (y - x) by abel]
            exact (norm_add_le _ _).trans (by rw [norm_neg])
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hθ, ← add_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) hθ.le
      _ ≤ (r ^ 2)⁻¹ * (C₂ * r ^ 2 + ‖y - x‖ * (2 * r)) := by
          rw [integral_const_mul, integral_add hi2 (hK.const_mul _), integral_const_mul]
          exact mul_le_mul_of_nonneg_left (add_le_add hm2
            (mul_le_mul_of_nonneg_left hK2 (norm_nonneg _))) hθ.le
      _ = _ := by field_simp
  rw [resolventMean_eq hS hU hη hr hb hb1 hf hM (fun _ => rfl) x, ← hvx]
  have h3 : |resolventMean η b r (fun y => ⟪b y, ∇ v y⟫) x| ≤ C₂ + 2 * C₁ := by
    rw [resolventMean, ← Real.norm_eq_abs]
    calc _ ≤ ∫ y, (C₂ + 2 / r * ‖y - x‖) ∂(resolventLaw η b r x) := by
          refine norm_integral_le_of_norm_le ((integrable_const _).add (hi1.const_mul _))
            (.of_forall fun y => ?_)
          exact (abs_real_inner_le_norm _ _).trans
            ((mul_le_of_le_one_left (norm_nonneg _) (hb1 y)).trans (hg y))
      _ = C₂ + 2 / r * ∫ y, ‖y - x‖ ∂(resolventLaw η b r x) := by
          rw [integral_add (integrable_const _) (hi1.const_mul _), integral_const_mul]
          simp
      _ ≤ C₂ + 2 / r * (C₁ * r) := by gcongr
      _ = _ := by field_simp
  rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 * η)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ r ^ 2 * η)]

/-- The same for `f(y) = b(y)·(y-x)`: the disk of the cut-off increases. -/
theorem exists_comparison (hL : Resolvent.Law.Stmt) (hS : Resolvent.Solves.Stmt)
    (hU : Resolvent.Unique.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ 1 → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → ∀ x : Plane,
      |∫ y, ⟪b y, y - x⟫ ∂(resolventLaw η b r x) - ∫ y, smoothing r (x - y) * ⟪b y, y - x⟫| ≤
        C * (η * r ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_bounded_comparison hL hS hU
  obtain ⟨_, _, h1⟩ := exists_law_moments hL
  obtain ⟨_, _, h2⟩ := exists_moments
  refine ⟨C, hC, fun η r b hη hr hA hb hb1 x => ?_⟩
  set f : Plane → ℝ := fun y => ⟪b y, y - x⟫ with hf
  have hfm : Measurable f := (continuous_inner (𝕜 := ℝ)).measurable.comp
    (hb.prodMk (measurable_id.sub_const x))
  have hfx (y : Plane) : |f y| ≤ ‖y - x‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hb1 y))
  set F : ℕ → Plane → ℝ := fun n => (Metric.closedBall x n).indicator f with hF
  have hFm (n : ℕ) : Measurable (F n) := hfm.indicator measurableSet_closedBall
  have hFx (n : ℕ) (y : Plane) : |F n y| ≤ ‖y - x‖ :=
    (norm_indicator_le_norm_self f y).trans (hfx y)
  have hFn (n : ℕ) (y : Plane) : |F n y| ≤ n := by
    by_cases hy : y ∈ Metric.closedBall x (n : ℝ)
    · exact (hFx n y).trans (by rw [← dist_eq_norm]; exact hy)
    · simp only [hF, indicator_of_notMem hy, abs_zero]; positivity
  have hlim (y : Plane) : Tendsto (fun n => F n y) atTop (𝓝 (f y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈dist y x⌉₊] with n hn
    exact (indicator_of_mem (Metric.mem_closedBall.2 ((Nat.le_ceil _).trans
      (by exact_mod_cast hn))) f).symm
  have t1 : Tendsto (fun n => resolventMean η b r (F n) x) atTop
      (𝓝 (∫ y, f y ∂(resolventLaw η b r x))) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (hFm n).aestronglyMeasurable)
      (h1 η r b hη hr hA hb hb1 x).2.1 (fun n => .of_forall (hFx n)) (.of_forall hlim)
  have hG : Integrable fun y => ‖y - x‖ * smoothing r (x - y) := by
    refine ((h2 r hr).1.comp_sub_left x).congr (.of_forall fun y => ?_)
    simp only [norm_sub_rev]
  have hs := ((integrable_smoothing hr).comp_sub_left x).aestronglyMeasurable
  have t2 : Tendsto (fun n => ∫ y, smoothing r (x - y) * F n y) atTop
      (𝓝 (∫ y, smoothing r (x - y) * f y)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => hs.mul (hFm n).aestronglyMeasurable) hG (fun n => .of_forall fun y => ?_)
      (.of_forall fun y => (hlim y).const_mul _)
    rw [norm_mul, Real.norm_of_nonneg (smoothing_nonneg r _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hFx n y) (smoothing_nonneg r _)
  exact le_of_tendsto (t1.sub t2).abs (.of_forall fun n =>
    h η r b hη hr hA hb hb1 (F n) x n (hFm n) (hFn n) (hFx n))

end PlanarDrift.SmallA
