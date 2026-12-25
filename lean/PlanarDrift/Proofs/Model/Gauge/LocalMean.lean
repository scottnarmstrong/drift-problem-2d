module

public import PlanarDrift.Proofs.Model.Gauge.Residual
import PlanarDrift.Defs.FlowSpace
import PlanarDrift.Proofs.Bg.Basic.Gradient
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! The resolvents of two drifts (for `Gauge.Local`, §5.2): `P_b f = P_{b'} f + P_b F` with
`F = r²η (b'-b)·∇P_{b'}f`, by `Resolvent.Unique`. If the drifts are equal in a disk, then `F`
vanishes there, and `Resolvent.Solves` gives the decay. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.GaugeLemmas

open Spaces

variable {η r : ℝ} {b : Plane → Plane}

/-- The terms of the weak equation of a function of class `C¹` are integrable. -/
theorem integrable_weak (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {u : Plane → ℝ} {φ : Plane → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : IsTest univ φ) :
    Integrable (fun x => ⟪∇ u x, ∇ φ x⟫) ∧ Integrable (fun x => ⟪b x, ∇ u x⟫ * φ x) ∧
      Integrable fun x => u x * φ x := by
  have cu := Basic.continuous_gradient hu
  refine ⟨?_, ?_, integrable_cont_mul_test hu.continuous hφ⟩
  · refine (cu.inner hφ.continuous_gradient).integrable_of_hasCompactSupport
      (hφ.hasCompactSupport_gradient.mono' fun x hx => ?_)
    refine subset_tsupport _ fun h0 => hx ?_
    simp [h0]
  · refine (integrable_cont_mul_test cu.norm hφ).mono
      ((hb.aestronglyMeasurable.inner cu.aestronglyMeasurable).mul
        hφ.continuous.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_mul, norm_mul, norm_norm]
    refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) (hb1 x)

theorem weak_split (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {u : Plane → ℝ} {φ : Plane → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : IsTest univ φ) (η θ : ℝ) :
    ∫ x in univ, (⟪∇ u x, ∇ φ x⟫ + (η * ⟪b x, ∇ u x⟫ + θ * u x) * φ x) =
      (∫ x, ⟪∇ u x, ∇ φ x⟫) + η * (∫ x, ⟪b x, ∇ u x⟫ * φ x) + θ * ∫ x, u x * φ x := by
  obtain ⟨h1, h2, h3⟩ := integrable_weak hb hb1 hu hφ
  rw [Measure.restrict_univ, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h1 (h2.const_mul η)]
  have h4 : Integrable fun x => ⟪∇ u x, ∇ φ x⟫ + η * (⟪b x, ∇ u x⟫ * φ x) := h1.add (h2.const_mul η)
  rw [← integral_add h4 (h3.const_mul θ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  ring

theorem gradient_sub' {u v : Plane → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : Plane) :
    ∇ (fun x => u x - v x) x = ∇ u x - ∇ v x := by
  simp only [gradient]
  rw [fderiv_fun_sub (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x), map_sub]

/-- Two bounded solutions of class `C¹` of the same equation are equal. -/
theorem eq_of_weak (hU : Resolvent.Unique.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {u v g : Plane → ℝ} {M : ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hM : ∀ x, |u x| ≤ M ∧ |v x| ≤ M) (h1 : IsWeakDriftSol univ η b (r ^ 2)⁻¹ g u (∇ u))
    (h2 : IsWeakDriftSol univ η b (r ^ 2)⁻¹ g v (∇ v)) : u = v := by
  obtain ⟨c, hc, h⟩ := hU (η * r)
  have hw : ContDiff ℝ 1 fun x => u x - v x := hu.sub hv
  have h3 := h η r b hη hr le_rfl hb hb1 (fun x => u x - v x) (∇ fun x => u x - v x) 0 (2 * M)
    (fun z l _ => LocalSpace.isH1_of_contDiff hw z l) (.of_forall fun x => ?_) (.inl fun φ hφ => ?_)
  · have h4 : (fun x => u x - v x) = fun _ => 0 :=
      (hw.continuous.ae_eq_iff_eq volume continuous_const).1 h3
    exact funext fun x => sub_eq_zero.1 (congrFun h4 x)
  · have h5 : 0 ≤ M := (abs_nonneg _).trans (hM x).1
    calc |u x - v x| ≤ M + M := (abs_sub _ _).trans (add_le_add (hM x).1 (hM x).2)
      _ = 2 * M * 1 := by ring
      _ ≤ _ := by gcongr; exact Real.one_le_exp (by positivity)
  · have e1 := h1 φ hφ
    have e2 := h2 φ hφ
    obtain ⟨u1, u2, u3⟩ := integrable_weak hb hb1 hu hφ
    obtain ⟨v1, v2, v3⟩ := integrable_weak hb hb1 hv hφ
    rw [weak_split hb hb1 hu hφ] at e1
    rw [weak_split hb hb1 hv hφ] at e2
    rw [weak_split hb hb1 hw hφ]
    simp only [gradient_sub' hu hv, inner_sub_left, inner_sub_right, sub_mul, Pi.zero_apply,
      zero_mul, integral_zero]
    rw [integral_sub u1 v1, integral_sub u2 v2, integral_sub u3 v3]
    linarith

/-- The facts of `Resolvent.Solves` for a bounded function, with a nonnegative constant. -/
theorem exists_solves (hS : Resolvent.Solves.Stmt) (A : ℝ) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
    ∀ (η r : ℝ) (b : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ∀ (f : Plane → ℝ) (B : ℝ), AEStronglyMeasurable f volume → (∀ᵐ x, |f x| ≤ B) →
    ContDiff ℝ 1 (resolventMean η b r f) ∧
    (∀ x, |resolventMean η b r f x| ≤ C * B ∧ ‖∇ (resolventMean η b r f) x‖ ≤ C / r * B) ∧
    (∀ x, Integrable f (resolventLaw η b r x)) ∧
    IsWeakDriftSol univ η b (r ^ 2)⁻¹ (fun x => (r ^ 2)⁻¹ * f x) (resolventMean η b r f)
      (∇ (resolventMean η b r f)) ∧
    ∀ (x : Plane) (D : ℝ), (∀ᵐ y, |f y| ≤ D * Real.exp (c * ‖y - x‖ / r)) →
      |resolventMean η b r f x| ≤ C * D ∧ ‖∇ (resolventMean η b r f) x‖ ≤ C / r * D := by
  obtain ⟨C, c, hc, h⟩ := hS A
  refine ⟨max C 0, c, le_max_right _ _, hc, fun η r b hη hr hA hb hb1 f B hf hB => ?_⟩
  have key (x : Plane) (D : ℝ) (hD : ∀ᵐ y, |f y| ≤ D * Real.exp (c * ‖y - x‖ / r)) :
      |resolventMean η b r f x| ≤ max C 0 * D ∧
        ‖∇ (resolventMean η b r f) x‖ ≤ max C 0 / r * D := by
    obtain ⟨y, hy⟩ := hD.exists
    have hD0 : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hy) (Real.exp_pos _)
    obtain ⟨-, -, h3, -⟩ := h η r b hη hr hA hb hb1 f x D hf hD
    have h4 := h3 x
    simp only [sub_self, norm_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at h4
    refine ⟨h4.1.trans ?_, h4.2.trans ?_⟩
    all_goals gcongr; exact le_max_left _ _
  have hB' (x : Plane) : ∀ᵐ y, |f y| ≤ B * Real.exp (c * ‖y - x‖ / r) := by
    filter_upwards [hB] with y hy
    exact hy.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hy)
      (Real.one_le_exp (by positivity)))
  obtain ⟨h1, h2, -, h4⟩ := h η r b hη hr hA hb hb1 f 0 B hf (hB' 0)
  exact ⟨h2, fun x => key x B (hB' x), h1, h4, key⟩

/-- `r²η (b'-b)·∇u`. -/
@[expose] noncomputable def diffSrc (η r : ℝ) (b b' : Plane → Plane) (u : Plane → ℝ) (y : Plane) :
    ℝ := r ^ 2 * η * ⟪b' y - b y, ∇ u y⟫

variable {b' : Plane → Plane}

theorem aesm_diffSrc (hb : Measurable b) (hb' : Measurable b') {u : Plane → ℝ}
    (hu : ContDiff ℝ 1 u) : AEStronglyMeasurable (diffSrc η r b b' u) volume :=
  ((hb'.sub hb).aestronglyMeasurable.inner
    (Basic.continuous_gradient hu).aestronglyMeasurable).const_mul _

theorem abs_diffSrc_le (hη : 0 ≤ η) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hb1' : ∀ x, ‖b' x‖ ≤ 1)
    (u : Plane → ℝ) (y : Plane) : |diffSrc η r b b' u y| ≤ r ^ 2 * η * (2 * ‖∇ u y‖) := by
  rw [diffSrc, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by positivity)
  refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  linarith [hb1 y, hb1' y]

/-- `P_b f = P_{b'} f + P_b F`, with the gradients. -/
theorem mean_diff (hS : Resolvent.Solves.Stmt) (hU : Resolvent.Unique.Stmt) (hη : 0 ≤ η)
    (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hb' : Measurable b')
    (hb1' : ∀ x, ‖b' x‖ ≤ 1) {f : Plane → ℝ} {B : ℝ} (hf : AEStronglyMeasurable f volume)
    (hB : ∀ᵐ x, |f x| ≤ B) (x : Plane) :
    resolventMean η b r f x - resolventMean η b' r f x =
        resolventMean η b r (diffSrc η r b b' (resolventMean η b' r f)) x ∧
      ∇ (resolventMean η b r f) x - ∇ (resolventMean η b' r f) x =
        ∇ (resolventMean η b r (diffSrc η r b b' (resolventMean η b' r f))) x := by
  obtain ⟨C, c, hC, hc, h⟩ := exists_solves hS (η * r)
  obtain ⟨u1, u2, u3, u4, -⟩ := h η r b hη hr le_rfl hb hb1 f B hf hB
  obtain ⟨v1, v2, v3, v4, -⟩ := h η r b' hη hr le_rfl hb' hb1' f B hf hB
  set u := resolventMean η b r f
  set v := resolventMean η b' r f
  set F := diffSrc η r b b' v with hF
  have mF : AEStronglyMeasurable F volume := aesm_diffSrc hb hb' v1
  have bF : ∀ᵐ y, |F y| ≤ r ^ 2 * η * (2 * (C / r * B)) := .of_forall fun y =>
    (abs_diffSrc_le hη hb1 hb1' v y).trans (by gcongr; exact (v2 y).2)
  obtain ⟨w1, w2, w3, w4, -⟩ := h η r b hη hr le_rfl hb hb1 F _ mF bF
  set w := resolventMean η b r F
  have hs : ContDiff ℝ 1 fun x => u x - v x := u1.sub v1
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have hweak : IsWeakDriftSol univ η b (r ^ 2)⁻¹ (fun x => (r ^ 2)⁻¹ * F x) (fun x => u x - v x)
      (∇ fun x => u x - v x) := fun φ hφ => by
    have e1 := u4 φ hφ
    have e2 := v4 φ hφ
    obtain ⟨i1, i2, i3⟩ := integrable_weak hb hb1 u1 hφ
    obtain ⟨j1, j2, j3⟩ := integrable_weak hb hb1 v1 hφ
    obtain ⟨-, k2, -⟩ := integrable_weak hb' hb1' v1 hφ
    rw [weak_split hb hb1 u1 hφ] at e1
    rw [weak_split hb' hb1' v1 hφ] at e2
    rw [weak_split hb hb1 hs hφ]
    have e3 : ∫ x in univ, (r ^ 2)⁻¹ * F x * φ x =
        η * (∫ x, ⟪b' x, ∇ v x⟫ * φ x) - η * ∫ x, ⟪b x, ∇ v x⟫ * φ x := by
      rw [Measure.restrict_univ, ← mul_sub, ← integral_sub k2 j2, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hF, diffSrc, inner_sub_left]
      field_simp
    simp only [gradient_sub' u1 v1, inner_sub_left, inner_sub_right, sub_mul]
    rw [e3, integral_sub i1 j1, integral_sub i2 j2, integral_sub i3 j3]
    linarith
  set M := max (C * B + C * B) (C * (r ^ 2 * η * (2 * (C / r * B)))) with hM
  have e : (fun x => u x - v x) = w := eq_of_weak (M := M) hU hη hr hb hb1 hs w1
    (fun x => ⟨((abs_sub _ _).trans (add_le_add (u2 x).1 (v2 x).1)).trans (le_max_left _ _),
      (w2 x).1.trans (le_max_right _ _)⟩) hweak w4
  exact ⟨congrFun e x, by rw [← gradient_sub' u1 v1, e]⟩

/-- An exponential weight for a function which vanishes in a disk. -/
theorem ae_weight {F : Plane → ℝ} {x : Plane} {m κ K : ℝ} (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hF : ∀ᵐ y, |F y| ≤ K) (h0 : ∀ᵐ y ∂volume.restrict (Metric.ball x m), F y = 0) :
    ∀ᵐ y, |F y| ≤ K * Real.exp (-(κ * m)) * Real.exp (κ * ‖y - x‖) := by
  filter_upwards [hF, (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 h0] with y h1 h2
  by_cases hy : y ∈ Metric.ball x m
  · rw [h2 hy, abs_zero]; positivity
  · rw [Metric.mem_ball, not_lt, dist_eq_norm] at hy
    rw [mul_assoc, ← Real.exp_add]
    refine h1.trans (le_mul_of_one_le_right hK (Real.one_le_exp ?_))
    nlinarith

/-- The first clause of `Gauge.Local`. -/
theorem local_mean (hS : Resolvent.Solves.Stmt) (hU : Resolvent.Unique.Stmt) (A : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (η r : ℝ) (b b' : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → Measurable b' → (∀ x, ‖b' x‖ ≤ 1) →
    ∀ (x : Plane) (m : ℝ), (∀ᵐ y ∂volume.restrict (Metric.ball x m), b y = b' y) →
    ∀ (f : Plane → ℝ) (B : ℝ), AEStronglyMeasurable f volume → (∀ᵐ y, |f y| ≤ B) →
      |resolventMean η b r f x - resolventMean η b' r f x| ≤
        C * B * Real.exp (-(c * m / r)) ∧
      ‖∇ (resolventMean η b r f) x - ∇ (resolventMean η b' r f) x‖ ≤
        C / r * B * Real.exp (-(c * m / r)) := by
  obtain ⟨C, c, hC, hc, h⟩ := exists_solves hS A
  refine ⟨C * (2 * |A| * C), c, by positivity, hc,
    fun η r b b' hη hr hA hb hb1 hb' hb1' x m hbb f B hf hB => ?_⟩
  have hB0 : 0 ≤ B := by
    obtain ⟨y, hy⟩ := hB.exists
    exact (abs_nonneg _).trans hy
  obtain ⟨v1, v2, -, -, -⟩ := h η r b' hη hr hA hb' hb1' f B hf hB
  set F := diffSrc η r b b' (resolventMean η b' r f) with hF
  have mF : AEStronglyMeasurable F volume := aesm_diffSrc hb hb' v1
  have bF : ∀ᵐ y, |F y| ≤ 2 * |A| * C * B := .of_forall fun y => by
    refine (abs_diffSrc_le hη hb1 hb1' _ y).trans ?_
    calc _ ≤ r ^ 2 * η * (2 * (C / r * B)) := by gcongr; exact (v2 y).2
      _ = 2 * (η * r) * C * B := by field_simp
      _ ≤ _ := by gcongr; exact hA.trans (le_abs_self A)
  have h0 : ∀ᵐ y ∂volume.restrict (Metric.ball x m), F y = 0 := by
    filter_upwards [hbb] with y hy
    simp [hF, diffSrc, hy]
  have hw := ae_weight (κ := c / r) (by positivity) (by positivity) bF h0
  obtain ⟨-, -, -, -, w⟩ := h η r b hη hr hA hb hb1 F _ mF bF
  have h1 := w x (2 * |A| * C * B * Real.exp (-(c / r * m))) (hw.mono fun y hy => by
    rwa [show c * ‖y - x‖ / r = c / r * ‖y - x‖ by ring])
  obtain ⟨e1, e2⟩ := mean_diff hS hU hη hr hb hb1 hb' hb1' hf hB x
  rw [e1, e2, show c * m / r = c / r * m by ring]
  exact ⟨h1.1.trans_eq (by ring), h1.2.trans_eq (by ring)⟩

theorem exp_mono {c c₁ m r : ℝ} (h : c ≤ c₁) (hm : 0 ≤ m) (hr : 0 < r) :
    Real.exp (-(c₁ * m / r)) ≤ Real.exp (-(c * m / r)) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  gcongr

/-- The mean of a bounded field, by components. -/
theorem mean_apply (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (x : Plane) (i : Fin 2) :
    resolventMean η b r b x i = resolventMean η b r (fun y => b y i) x := by
  obtain ⟨C, c, -, h⟩ := hL (η * r)
  have := ((h η r b hη hr le_rfl hb hb1).2 x).1
  have hi : Integrable b (resolventLaw η b r x) :=
    Integrable.of_bound hb.aestronglyMeasurable 1 (.of_forall hb1)
  exact ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm hi).symm

/-- The second clause of `Gauge.Local`. -/
theorem local_drift (hS : Resolvent.Solves.Stmt) (hU : Resolvent.Unique.Stmt)
    (hL : Resolvent.Law.Stmt) (A : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (η r : ℝ) (b b' : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → Measurable b' → (∀ x, ‖b' x‖ ≤ 1) →
    ∀ (x : Plane) (m : ℝ), 0 ≤ m →
    (∀ᵐ y ∂volume.restrict (Metric.ball x m), b y = b' y) →
      ‖resolventMean η b r b x - resolventMean η b' r b' x‖ ≤ C * Real.exp (-(c * m / r)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := local_mean hS hU A
  obtain ⟨C, c, hC, hc, h⟩ := exists_solves hS A
  refine ⟨2 * (C₁ + 2 * C), min c₁ c, by positivity, by positivity,
    fun η r b b' hη hr hA hb hb1 hb' hb1' x m hm hbb => ?_⟩
  refine (Basic.norm_le_two_mul (K := (C₁ + 2 * C) * Real.exp (-(min c₁ c * m / r))) fun i =>
      ?_).trans_eq
    (by ring)
  have hcoord {b : Plane → Plane} (hb : Measurable b) :
      AEStronglyMeasurable (fun y => b y i) volume :=
    ((by fun_prop : Measurable fun v : Plane => v i).comp hb).aestronglyMeasurable
  have hbd {b : Plane → Plane} (hb1 : ∀ x, ‖b x‖ ≤ 1) : ∀ᵐ y : Plane, |b y i| ≤ 1 :=
    .of_forall fun y => (PiLp.norm_apply_le (b y) i).trans (hb1 y)
  have e1 := (h₁ η r b b' hη hr hA hb hb1 hb' hb1' x m hbb _ 1 (hcoord hb) (hbd hb1)).1
  obtain ⟨-, -, i1, -, -⟩ := h η r b' hη hr hA hb' hb1' _ 1 (hcoord hb) (hbd hb1)
  obtain ⟨-, -, i2, -, -⟩ := h η r b' hη hr hA hb' hb1' _ 1 (hcoord hb') (hbd hb1')
  have bF : ∀ᵐ y : Plane, |b y i - b' y i| ≤ 2 := by
    filter_upwards [hbd hb1, hbd hb1'] with y h3 h4
    exact (abs_sub _ _).trans (by linarith)
  have h0 : ∀ᵐ y ∂volume.restrict (Metric.ball x m), b y i - b' y i = 0 := by
    filter_upwards [hbb] with y hy
    rw [hy, sub_self]
  have hw := ae_weight (κ := c / r) (by positivity) (by positivity) bF h0
  obtain ⟨-, -, -, -, w⟩ := h η r b' hη hr hA hb' hb1' (fun y => b y i - b' y i) 2
    ((hcoord hb).sub (hcoord hb')) bF
  have e2 := (w x (2 * Real.exp (-(c / r * m))) (hw.mono fun y hy => by
    rwa [show c * ‖y - x‖ / r = c / r * ‖y - x‖ by ring])).1
  have e3 : resolventMean η b' r (fun y => b y i - b' y i) x =
      resolventMean η b' r (fun y => b y i) x - resolventMean η b' r (fun y => b' y i) x :=
    integral_sub (i1 x) (i2 x)
  rw [e3, show c / r * m = c * m / r by ring] at e2
  rw [PiLp.sub_apply, mean_apply hL hη hr hb hb1, mean_apply hL hη hr hb' hb1']
  have m1 := exp_mono (min_le_left c₁ c) hm hr
  have m2 := exp_mono (min_le_right c₁ c) hm hr
  refine (abs_sub_le _ (resolventMean η b' r (fun y => b y i) x) _).trans ?_
  calc _ ≤ C₁ * 1 * Real.exp (-(min c₁ c * m / r)) +
        C * (2 * Real.exp (-(min c₁ c * m / r))) :=
        add_le_add (e1.trans (by gcongr)) (e2.trans (by gcongr))
    _ = _ := by ring

end PlanarDrift.GaugeLemmas
