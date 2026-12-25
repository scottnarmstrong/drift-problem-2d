module

public import PlanarDrift.Proofs.Excess.Mean.Equation
import PlanarDrift.Defs.FlowSpace
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! `Excess.SecondMoment`, §12.4: `𝐄ˣ[(p·(X-x))²] = ξ(x)² + P_r(ξ² + 2r²|∇Φ|²)(x)`.

The equation of `Φ_x²`, `Φ_x = Φ - p·x`, by the product rule in weak form, and uniqueness of the
resolvent equation for functions of quadratic growth. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ExcMean

variable {η r : ℝ}

private lemma sq_le_exp {c t : ℝ} (hc : 0 < c) (hr : 0 < r) (ht : 0 ≤ t) :
    t ^ 2 ≤ 2 * (r / c) ^ 2 * Real.exp (c * t / r) := by
  have h0 : 0 ≤ c * t / r := div_nonneg (mul_nonneg hc.le ht) hr.le
  have h1 := Real.quadratic_le_exp_of_nonneg h0
  have h2 : (c * t / r) ^ 2 ≤ 2 * Real.exp (c * t / r) := by linarith only [h0, h1]
  calc t ^ 2 = (r / c) ^ 2 * (c * t / r) ^ 2 := by field_simp
    _ ≤ (r / c) ^ 2 * (2 * Real.exp (c * t / r)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

/-- The second moment of the displacement is bounded uniformly in the drift and the point. -/
lemma law_sq (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : Drift) (x : Plane),
      Integrable (fun y => ‖y - x‖ ^ 2) (resolventLaw η b r x) ∧
      ∫ y, ‖y - x‖ ^ 2 ∂(resolventLaw η b r x) ≤ M := by
  obtain ⟨C, c, hc, h⟩ := hL (η * r)
  refine ⟨2 * (r / c) ^ 2 * |C|, by positivity, fun b x => ?_⟩
  obtain ⟨-, h2⟩ := h η r b hη hr le_rfl (Drift.measurable_coe b) (Drift.norm_value_le b)
  obtain ⟨hp, he⟩ := h2 x
  have hm : Measurable fun y : Plane => Real.exp (c * ‖y - x‖ / r) := by fun_prop
  have hi : Integrable (fun y => Real.exp (c * ‖y - x‖ / r)) (resolventLaw η b r x) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le)]
    exact he.trans_lt ENNReal.ofReal_lt_top
  have hle : ∫ y, Real.exp (c * ‖y - x‖ / r) ∂(resolventLaw η b r x) ≤ |C| := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le)
      hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg _)
      (he.trans (ENNReal.ofReal_le_ofReal (le_abs_self C)))
  have hpt : ∀ y : Plane, ‖y - x‖ ^ 2 ≤ 2 * (r / c) ^ 2 * Real.exp (c * ‖y - x‖ / r) :=
    fun y => sq_le_exp hc hr (norm_nonneg _)
  have hint : Integrable (fun y => ‖y - x‖ ^ 2) (resolventLaw η b r x) := by
    refine Integrable.mono' (hi.const_mul (2 * (r / c) ^ 2))
      (by fun_prop : Measurable fun y : Plane => ‖y - x‖ ^ 2).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt y
  refine ⟨hint, ?_⟩
  calc ∫ y, ‖y - x‖ ^ 2 ∂(resolventLaw η b r x)
      ≤ ∫ y, 2 * (r / c) ^ 2 * Real.exp (c * ‖y - x‖ / r) ∂(resolventLaw η b r x) :=
        integral_mono hint (hi.const_mul _) hpt
    _ ≤ 2 * (r / c) ^ 2 * |C| := by rw [integral_const_mul]; gcongr

/-- A function of quadratic growth has exponential growth with any rate. -/
lemma quad_le_exp {c t : ℝ} (hc : 0 < c) (hr : 0 < r) (ht : 0 ≤ t) :
    1 + t ^ 2 ≤ (1 + 2 * (r / c) ^ 2) * Real.exp (c * t / r) := by
  have h1 : 1 ≤ Real.exp (c * t / r) :=
    Real.one_le_exp (div_nonneg (mul_nonneg hc.le ht) hr.le)
  linarith only [h1, sq_le_exp hc hr ht]

lemma isCoeff_one (U : Set Plane) : IsCoeff U (fun _ => 1) 0 where
  aestronglyMeasurable_rho := aestronglyMeasurable_const
  aestronglyMeasurable_k := aestronglyMeasurable_const
  bounds := ⟨1, one_pos, ae_of_all _ fun x => by simp⟩

/-- `ξ` is of class `C¹`. -/
lemma contDiff_meanShift (hP : Resolvent.Poly.Stmt) (hL : Resolvent.Law.Stmt)
    (hS : Resolvent.Solves.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (p : Plane) :
    ContDiff ℝ 1 (meanShift η b r p) := by
  obtain ⟨K, -, hK⟩ := dot_solves hS hη hr
  have : meanShift η b r p = fun y => -(r ^ 2 * η) * resolventMean η b r (dotDrift p b) y :=
    funext fun y => meanShift_eq hP hL hη hr b p y
  rw [this]
  exact contDiff_const.mul (hK b p).1

lemma contDiff_phi (hP : Resolvent.Poly.Stmt) (hL : Resolvent.Law.Stmt)
    (hS : Resolvent.Solves.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (p : Plane) (c : ℝ) :
    ContDiff ℝ 1 (fun y => ⟪p, y⟫ + meanShift η b r p y - c) :=
  ((innerSL ℝ p).contDiff.add (contDiff_meanShift hP hL hS hη hr b p)).sub contDiff_const

lemma gradient_phi_sub (hP : Resolvent.Poly.Stmt) (hL : Resolvent.Law.Stmt)
    (hS : Resolvent.Solves.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (p : Plane) (c : ℝ)
    (x : Plane) :
    HasFDerivAt (fun y => ⟪p, y⟫ + meanShift η b r p y - c)
      (innerSL ℝ p + fderiv ℝ (meanShift η b r p) x) x ∧
    ∇ (fun y => ⟪p, y⟫ + meanShift η b r p y - c) x = positionGrad η b r p x := by
  have hd := (contDiff_meanShift hP hL hS hη hr b p).differentiable one_ne_zero x
  have h := (hasFDerivAt_phi hd p).sub_const c
  refine ⟨h, ext_inner_right ℝ fun v => ?_⟩
  rw [inner_gradient', h.fderiv, positionGrad, inner_add_left, inner_gradient']
  rfl

lemma continuous_positionGrad (hP : Resolvent.Poly.Stmt) (hL : Resolvent.Law.Stmt)
    (hS : Resolvent.Solves.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (p : Plane) :
    Continuous (positionGrad η b r p) :=
  continuous_const.add
    (Basic.continuous_gradient (contDiff_meanShift hP hL hS hη hr b p))

private lemma integrable_inner {F G : Plane → Plane} (hF : Continuous F) (hG : Continuous G)
    (hGc : HasCompactSupport G) : Integrable (fun y => ⟪F y, G y⟫) :=
  (hF.inner hG).integrable_of_hasCompactSupport (hGc.mono fun y hy h0 => hy (by simp [h0]))

private lemma integrable_drift (hη : 0 ≤ η) (b : Drift) {G : Plane → Plane} (hG : Continuous G)
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun y => (η * ⟪b y, G y⟫) * ψ y) := by
  have hbG : AEStronglyMeasurable (fun y => ⟪b y, G y⟫) volume :=
    (Measurable.inner (𝕜 := ℝ) (Drift.measurable_coe b) hG.measurable).aestronglyMeasurable
  obtain ⟨M, hM⟩ := hψc.isCompact.exists_bound_of_continuousOn hG.continuousOn
  have h0 : IntegrableOn (fun y => (η * ⟪b y, G y⟫) * ψ y) (tsupport ψ) := by
    refine (hψ.integrable_of_hasCompactSupport hψc).integrableOn.bdd_mul
      (c := η * M) (hbG.const_mul η).restrict
      ((ae_restrict_mem (isClosed_tsupport ψ).measurableSet).mono fun y hy => ?_)
    rw [norm_mul, Real.norm_of_nonneg hη]
    refine mul_le_mul_of_nonneg_left ?_ hη
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (Drift.norm_value_le b y)).trans (hM y hy))
  exact h0.integrable_of_forall_notMem_eq_zero fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

/-- `𝓛Φ = -ξ/r²`, tested with functions of class `C¹` with compact support. -/
lemma phi_weak_c1 (hP : Resolvent.Poly.Stmt) (hL : Resolvent.Law.Stmt)
    (hS : Resolvent.Solves.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (p : Plane)
    (ψ : Plane → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, (⟪positionGrad η b r p x, ∇ ψ x⟫ + (η * ⟪b x, positionGrad η b r p x⟫) * ψ x) =
      ∫ x, -(meanShift η b r p x / r ^ 2) * ψ x := by
  obtain ⟨l, hl, hsub⟩ : ∃ l : ℝ, 0 < l ∧ tsupport ψ ⊆ openSquare 0 l := by
    obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : Plane)
    refine ⟨2 * (|R| + 1), by positivity, fun x hx i => ?_⟩
    have h1 : ‖x‖ ≤ R := by simpa using hR hx
    have h2 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    have h3 := le_abs_self R
    simp only [PiLp.zero_apply, sub_zero]
    linarith
  set U := openSquare 0 l with hU
  set G := positionGrad η b r p with hG
  have hGc : Continuous G := continuous_positionGrad hP hL hS hη hr b p
  have hξc : Continuous (meanShift η b r p) := (contDiff_meanShift hP hL hS hη hr b p).continuous
  have hbm := Drift.measurable_coe b
  set q : Plane → ℝ := fun x => -(meanShift η b r p x / r ^ 2) - η * ⟪b x, G x⟫ with hq
  have hbG : AEStronglyMeasurable (fun x => ⟪b x, G x⟫) volume :=
    (Measurable.inner (𝕜 := ℝ) hbm hGc.measurable).aestronglyMeasurable
  have := Spaces.isFiniteMeasure_openSquare 0 l
  have hGm : MemLp G 2 (volume.restrict U) := memLp_square_of_continuous hGc 2 0 l
  have hqm : MemLp q 2 (volume.restrict U) := by
    have h1 : MemLp (fun x => -(meanShift η b r p x / r ^ 2)) 2 (volume.restrict U) :=
      memLp_square_of_continuous (hξc.div_const _).neg 2 0 l
    have h2 : MemLp (fun x => ⟪b x, G x⟫) 2 (volume.restrict U) := by
      refine hGm.norm.of_le hbG.restrict (ae_of_all _ fun x => ?_)
      rw [norm_norm]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (Drift.norm_value_le b x))
    exact h1.sub (h2.const_mul η)
  have hweak : IsWeakSol U (fun _ => 1) 0 0 q G := by
    intro φ hφ
    have h1 := phi_weak hP hL hS hη hr b p φ (hφ.mono (subset_univ _))
    have i1 : Integrable (fun x => ⟪G x, ∇ φ x⟫) :=
      integrable_inner hGc hφ.continuous_gradient hφ.hasCompactSupport_gradient
    have i2 := integrable_drift hη b hGc hφ.continuous hφ.compact
    have i3 : Integrable (fun x => -(meanShift η b r p x / r ^ 2) * φ x) :=
      ((hξc.div_const _).neg.mul hφ.continuous).integrable_of_hasCompactSupport
        hφ.compact.mul_left
    rw [integral_add i1 i2] at h1
    have e1 : ∫ x in U, ⟪flux (fun _ => 1) 0 G x, ∇ φ x⟫ = ∫ x, ⟪G x, ∇ φ x⟫ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφ.gradient_eq_zero_of_notMem hx, inner_zero_right]]
      simp [flux]
    have e2 : ∫ x in U, (q x * φ x - ⟪(0 : Plane → Plane) x, ∇ φ x⟫) = ∫ x, q x * φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφ.eq_zero_of_notMem hx]; simp]
      simp
    have e3 : ∫ x, q x * φ x = (∫ x, -(meanShift η b r p x / r ^ 2) * φ x) -
        ∫ x, (η * ⟪b x, G x⟫) * φ x := by
      rw [← integral_sub i3 i2]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [hq]; ring)
    rw [e1, e2, e3, ← h1]
    ring
  have hψ10 := isH10_of_contDiff hψ hψc (z := 0) (l := l) hsub
  have hW := Bg.WeakSolH10.proof U (fun _ => 1) 0 0 G q (Spaces.isOpen_openSquare 0 l)
    (isCoeff_one U) MemLp.zero hqm hGm hweak ψ (∇ ψ) hψ10
  have hψ0 : ∀ x ∉ U, ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)
  have hgψ0 : ∀ x ∉ U, ∇ ψ x = 0 := fun x hx => by
    unfold gradient
    rw [fderiv_of_notMem_tsupport ℝ fun h => hx (hsub h), map_zero]
  have e1 : ∫ x in U, ⟪flux (fun _ => 1) 0 G x, ∇ ψ x⟫ = ∫ x, ⟪G x, ∇ ψ x⟫ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hgψ0 x hx, inner_zero_right]]
    simp [flux]
  have e2 : ∫ x in U, (q x * ψ x - ⟪(0 : Plane → Plane) x, ∇ ψ x⟫) = ∫ x, q x * ψ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hψ0 x hx]; simp]
    simp
  rw [e1, e2] at hW
  have hgψ : Continuous (∇ ψ) := Basic.continuous_gradient hψ
  have i1 : Integrable (fun x => ⟪G x, ∇ ψ x⟫) :=
    integrable_inner hGc hgψ
      ((hψc.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ Plane).symm))
  have i2 := integrable_drift hη b hGc hψ.continuous hψc
  have i3 : Integrable (fun x => -(meanShift η b r p x / r ^ 2) * ψ x) :=
    ((hξc.div_const _).neg.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have e3 : ∫ x, q x * ψ x = (∫ x, -(meanShift η b r p x / r ^ 2) * ψ x) -
      ∫ x, (η * ⟪b x, G x⟫) * ψ x := by
    rw [← integral_sub i3 i2]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [hq]; ring)
  rw [integral_add i1 i2, hW, e3]
  ring

/-- The weak equation of `Φ²` from the one of `Φ`, by the product rule. -/
private lemma weak_sq (hη : 0 ≤ η) (b : Drift) {c : ℝ} {Φ q f : Plane → ℝ} {G : Plane → Plane}
    (hΦ : ContDiff ℝ 1 Φ) (hG : Continuous G) (hq : Continuous q) (hgrad : ∀ y, ∇ Φ y = G y)
    (heq : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ y, (⟪G y, ∇ ψ y⟫ + (η * ⟪b y, G y⟫) * ψ y) = ∫ y, q y * ψ y)
    (hf : ∀ y, f y = 2 * Φ y * q y - 2 * ‖G y‖ ^ 2 + c * Φ y ^ 2) :
    IsWeakDriftSol univ η b c f (fun y => Φ y ^ 2) (fun y => (2 * Φ y) • G y) := by
  intro φ hφ
  simp only [Measure.restrict_univ]
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by exact_mod_cast le_top)
  have hφc := hφ.continuous
  set ψ : Plane → ℝ := fun y => 2 * Φ y * φ y with hψ
  have hψc : ContDiff ℝ 1 ψ := (contDiff_const.mul hΦ).mul hφ1
  have hψs : HasCompactSupport ψ := hφ.compact.mul_left
  have h1 := heq ψ hψc hψs
  have hgψ : ∀ y, ∇ ψ y = (2 * Φ y) • ∇ φ y + (2 * φ y) • G y := by
    intro y
    refine ext_inner_right ℝ fun w => ?_
    have h2 : HasFDerivAt ψ ((2 * Φ y) • fderiv ℝ φ y + φ y • ((2 : ℝ) • fderiv ℝ Φ y)) y :=
      ((hΦ.differentiable one_ne_zero y).hasFDerivAt.const_mul 2).mul
        (hφ1.differentiable one_ne_zero y).hasFDerivAt
    rw [inner_gradient', h2.fderiv, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_gradient', ← hgrad y, inner_gradient']
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  set Dv : Plane → Plane := fun y => (2 * Φ y) • G y with hDv
  have hDvc : Continuous Dv := (continuous_const.mul hΦ.continuous).smul hG
  have j1 : Integrable (fun y => ⟪Dv y, ∇ φ y⟫) :=
    integrable_inner hDvc hφ.continuous_gradient hφ.hasCompactSupport_gradient
  have j2 := integrable_drift hη b hDvc hφc hφ.compact
  have j3 : Integrable (fun y => c * Φ y ^ 2 * φ y) :=
    (continuous_const.mul (hΦ.continuous.pow 2)).mul hφc
      |>.integrable_of_hasCompactSupport hφ.compact.mul_left
  have j4 : Integrable (fun y => 2 * ‖G y‖ ^ 2 * φ y) :=
    (continuous_const.mul (hG.norm.pow 2)).mul hφc
      |>.integrable_of_hasCompactSupport hφ.compact.mul_left
  have j5 : Integrable (fun y => q y * ψ y) :=
    (hq.mul hψc.continuous).integrable_of_hasCompactSupport hψs.mul_left
  have e1 : ∫ y, (⟪G y, ∇ ψ y⟫ + (η * ⟪b y, G y⟫) * ψ y) =
      (∫ y, ⟪Dv y, ∇ φ y⟫) + (∫ y, 2 * ‖G y‖ ^ 2 * φ y) +
        ∫ y, (η * ⟪b y, Dv y⟫) * φ y := by
    refine Eq.trans ?_ ((integral_add (j1.add j4) j2).trans
      (congrArg (· + _) (integral_add j1 j4)))
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply]
    rw [hgψ y]
    simp only [hDv, inner_add_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, show ψ y = 2 * Φ y * φ y from rfl]
    ring
  have e2 : ∫ y, (⟪Dv y, ∇ φ y⟫ + (η * ⟪b y, Dv y⟫ + c * Φ y ^ 2) * φ y) =
      (∫ y, ⟪Dv y, ∇ φ y⟫) + (∫ y, (η * ⟪b y, Dv y⟫) * φ y) +
        ∫ y, c * Φ y ^ 2 * φ y := by
    refine Eq.trans ?_ ((integral_add (j1.add j2) j3).trans
      (congrArg (· + _) (integral_add j1 j2)))
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [Pi.add_apply]; ring)
  have e3 : ∫ y, f y * φ y = (∫ y, q y * ψ y) +
      (∫ y, c * Φ y ^ 2 * φ y) - ∫ y, 2 * ‖G y‖ ^ 2 * φ y := by
    refine Eq.trans ?_ ((integral_sub (j5.add j3) j4).trans
      (congrArg (· - _) (integral_add j5 j3)))
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply, hf, hψ]
    ring
  rw [e2, e3, ← h1, e1]
  ring

/-- The difference of two weak solutions with the same source solves the equation with source
`0`. -/
private lemma weak_sub (hη : 0 ≤ η) (b : Drift) {c : ℝ} {f v u : Plane → ℝ}
    {Dv Du : Plane → Plane} (hv : Continuous v) (hDv : Continuous Dv) (hu : Continuous u)
    (hDu : Continuous Du) (h1 : IsWeakDriftSol univ η b c f v Dv)
    (h2 : IsWeakDriftSol univ η b c f u Du) :
    IsWeakDriftSol univ η b c 0 (fun y => v y - u y) (fun y => Dv y - Du y) := by
  intro φ hφ
  have h1 := h1 φ hφ
  have h2 := h2 φ hφ
  simp only [Measure.restrict_univ] at h1 h2 ⊢
  have key : ∀ (s : Plane → ℝ) (Ds : Plane → Plane), Continuous s → Continuous Ds →
      Integrable (fun y => ⟪Ds y, ∇ φ y⟫ + (η * ⟪b y, Ds y⟫ + c * s y) * φ y) := by
    intro s Ds hs hDs
    have k1 : Integrable (fun y => ⟪Ds y, ∇ φ y⟫) :=
      integrable_inner hDs hφ.continuous_gradient hφ.hasCompactSupport_gradient
    have k2 := integrable_drift hη b hDs hφ.continuous hφ.compact
    have k3 : Integrable (fun y => c * s y * φ y) :=
      ((continuous_const.mul hs).mul hφ.continuous).integrable_of_hasCompactSupport
        hφ.compact.mul_left
    exact ((k1.add k2).add k3).congr (ae_of_all _ fun y => by simp only [Pi.add_apply]; ring)
  have e : ∫ y, (⟪Dv y - Du y, ∇ φ y⟫ + (η * ⟪b y, Dv y - Du y⟫ + c * (v y - u y)) * φ y) =
      (∫ y, (⟪Dv y, ∇ φ y⟫ + (η * ⟪b y, Dv y⟫ + c * v y) * φ y)) -
        ∫ y, (⟪Du y, ∇ φ y⟫ + (η * ⟪b y, Du y⟫ + c * u y) * φ y) := by
    rw [← integral_sub (key v Dv hv hDv) (key u Du hu hDu)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [e, h1, h2, sub_self]
  simp

end ExcMean

open ExcMean

theorem Excess.SecondMoment.proof : Excess.SecondMoment.Stmt := by
  have hP : Resolvent.Poly.Stmt :=
    Resolvent.Poly.proof
  have hS : Resolvent.Solves.Stmt :=
    Resolvent.Solves.proof
  have hL : Resolvent.Law.Stmt :=
    Resolvent.Law.proof
  have hU : Resolvent.Unique.Stmt :=
    Resolvent.Unique.proof
  intro η r b p hη hr x
  obtain ⟨cU, hcU, hUq⟩ := hU (η * r)
  obtain ⟨CS, cS, hcS, hSol⟩ := hS (η * r)
  obtain ⟨M, hM0, hM⟩ := law_sq hL hη.le hr
  set ξ := meanShift η b r p with hξ
  set G := positionGrad η b r p with hGd
  have hξc : ContDiff ℝ 1 ξ := contDiff_meanShift hP hL hS hη.le hr b p
  have hGc : Continuous G := continuous_positionGrad hP hL hS hη.le hr b p
  obtain ⟨Kξ, -, hKξ⟩ := dot_solves hS hη.le hr
  have hξb : ∀ y, |ξ y| ≤ r ^ 2 * η * (Kξ * ‖p‖) := fun y => by
    rw [hξ, meanShift_eq hP hL hη.le hr, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((hKξ b p).2.1 y).1 (by positivity)
  have hGb : ∀ y, ‖G y‖ ≤ ‖p‖ + r ^ 2 * η * (Kξ * ‖p‖) := fun y => by
    rw [hGd, positionGrad, gradient_meanShift_eq hP hL hS hη.le hr]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact ((hKξ b p).2.1 y).2
  set a := r ^ 2 * η * (Kξ * ‖p‖) with ha
  set g := ‖p‖ + a with hg
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (hξb 0)
  set Φ : Plane → ℝ := fun y => ⟪p, y⟫ + ξ y - ⟪p, x⟫ with hΦ
  have hΦe : ∀ y, Φ y = ⟪p, y - x⟫ + ξ y := fun y => by
    simp only [hΦ, inner_sub_right]; ring
  have hΦc : ContDiff ℝ 1 Φ := contDiff_phi hP hL hS hη.le hr b p _
  have hΦd := fun y => gradient_phi_sub hP hL hS hη.le hr b p ⟪p, x⟫ y
  set v : Plane → ℝ := fun y => Φ y ^ 2 with hv
  have hvc : ContDiff ℝ 1 v := hΦc.pow 2
  set f : Plane → ℝ := fun y => ⟪p, y - x⟫ ^ 2 - ξ y ^ 2 - 2 * r ^ 2 * ‖G y‖ ^ 2 with hf
  have hfc : Continuous f :=
    (((continuous_const.inner (continuous_id.sub continuous_const)).pow 2).sub
      (hξc.continuous.pow 2)).sub (continuous_const.mul (hGc.norm.pow 2))
  -- bounds of quadratic growth
  set B := 2 * ‖p‖ ^ 2 + 2 * a ^ 2 + 2 * r ^ 2 * g ^ 2 with hB
  have hp2 := sq_nonneg ‖p‖
  have ha2 := sq_nonneg a
  have hrg : 0 ≤ r ^ 2 * g ^ 2 := mul_nonneg (sq_nonneg r) (sq_nonneg g)
  have hB0 : 0 ≤ B := by linarith only [hB, hp2, ha2, hrg]
  have hip : ∀ y, ⟪p, y - x⟫ ^ 2 ≤ ‖p‖ ^ 2 * ‖y - x‖ ^ 2 := fun y => by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hξ2 : ∀ y, ξ y ^ 2 ≤ a ^ 2 := fun y => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hξb y) 2
  have hfb : ∀ y, |f y| ≤ B * (1 + ‖y - x‖ ^ 2) := fun y => by
    have h1 := hip y
    have h2 := hξ2 y
    have h3 : ‖G y‖ ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hGb y) 2
    have h4 : 2 * r ^ 2 * ‖G y‖ ^ 2 ≤ 2 * r ^ 2 * g ^ 2 := by gcongr
    have h5 : 0 ≤ 2 * r ^ 2 * ‖G y‖ ^ 2 := by positivity
    have h6 : |f y| ≤ ‖p‖ ^ 2 * ‖y - x‖ ^ 2 + (a ^ 2 + 2 * r ^ 2 * g ^ 2) := by
      have h7 := sq_nonneg ⟪p, y - x⟫
      have h8 := sq_nonneg (ξ y)
      have h9 := mul_nonneg hp2 (sq_nonneg ‖y - x‖)
      rw [abs_le]
      constructor <;> simp only [hf]
      · linarith only [h2, h4, h7, h9]
      · linarith only [h1, h5, h8, ha2, hrg]
    refine h6.trans ?_
    rw [mul_add, mul_one, add_comm B]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hB, hp2, ha2, hrg])
      (sq_nonneg _)) (by linarith only [hB, hp2, ha2, hrg])
  have hvb : ∀ y, |v y| ≤ B * (1 + ‖y - x‖ ^ 2) := fun y => by
    rw [abs_of_nonneg (sq_nonneg (Φ y) : 0 ≤ v y)]
    have h3 : v y ≤ 2 * ‖p‖ ^ 2 * ‖y - x‖ ^ 2 + 2 * a ^ 2 := by
      simp only [hv, hΦe]
      linarith only [add_sq_le (a := ⟪p, y - x⟫) (b := ξ y), hip y, hξ2 y]
    refine h3.trans ?_
    rw [mul_add, mul_one, add_comm B]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hB, ha2, hrg])
      (sq_nonneg _)) (by linarith only [hB, hp2, hrg])
  have hexp : ∀ {c : ℝ}, 0 < c → ∀ y, B * (1 + ‖y - x‖ ^ 2) ≤
      B * (1 + 2 * (r / c) ^ 2) * Real.exp (c * ‖y - x‖ / r) := fun hc y => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (quad_le_exp hc hr (norm_nonneg _)) hB0
  -- the resolvent of `f`
  have hbm := Drift.measurable_coe b
  obtain ⟨hfint, huc, -, hueq⟩ := hSol η r b hη.le hr le_rfl hbm (Drift.norm_value_le b) f x
    (B * (1 + 2 * (r / cS) ^ 2)) hfc.aestronglyMeasurable
    (ae_of_all _ fun y => (hfb y).trans (hexp hcS y))
  set u := resolventMean η b r f with hu
  have hub : ∀ y, |u y| ≤ B * (1 + 2 * M + 2 * ‖y - x‖ ^ 2) := by
    intro y
    have hprob := (law_integrable hL hη.le hr b y).1
    have hsq := hM b y
    have hbd : Integrable (fun w => B * (1 + 2 * ‖y - x‖ ^ 2 + 2 * ‖w - y‖ ^ 2))
        (resolventLaw η b r y) :=
      (((integrable_const (1 + 2 * ‖y - x‖ ^ 2)).add (hsq.1.const_mul 2))).const_mul B
    have h1 : |u y| ≤ ∫ w, B * (1 + 2 * ‖y - x‖ ^ 2 + 2 * ‖w - y‖ ^ 2)
        ∂(resolventLaw η b r y) := by
      rw [hu, resolventMean, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hbd (ae_of_all _ fun w => ?_)
      refine (Real.norm_eq_abs _).le.trans ((hfb w).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ hB0
      have h2 : ‖w - x‖ ≤ ‖w - y‖ + ‖y - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith only [h3, add_sq_le (a := ‖w - y‖) (b := ‖y - x‖)]
    have e : ∫ w, B * (1 + 2 * ‖y - x‖ ^ 2 + 2 * ‖w - y‖ ^ 2) ∂(resolventLaw η b r y) =
        B * (1 + 2 * ‖y - x‖ ^ 2 + 2 * ∫ w, ‖w - y‖ ^ 2 ∂(resolventLaw η b r y)) := by
      rw [integral_const_mul, integral_add (integrable_const _) (hsq.1.const_mul 2),
        integral_const_mul]
      simp
    refine h1.trans (e.le.trans (mul_le_mul_of_nonneg_left ?_ hB0))
    linarith only [hsq.2]
  -- the equation of `v`
  set Dv : Plane → Plane := fun y => (2 * Φ y) • G y with hDv
  have hDvc : Continuous Dv := (continuous_const.mul hΦc.continuous).smul hGc
  have hvd : ∀ y, ∇ v y = Dv y := by
    intro y
    refine ext_inner_right ℝ fun w => ?_
    have h1 : HasFDerivAt v ((2 * Φ y) • fderiv ℝ Φ y) y := by
      simpa [hv] using (hΦc.differentiable one_ne_zero y).hasFDerivAt.pow 2
    rw [inner_gradient', h1.fderiv, hDv, real_inner_smul_left,
      ← show ∇ Φ y = G y from (hΦd y).2, inner_gradient']
    rfl
  have hveq : IsWeakDriftSol univ η b (r ^ 2)⁻¹ (fun y => (r ^ 2)⁻¹ * f y) v Dv := by
    refine weak_sq hη.le b (q := fun y => -(ξ y / r ^ 2)) hΦc hGc
      (hξc.continuous.div_const _).neg (fun y => (hΦd y).2)
      (fun ψ hψ hψs => phi_weak_c1 hP hL hS hη.le hr b p ψ hψ hψs) fun y => ?_
    have h2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    simp only [hf, hΦe]
    field_simp
    ring
  -- uniqueness
  have huc1 : ContDiff ℝ 1 u := huc
  set w : Plane → ℝ := fun y => v y - u y with hw
  have hwc : ContDiff ℝ 1 w := hvc.sub huc1
  have hgu : Continuous (∇ u) := Basic.continuous_gradient huc1
  have hwg : ∇ w = fun y => Dv y - ∇ u y := by
    funext y
    rw [← hvd]
    unfold gradient
    rw [← map_sub]
    congr 1
    exact fderiv_sub (hvc.differentiable one_ne_zero y) (huc1.differentiable one_ne_zero y)
  have hwloc : IsH1Loc univ w (fun y => Dv y - ∇ u y) := fun z' l' _ =>
    hwg ▸ LocalSpace.isH1_of_contDiff hwc z' l'
  have hweq : IsWeakDriftSol univ η b (r ^ 2)⁻¹ 0 w (fun y => Dv y - ∇ u y) :=
    weak_sub hη.le b hvc.continuous hDvc huc1.continuous hgu hveq hueq
  have hwb : ∀ y, |w y| ≤ (B * (2 + 2 * M) + B * 2) * (1 + 2 * (r / cU) ^ 2) *
      Real.exp (cU * ‖y - x‖ / r) := by
    intro y
    have h1 : |w y| ≤ (B * (2 + 2 * M) + B * 2) * (1 + ‖y - x‖ ^ 2) := by
      refine (abs_sub _ _).trans ((add_le_add (hvb y) (hub y)).trans ?_)
      have e : (B * (2 + 2 * M) + B * 2) * (1 + ‖y - x‖ ^ 2) =
          (B * (1 + ‖y - x‖ ^ 2) + B * (1 + 2 * M + 2 * ‖y - x‖ ^ 2)) +
            (B * 2 + B * (1 + 2 * M) * ‖y - x‖ ^ 2) := by ring
      rw [e]
      exact le_add_of_nonneg_right (add_nonneg (mul_nonneg hB0 zero_le_two)
        (mul_nonneg (mul_nonneg hB0 (by linarith only [hM0])) (sq_nonneg _)))
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (quad_le_exp hcU hr (norm_nonneg _))
      (add_nonneg (mul_nonneg hB0 (by linarith only [hM0])) (mul_nonneg hB0 zero_le_two))
  have h0 := hUq η r b hη.le hr le_rfl hbm (Drift.norm_value_le b) w (fun y => Dv y - ∇ u y) x _
    hwloc (ae_of_all _ hwb) (Or.inl hweq)
  have h1 : w = 0 := (hwc.continuous.ae_eq_iff_eq volume continuous_const).1 h0
  have h2 : v x = u x := by
    have := congrFun h1 x
    simp only [hw, Pi.zero_apply] at this
    linarith
  -- conclusion
  have hprob := (law_integrable hL hη.le hr b x).1
  have hvx : v x = ξ x ^ 2 := by simp [hv, hΦe]
  have i1 : Integrable (fun y => ⟪p, y - x⟫ ^ 2) (resolventLaw η b r x) := by
    refine Integrable.mono' ((hM b x).1.const_mul (‖p‖ ^ 2))
      (((continuous_const.inner (continuous_id.sub continuous_const)).pow
        2).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hip y
  have i2 : Integrable (fun y => ξ y ^ 2 + 2 * r ^ 2 * ‖G y‖ ^ 2) (resolventLaw η b r x) := by
    refine Integrable.of_bound ((hξc.continuous.pow 2).add
      (continuous_const.mul (hGc.norm.pow 2))).aestronglyMeasurable (a ^ 2 + 2 * r ^ 2 * g ^ 2)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg r)) (sq_nonneg _)))]
    exact add_le_add (hξ2 y) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hGb y) 2) (mul_nonneg zero_le_two (sq_nonneg r)))
  have hux : u x = (∫ y, ⟪p, y - x⟫ ^ 2 ∂(resolventLaw η b r x)) -
      ∫ y, (ξ y ^ 2 + 2 * r ^ 2 * ‖G y‖ ^ 2) ∂(resolventLaw η b r x) := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hf]
    ring
  rw [← hvx, h2, hux]
  ring

end PlanarDrift
