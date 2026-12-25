module

public import PlanarDrift.Statements.Excess.Mean
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Proofs.Excess.Mean.Inputs
public import PlanarDrift.Proofs.Model.Resolvent.Poly

/-! `Excess.MeanShiftRegular` (§12.4): the mean displacement is `ξ = -r² P_r(η p·b)`, hence of
class `C¹`, bounded with its gradient, linear in `p`, measurable and covariant under shifts.

Inputs: `Resolvent.Poly`, `Resolvent.Solves`, `Resolvent.Law`, `Resolvent.Affine`,
`Model.Continuous`, all proved. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ExcMean

/-- The function `p·b` of which `ξ` is the resolvent. -/
noncomputable def dotDrift (p : Plane) (b : Drift) : Plane → ℝ := fun y => ⟪p, b y⟫

lemma measurable_dotDrift (p : Plane) (b : Drift) : Measurable (dotDrift p b) :=
  Measurable.inner (𝕜 := ℝ) measurable_const (Drift.measurable_coe b)

lemma dotDrift_apply (p : Plane) (b : Drift) (y : Plane) : dotDrift p b y = ⟪p, b y⟫ := by
  rfl

lemma abs_dotDrift_le (p : Plane) (b : Drift) (y : Plane) : |dotDrift p b y| ≤ ‖p‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Drift.norm_value_le b y)

/-- The gradient of a multiple of a function. -/
lemma gradient_const_mul' {u : Plane → ℝ} {x : Plane} (h : DifferentiableAt ℝ u x) (c : ℝ) :
    ∇ (fun y => c * u y) x = c • ∇ u x := by
  unfold gradient
  rw [fderiv_const_mul h]
  simp

/-- A bounded measurable function is integrable for the law of the resolvent, and `x` enters the
displacement `y - x` with an exponential moment. -/
lemma law_integrable (hL : Resolvent.Law.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (b : Drift)
    (x : Plane) : IsProbabilityMeasure (resolventLaw η b r x) ∧
      Integrable (fun y => y - x) (resolventLaw η b r x) := by
  obtain ⟨C, c, hc, h⟩ := hL (η * r)
  obtain ⟨-, h2⟩ := h η r b hη hr le_rfl (Drift.measurable_coe b) (Drift.norm_value_le b)
  obtain ⟨hp, he⟩ := h2 x
  refine ⟨hp, ?_⟩
  have hm : AEStronglyMeasurable (fun y : Plane => y - x) (resolventLaw η b r x) :=
    (measurable_id.sub_const x).aestronglyMeasurable
  have hi : Integrable (fun y => Real.exp (c * ‖y - x‖ / r)) (resolventLaw η b r x) := by
    refine ⟨(by fun_prop : Measurable fun y : Plane => Real.exp (c * ‖y - x‖ / r)
      ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (Real.exp_pos _).le)]
    exact he.trans_lt ENNReal.ofReal_lt_top
  refine Integrable.mono' (hi.const_mul (r / c)) hm (ae_of_all _ fun y => ?_)
  have h1 := Real.add_one_le_exp (c * ‖y - x‖ / r)
  calc ‖y - x‖ = r / c * (c * ‖y - x‖ / r) := by field_simp
    _ ≤ r / c * Real.exp (c * ‖y - x‖ / r) := by
      gcongr; linarith

/-- `ξ = -r²η P_r(p·b)`. -/
lemma meanShift_eq (hP : Resolvent.Poly.Stmt) (hL : Resolvent.Law.Stmt) {η r : ℝ} (hη : 0 ≤ η)
    (hr : 0 < r) (b : Drift) (p x : Plane) :
    meanShift η b r p x = -(r ^ 2 * η) * resolventMean η b r (dotDrift p b) x := by
  obtain ⟨hp, hi⟩ := law_integrable hL hη hr b x
  have h := (hP η r b hη hr (Drift.measurable_coe b) (Drift.norm_value_le b)).2.1 x x
  have hb : Integrable (b : Plane → Plane) (resolventLaw η b r x) :=
    Integrable.of_bound (Drift.measurable_coe b).aestronglyMeasurable 1
      (ae_of_all _ (Drift.norm_value_le b))
  rw [meanShift, integral_inner hi p, h]
  have : resolventMean η b r (dotDrift p b) x = ⟪p, resolventMean η b r (b : Plane → Plane) x⟫ :=
    integral_inner hb p
  rw [this, sub_self, zero_sub, inner_neg_right, real_inner_smul_right, neg_mul]

/-- The resolvent of `p·b`: of class `C¹`, bounded with its gradient, a weak solution. -/
lemma dot_solves (hS : Resolvent.Solves.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : Drift) (p : Plane),
      ContDiff ℝ 1 (resolventMean η b r (dotDrift p b)) ∧
      (∀ x, |resolventMean η b r (dotDrift p b) x| ≤ K * ‖p‖ ∧
        ‖∇ (resolventMean η b r (dotDrift p b)) x‖ ≤ K * ‖p‖) ∧
      IsWeakDriftSol univ η b (r ^ 2)⁻¹ (fun x => (r ^ 2)⁻¹ * dotDrift p b x)
        (resolventMean η b r (dotDrift p b)) (∇ (resolventMean η b r (dotDrift p b))) := by
  obtain ⟨C, c, hc, h⟩ := hS (η * r)
  refine ⟨|C| + |C| / r, by positivity, fun b p => ?_⟩
  have hbound : ∀ x : Plane, ∀ᵐ y, |dotDrift p b y| ≤ ‖p‖ * Real.exp (c * ‖y - x‖ / r) :=
    fun x => ae_of_all _ fun y => (abs_dotDrift_le p b y).trans
      (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity)))
  have key := fun x : Plane => h η r b hη hr le_rfl (Drift.measurable_coe b)
    (Drift.norm_value_le b) (dotDrift p b) x ‖p‖
    (measurable_dotDrift p b).aestronglyMeasurable (hbound x)
  obtain ⟨-, hc1, -, heq⟩ := key 0
  refine ⟨hc1, fun x => ?_, heq⟩
  obtain ⟨h1, h2⟩ := (key x).2.2.1 x
  rw [sub_self, norm_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at h1 h2
  have hC : C ≤ |C| := le_abs_self C
  have h0 : 0 ≤ |C| / r * ‖p‖ := by positivity
  have h0' : 0 ≤ |C| * ‖p‖ := by positivity
  constructor
  · calc |resolventMean η b r (dotDrift p b) x| ≤ C * ‖p‖ := h1
      _ ≤ |C| * ‖p‖ := by gcongr
      _ ≤ (|C| + |C| / r) * ‖p‖ := by rw [add_mul]; linarith
  · calc ‖∇ (resolventMean η b r (dotDrift p b)) x‖ ≤ C / r * ‖p‖ := h2
      _ ≤ |C| / r * ‖p‖ := by gcongr
      _ ≤ (|C| + |C| / r) * ‖p‖ := by rw [add_mul]; linarith

/-- The gradient of `ξ`. -/
lemma gradient_meanShift_eq (hP : Resolvent.Poly.Stmt) (hL : Resolvent.Law.Stmt)
    (hS : Resolvent.Solves.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (p x : Plane) :
    ∇ (meanShift η b r p) x =
      (-(r ^ 2 * η)) • ∇ (resolventMean η b r (dotDrift p b)) x := by
  obtain ⟨K, -, h⟩ := dot_solves hS hη hr
  have e : meanShift η b r p = fun y => -(r ^ 2 * η) * resolventMean η b r (dotDrift p b) y :=
    funext fun y => meanShift_eq hP hL hη hr b p y
  rw [e, gradient_const_mul' (((h b p).1.differentiable one_ne_zero) x)]

/-- A shift of the drift shifts `ξ`. -/
lemma meanShift_shift (hA : Resolvent.Affine.Stmt) {η r : ℝ} (hr : 0 < r) (b : Drift)
    (p z x : Plane) : meanShift η (Drift.shift z b) r p x = meanShift η b r p (x + z) := by
  have haff := (hA η r 1 b (fun y => b (z + y)) (LinearIsometryEquiv.refl ℝ Plane) z hr
    one_pos (Drift.measurable_coe b) (Drift.norm_value_le b)
      (by funext y; simp [LinearIsometryEquiv.eq_symm_apply])).2 x
  simp only [LinearIsometryEquiv.coe_refl, id_eq, one_smul, one_mul, div_one] at haff
  have hc : (Drift.shift z b : Plane → Plane) =ᵐ[volume] fun y => b (z + y) := by
    refine (Drift.shift_ae_eq b z).trans (ae_of_all _ fun y => ?_)
    simp only [add_comm y z]
  unfold meanShift
  rw [resolventLaw_congr hc, add_comm x z, haff,
    integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [add_sub_add_left_eq_sub]

lemma continuous_dot (hC : Model.Continuous.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r)
    (p : Plane) :
    (Continuous fun a : Drift × Plane => resolventMean η a.1 r (dotDrift p a.1) a.2) ∧
      Continuous fun a : Drift × Plane => ∇ (resolventMean η a.1 r (dotDrift p a.1)) a.2 :=
  (hC η r hη hr).2.2.2.2 (dotDrift p) ‖p‖
    (fun b => ⟨(measurable_dotDrift p b).aestronglyMeasurable,
      ae_of_all _ (abs_dotDrift_le p b)⟩)
    (fun _ _ h => h.mono fun _ hx => tendsto_const_nhds.inner hx)

end ExcMean

open ExcMean

theorem Excess.MeanShiftRegular.proof : Excess.MeanShiftRegular.Stmt := by
  have hP : Resolvent.Poly.Stmt :=
    Resolvent.Poly.proof
  have hS : Resolvent.Solves.Stmt :=
    Resolvent.Solves.proof
  have hL : Resolvent.Law.Stmt :=
    Resolvent.Law.proof
  have hA : Resolvent.Affine.Stmt :=
    Resolvent.Affine.proof
  have hC : Model.Continuous.Stmt :=
    continuous_fields_drift
  intro η r hη hr
  obtain ⟨K, hK0, hK⟩ := dot_solves hS hη.le hr
  have he : ∀ (b : Drift) (p : Plane),
      meanShift η b r p = fun y => -(r ^ 2 * η) * resolventMean η b r (dotDrift p b) y :=
    fun b p => funext fun y => meanShift_eq hP hL hη.le hr b p y
  have hgrad : ∀ (b : Drift) (p x : Plane), ∇ (meanShift η b r p) x =
      (-(r ^ 2 * η)) • ∇ (resolventMean η b r (dotDrift p b)) x :=
    fun b p x => gradient_meanShift_eq hP hL hS hη.le hr b p x
  have hc0 : 0 ≤ r ^ 2 * η := by positivity
  have hn : ‖-(r ^ 2 * η)‖ = r ^ 2 * η := by rw [norm_neg, Real.norm_of_nonneg hc0]
  refine ⟨⟨r ^ 2 * η * K + 1, fun b p => ⟨?_, fun x => ?_⟩⟩, ?_, ?_, ?_⟩
  · rw [he]; exact contDiff_const.mul (hK b p).1
  · obtain ⟨h1, h2⟩ := (hK b p).2.1 x
    have e1 : (r ^ 2 * η * K + 1) * ‖p‖ = r ^ 2 * η * (K * ‖p‖) + ‖p‖ := by ring
    constructor
    · rw [he, ← Real.norm_eq_abs, norm_mul, hn, e1]
      refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
      gcongr
      exact h1
    · rw [positionGrad, hgrad, e1, add_comm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hn]
      gcongr
  · intro b p q x c
    have hint : ∀ v : Plane, Integrable (fun y => ⟪v, y - x⟫) (resolventLaw η b r x) := fun v =>
      (law_integrable hL hη.le hr b x).2.const_inner v
    unfold meanShift
    simp only [inner_add_left, real_inner_smul_left]
    rw [integral_add ((hint p).const_mul c) (hint q), integral_const_mul]
  · intro p
    obtain ⟨c1, c2⟩ := continuous_dot hC hη.le hr p
    constructor
    · have : (fun a : Drift × Plane => meanShift η a.1 r p a.2) =
          fun a => -(r ^ 2 * η) * resolventMean η a.1 r (dotDrift p a.1) a.2 :=
        funext fun a => congrFun (he a.1 p) a.2
      rw [this]
      exact (continuous_const.mul c1).measurable
    · have : (fun a : Drift × Plane => positionGrad η a.1 r p a.2) =
          fun a => p + (-(r ^ 2 * η)) • ∇ (resolventMean η a.1 r (dotDrift p a.1)) a.2 := by
        funext a
        rw [positionGrad, hgrad]
      rw [this]
      exact (continuous_const.add (c2.const_smul (-(r ^ 2 * η)))).measurable
  · intro b p z x
    exact meanShift_shift hA hr b p z x

end PlanarDrift
