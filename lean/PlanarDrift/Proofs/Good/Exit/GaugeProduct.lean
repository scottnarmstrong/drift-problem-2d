module

public import PlanarDrift.Proofs.Bg.Products.Div
public import PlanarDrift.Proofs.Bg.Products.Mul
public import PlanarDrift.Proofs.Bg.SpacesNew.Chain
public import PlanarDrift.Proofs.Bg.SpacesNew.Increment
public import PlanarDrift.Proofs.Bg.SpacesNew.Sandwich
public import PlanarDrift.Proofs.Good.Exit.Local
public import PlanarDrift.Statements.Good.Gauge

/-! Target `Good.GaugeProduct` (§6.4, §8.3): products and quotients with the density of a local
gauge. The point is that `u ∇ρ` is square integrable for `u ∈ H¹₀(U)`: by (3.4) and
(3.3) one has `-Δρ - ∇·(ρβ) = r⁻²(1-ρ)`, and the test with `ρφ²` gives
`∫ φ²|∇ρ|² ≤ C ∫ (φ² + |∇φ|²)`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodExit

open Spaces DirichletAux

theorem h1Mul : Bg.H1Mul.Stmt := Bg.H1Mul.proof_of Bg.H1Cutoff.proof

theorem h10Mul : Bg.H10Mul.Stmt :=
  Bg.H10Mul.proof_of Bg.WeakGradUnique.proof Bg.PositivePart.proof Bg.H10Sandwich.proof h1Mul

theorem h1Div : Bg.H1Div.Stmt :=
  Bg.H1Div.proof_of Bg.WeakGradUnique.proof Bg.H1Restrict.proof Bg.PositivePart.proof
    Bg.H10Sandwich.proof Bg.H1Chain.proof h1Mul

variable {U : Set Plane} {r : ℝ} {β e : Plane → Plane} {ρ k : Plane → ℝ}

/-- The weak form of (3.3) for a test function: `r² ∫ 𝐞·∇φ = -∫ (ρ-1) φ`. -/
theorem integral_residual_test (hU : IsOpen U) (h : IsLocalGauge U r β ρ k e) (hr : 0 < r)
    {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∫ x in U, (⟪e x, ∇ φ x⟫ + (r ^ 2)⁻¹ * (ρ x - 1) * φ x) = 0 := by
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  have hd : ∀ x ∈ U, DifferentiableAt ℝ e x := fun x hx =>
    (h.contDiffOn.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hc : ContinuousOn (fderiv ℝ e) U := h.contDiffOn.continuousOn_fderiv_of_isOpen hU le_rfl
  -- one coordinate
  have key : ∀ i : Fin 2, Integrable (fun x => e x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) ∧
      Integrable (fun x => fderiv ℝ e x (EuclideanSpace.single i 1) i * φ x) ∧
      ∫ x, e x i * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        -∫ x, fderiv ℝ e x (EuclideanSpace.single i 1) i * φ x := by
    intro i
    have cont : ∀ (f g : Plane → ℝ), ContinuousOn f U → Continuous g → tsupport g ⊆ U →
        HasCompactSupport g → Integrable (fun x => f x * g x) := by
      intro f g hf hg hgU hgc
      refine Continuous.integrable_of_hasCompactSupport ?_ hgc.mul_left
      refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases hx : x ∈ U
      · exact (hf.continuousAt (hU.mem_nhds hx)).mul hg.continuousAt
      · have h0 : (fun x => f x * g x) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds fun h => hx (hgU h)] with y hy
          rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
        exact continuousAt_const.congr h0.symm
    have h1 : ContinuousOn (fun x => e x i) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn h.contDiffOn.continuousOn
    have h2 : ContinuousOn (fun x => fderiv ℝ e x (EuclideanSpace.single i 1) i) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (hc.clm_apply continuousOn_const)
    have hφ' := hφ.fderiv_apply (EuclideanSpace.single i (1 : ℝ))
    have i1 := cont _ _ h1 hφ'.continuous hφ'.support hφ'.compact
    have i2 := cont _ _ h2 hφ.continuous hφ.support hφ.compact
    have i3 := cont _ _ h1 hφ.continuous hφ.support hφ.compact
    have hde : ∀ x ∈ U, HasFDerivAt (fun x => e x i)
        ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).comp (fderiv ℝ e x)) x := fun x hx =>
      ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt (x := e x)).comp x
        (hd x hx).hasFDerivAt
    have e2 : ∀ x, fderiv ℝ (fun x => e x i) x (EuclideanSpace.single i 1) * φ x =
        fderiv ℝ e x (EuclideanSpace.single i 1) i * φ x := fun x => by
      by_cases hx : x ∈ U
      · rw [(hde x hx).fderiv]; rfl
      · rw [hφ.eq_zero_of_notMem hx, mul_zero, mul_zero]
    refine ⟨i1, i2, ?_⟩
    rw [← integral_congr_ae (Eventually.of_forall e2)]
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (i2.congr (Eventually.of_forall fun x => (e2 x).symm)) i1 i3
      (fun x hx => (hde x (hφ.support hx)).differentiableAt) fun x _ => hφ.differentiable x
  have e1 : ∫ x in U, (⟪e x, ∇ φ x⟫ + (r ^ 2)⁻¹ * (ρ x - 1) * φ x) =
      ∫ x, ((e x 0 * fderiv ℝ φ x (EuclideanSpace.single 0 1) +
        e x 1 * fderiv ℝ φ x (EuclideanSpace.single 1 1)) +
        (fderiv ℝ e x (EuclideanSpace.single 0 1) 0 * φ x +
        fderiv ℝ e x (EuclideanSpace.single 1 1) 1 * φ x)) := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) ?_)
    · refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
      have h1 := h.divergence_eq x hx
      have h2 : (r ^ 2)⁻¹ * (ρ x - 1) = divergence e x := by
        rw [← h1, inv_mul_cancel_left₀ hr2.ne']
      simp only [h2, divergence, PiLp.inner_apply, Fin.sum_univ_two, gradient_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    · intro x hx
      rw [hφ.fderiv_eq_zero_of_notMem hx, hφ.eq_zero_of_notMem hx]
      simp
  refine e1.trans ((integral_add ((key 0).1.add (key 1).1)
    ((key 0).2.1.add (key 1).2.1)).trans ?_)
  have h1 := integral_add (key 0).1 (key 1).1
  have h2 := integral_add (key 0).2.1 (key 1).2.1
  simp only [Pi.add_apply]
  rw [h1, h2, (key 0).2.2, (key 1).2.2]
  ring

/-- A set which carries a local gauge has finite measure. -/
theorem isFiniteMeasure_of_gauge (h : IsLocalGauge U r β ρ k e) :
    IsFiniteMeasure (volume.restrict U) := by
  obtain ⟨p, q, hp, -, -⟩ := h.current
  obtain ⟨M, hM, hb⟩ := h.isCoeff.bounds
  have h1 : MemLp (fun _ : Plane => M⁻¹) 2 (volume.restrict U) :=
    hp.memLp.mono aestronglyMeasurable_const (hb.mono fun x hx => by
      have := inv_pos.2 hM
      rw [Real.norm_of_nonneg this.le, Real.norm_of_nonneg (this.le.trans hx.1)]
      exact hx.1)
  rcases (memLp_const_iff (by norm_num) (by norm_num)).1 h1 with h2 | h2
  · exact absurd h2 (inv_pos.2 hM).ne'
  · exact ⟨h2⟩

theorem memLp_mul_drift {B : ℝ} (hβ : AEStronglyMeasurable β (volume.restrict U))
    (hB : ∀ x, ‖β x‖ ≤ B) {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    MemLp (fun x => f x • β x) 2 (volume.restrict U) :=
  hf.norm.const_mul B |>.mono' (hf.aestronglyMeasurable.smul hβ)
    (Eventually.of_forall fun x => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))

/-- `∇ρ + ρβ`, tested with a function in `H¹₀(U)`: `∫ (∇ρ+ρβ)·∇w = -r⁻² ∫ (ρ-1) w`, for the
gradient `p` of `ρ`. -/
theorem integral_density_test (hU : IsOpen U) (h : IsLocalGauge U r β ρ k e) (hr : 0 < r)
    {B : ℝ} (hβ : AEStronglyMeasurable β (volume.restrict U)) (hB : ∀ x, ‖β x‖ ≤ B)
    {p q : Plane → Plane} (hp : IsH1 U ρ p) (hq : IsH1 U k q)
    (hc : ∀ᵐ x ∂volume.restrict U, ρ x • β x = e x - p x - rot (q x))
    {w : Plane → ℝ} {s : Plane → Plane} (hw : IsH10 U w s) :
    ∫ x in U, (⟪p x + ρ x • β x, s x⟫ + (r ^ 2)⁻¹ * (ρ x - 1) * w x) = 0 := by
  have := isFiniteMeasure_of_gauge h
  have m1 := memLp_mul_drift hβ hB hp.memLp
  have m2 : MemLp (fun x => p x + ρ x • β x) 2 (volume.restrict U) := hp.gradMemLp.add m1
  have m3 : MemLp (fun x => (r ^ 2)⁻¹ * (ρ x - 1)) 2 (volume.restrict U) :=
    (hp.memLp.sub (memLp_const 1)).const_mul _
  have me : ∀ᵐ x ∂volume.restrict U, p x + ρ x • β x = e x - rot (q x) := hc.mono fun x hx => by
    rw [hx]; abel
  have key := eq_of_isTest m2 (MemLp.zero (ε := Plane)) m3 (MemLp.zero (ε := ℝ)) (fun φ hφ => ?_) hw
  · simpa using key
  have hsk := IsH10.integral_inner_rot hq hφ.isH10
  have m4 : MemLp (fun x => rot (q x)) 2 (volume.restrict U) := memLp_rot hq.gradMemLp
  have i1 : Integrable (fun x => ⟪rot (q x), ∇ φ x⟫) (volume.restrict U) :=
    integrable_inner m4 (hφ.memLp_gradient 2 _)
  have i2 : Integrable (fun x => ⟪p x + ρ x • β x, ∇ φ x⟫ + (r ^ 2)⁻¹ * (ρ x - 1) * φ x)
      (volume.restrict U) :=
    integrable_test (m2.integrable (by norm_num)) (m3.integrable (by norm_num)) hφ
  have h1 := integral_residual_test hU h hr hφ
  have h2 : ∫ x in U, (⟪e x, ∇ φ x⟫ + (r ^ 2)⁻¹ * (ρ x - 1) * φ x) =
      ∫ x in U, ((⟪p x + ρ x • β x, ∇ φ x⟫ + (r ^ 2)⁻¹ * (ρ x - 1) * φ x) +
        ⟪rot (q x), ∇ φ x⟫) := by
    refine integral_congr_ae (me.mono fun x hx => ?_)
    simp only [hx, inner_sub_left]
    ring
  rw [h2, integral_add i2 i1, hsk, add_zero] at h1
  simpa using h1

/-- The pointwise inequality behind the estimate of `φ∇ρ`. -/
private theorem pointwise_bound {M B R t f P G x y z : ℝ} (hM : 0 < M) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (ht : 0 < t) (htM : t ≤ M) (b1 : |x| ≤ P * G) (b2 : |y| ≤ B * P)
    (b3 : |z| ≤ B * G) :
    1 / 2 * P ^ 2 - 1 / 2 * ((8 * M ^ 2 + 4 * M ^ 2 * B ^ 2 + 2 * M ^ 2 * B +
      2 * R * (M + 1) * M) * (f ^ 2 + G ^ 2)) ≤
      P ^ 2 + 2 * t * x + t * f * y + 2 * t ^ 2 * f * z + R * (t - 1) * (f * f * t) := by
  have hρ : |t| ≤ M := by rwa [abs_of_pos ht]
  have c1 : -(M * (P * G)) ≤ t * x := by
    refine (abs_le.1 ?_).1
    rw [abs_mul]
    exact mul_le_mul hρ b1 (abs_nonneg _) hM.le
  have c2 : -(M * |f| * (B * P)) ≤ t * f * y := by
    refine (abs_le.1 ?_).1
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hρ (abs_nonneg _)) b2 (abs_nonneg _)
      (by positivity)
  have c3 : -(M ^ 2 * |f| * (B * G)) ≤ t ^ 2 * f * z := by
    refine (abs_le.1 ?_).1
    rw [abs_mul, abs_mul, abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hρ 2)
      (abs_nonneg _)) b3 (abs_nonneg _) (by positivity)
  have c4 : -(R * (M + 1) * M * f ^ 2) ≤ R * (t - 1) * (f * f * t) := by
    have a1 : -((M + 1) * M) ≤ (t - 1) * t := by nlinarith
    have a2 : 0 ≤ R * f ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left a1 a2]
  have s : f ^ 2 = |f| ^ 2 := (sq_abs _).symm
  rw [s] at c4 ⊢
  have hF : 0 ≤ |f| := abs_nonneg _
  generalize |f| = F at *
  have d1 : 2 * (M * (P * G)) ≤ 1 / 4 * P ^ 2 + 4 * M ^ 2 * G ^ 2 := by
    linarith [sq_nonneg (P / 2 - 2 * M * G)]
  have d2 : M * F * (B * P) ≤ 1 / 4 * P ^ 2 + M ^ 2 * B ^ 2 * F ^ 2 := by
    linarith [sq_nonneg (P / 2 - M * B * F)]
  have d3 : 2 * (M ^ 2 * F * (B * G)) ≤ M ^ 2 * B * (F ^ 2 + G ^ 2) := by
    linarith [mul_nonneg (mul_nonneg (sq_nonneg M) hB) (sq_nonneg (F - G))]
  have t1 : 0 ≤ M ^ 2 * F ^ 2 := by positivity
  have t2 : 0 ≤ M ^ 2 * B ^ 2 * F ^ 2 := by positivity
  have t3 : 0 ≤ M ^ 2 * B ^ 2 * G ^ 2 := by positivity
  have t4 : 0 ≤ R * (M + 1) * M * G ^ 2 := by positivity
  linarith

private theorem pointwise_vector {M B R t f : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (ht : 0 < t)
    (htM : t ≤ M) {a v g : Plane} (hv : ‖v‖ ≤ B) :
    1 / 2 * ‖f • a‖ ^ 2 - 1 / 2 * ((8 * M ^ 2 + 4 * M ^ 2 * B ^ 2 + 2 * M ^ 2 * B +
      2 * R * (M + 1) * M) * (f ^ 2 + ‖g‖ ^ 2)) ≤
      ⟪a + t • v, (f * f) • a + t • (f • g + f • g)⟫ + R * (t - 1) * (f * f * t) := by
  have e1 : ⟪a + t • v, (f * f) • a + t • (f • g + f • g)⟫ =
      ‖f • a‖ ^ 2 + 2 * t * ⟪f • a, g⟫ + t * f * ⟪v, f • a⟫ + 2 * t ^ 2 * f * ⟪v, g⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [e1]
  exact pointwise_bound hM ((norm_nonneg _).trans hv) hR ht htM (abs_real_inner_le_norm _ _)
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))

/-- The estimate `∫ φ²|∇ρ|² ≤ C ∫ (φ² + |∇φ|²)` for test functions. -/
theorem exists_integral_sq_mul_grad_le (hU : IsOpen U) (h : IsLocalGauge U r β ρ k e) (hr : 0 < r)
    {B : ℝ} (hβ : AEStronglyMeasurable β (volume.restrict U)) (hB : ∀ x, ‖β x‖ ≤ B)
    {p q : Plane → Plane} (hp : IsH1 U ρ p) (hq : IsH1 U k q)
    (hc : ∀ᵐ x ∂volume.restrict U, ρ x • β x = e x - p x - rot (q x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, IsTest U φ →
      ∫ x in U, ‖φ x • p x‖ ^ 2 ≤ C * ((∫ x in U, φ x ^ 2) + ∫ x in U, ‖∇ φ x‖ ^ 2) := by
  have := isFiniteMeasure_of_gauge h
  obtain ⟨M, hM, hb⟩ := h.isCoeff.bounds
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ (t f : ℝ) (a v g : Plane), 0 < t → t ≤ M → ‖v‖ ≤ B →
      1 / 2 * ‖f • a‖ ^ 2 - 1 / 2 * (K * (f ^ 2 + ‖g‖ ^ 2)) ≤
        ⟪a + t • v, (f * f) • a + t • (f • g + f • g)⟫ + (r ^ 2)⁻¹ * (t - 1) * (f * f * t) :=
    ⟨_, by positivity, fun t f a v g ht htM hv =>
      pointwise_vector (R := (r ^ 2)⁻¹) hM (by positivity) ht htM hv⟩
  refine ⟨K, hK0, fun φ hφ => ?_⟩
  -- the test function `ρ φ²`
  have hφ2 : IsTest U fun x => φ x * φ x := hφ.smooth_mul hφ.contDiff
  have hw : IsH10 U (fun x => φ x * φ x * ρ x)
      (fun x => (φ x * φ x) • p x + ρ x • (φ x • ∇ φ x + φ x • ∇ φ x)) := by
    refine (IsH1.mul_cutoff hU hp hφ2).congr_ae .rfl (Eventually.of_forall fun x => ?_)
    simp only [gradient_mul (hφ.differentiable x) (hφ.differentiable x)]
  have key := integral_density_test hU h hr hβ hB hp hq hc hw
  have m0 : MemLp (fun x => φ x • p x) 2 (volume.restrict U) :=
    (hφ.memLp ∞ (volume.restrict U)).smul (r := 2) hp.gradMemLp
  have i0 : Integrable (fun x => ‖φ x • p x‖ ^ 2) (volume.restrict U) :=
    m0.integrable_norm_pow two_ne_zero
  have i1 : Integrable (fun x => φ x ^ 2) (volume.restrict U) :=
    (hφ.memLp 2 (volume.restrict U)).integrable_sq
  have i2 : Integrable (fun x => ‖∇ φ x‖ ^ 2) (volume.restrict U) :=
    (hφ.memLp_gradient 2 (volume.restrict U)).integrable_norm_pow two_ne_zero
  have i12 : Integrable (fun x => φ x ^ 2 + ‖∇ φ x‖ ^ 2) (volume.restrict U) := i1.add i2
  have m1 : MemLp (fun x => p x + ρ x • β x) 2 (volume.restrict U) :=
    hp.gradMemLp.add (memLp_mul_drift hβ hB hp.memLp)
  have m2 : MemLp (fun x => (r ^ 2)⁻¹ * (ρ x - 1)) 2 (volume.restrict U) :=
    (hp.memLp.sub (memLp_const 1)).const_mul _
  have i4 := integrable_inner m1 hw.gradMemLp
  have i5 : Integrable (fun x => (r ^ 2)⁻¹ * (ρ x - 1) * (φ x * φ x * ρ x)) (volume.restrict U) :=
    m2.integrable_mul hw.memLp
  have fin := integral_mono_ae ((i0.const_mul (1 / 2)).sub ((i12.const_mul K).const_mul (1 / 2)))
    (i4.add i5) <| by
      filter_upwards [hb] with x hx
      exact hK (ρ x) (φ x) (p x) (β x) (∇ φ x) ((inv_pos.2 hM).trans_le hx.1) hx.2.1 (hB x)
  have fin' : ∫ x in U, (1 / 2 * ‖φ x • p x‖ ^ 2 - 1 / 2 * (K * (φ x ^ 2 + ‖∇ φ x‖ ^ 2))) ≤ 0 :=
    fin.trans key.le
  rw [integral_sub (i0.const_mul _) ((i12.const_mul K).const_mul (1 / 2)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_add i1 i2] at fin'
  linarith

theorem eLpNorm_two_le_of_integral_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Plane} {f : Plane → E} (hf : MemLp f 2 μ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ A ^ 2) : eLpNorm f 2 μ ≤ ENNReal.ofReal A := by
  rw [← norm_toLp_sq hf] at h
  have h1 := (sq_le_sq₀ (norm_nonneg _) hA).1 h
  rw [Lp.norm_toLp] at h1
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal h1

/-- For `u ∈ H¹₀(U)` the field `u ∇ρ` is square integrable. -/
theorem memLp_smul_grad (hU : IsOpen U) (h : IsLocalGauge U r β ρ k e) (hr : 0 < r)
    {B : ℝ} (hβ : AEStronglyMeasurable β (volume.restrict U)) (hB : ∀ x, ‖β x‖ ≤ B)
    {p q : Plane → Plane} (hp : IsH1 U ρ p) (hq : IsH1 U k q)
    (hc : ∀ᵐ x ∂volume.restrict U, ρ x • β x = e x - p x - rot (q x))
    {u : Plane → ℝ} {pu : Plane → Plane} (hu : IsH10 U u pu) :
    MemLp (fun x => u x • p x) 2 (volume.restrict U) := by
  obtain ⟨C, hC, hest⟩ := exists_integral_sq_mul_grad_le hU h hr hβ hB hp hq hc
  obtain ⟨φ, hφ, h1, h2⟩ := hu.approx
  have l1 := Spaces.tendsto_integral_norm_sq (fun n => (hφ n).memLp 2 (volume.restrict U))
    hu.memLp h1
  have l2 := Spaces.tendsto_integral_norm_sq
    (fun n => (hφ n).memLp_gradient 2 (volume.restrict U)) hu.gradMemLp h2
  obtain ⟨A, hA⟩ := ((l1.add l2).const_mul C).bddAbove_range
  have hmeas : TendstoInMeasure (volume.restrict U) φ atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero h1
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hm : ∀ n, MemLp (fun x => φ (ns n) x • p x) 2 (volume.restrict U) := fun n =>
    ((hφ (ns n)).memLp ∞ (volume.restrict U)).smul (r := 2) hp.gradMemLp
  have hbd : ∀ n, eLpNorm (fun x => φ (ns n) x • p x) 2 (volume.restrict U) ≤
      ENNReal.ofReal √(max A 0) := fun n => by
    refine eLpNorm_two_le_of_integral_le (hm n) (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (le_max_right _ _)]
    refine (hest _ (hφ (ns n))).trans ((le_of_eq ?_).trans ((hA ⟨ns n, rfl⟩).trans
      (le_max_left _ _)))
    simp only [Real.norm_eq_abs, sq_abs]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hm n).aestronglyMeasurable) _
    (hu.memLp.aestronglyMeasurable.smul hp.gradMemLp.aestronglyMeasurable)
    (hae.mono fun x hx => hx.smul_const (p x))).trans_lt ?_
  exact (liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hbd n)).trans_lt ENNReal.ofReal_lt_top

/-- The product of the density and `u ∈ H¹₀(U)`, with its gradient. -/
theorem isH10_density_mul (hU : IsOpen U) (h : IsLocalGauge U r β ρ k e) (hr : 0 < r)
    {B : ℝ} (hβ : AEStronglyMeasurable β (volume.restrict U)) (hB : ∀ x, ‖β x‖ ≤ B)
    {p q : Plane → Plane} (hp : IsH1 U ρ p) (hq : IsH1 U k q)
    (hc : ∀ᵐ x ∂volume.restrict U, ρ x • β x = e x - p x - rot (q x))
    {u : Plane → ℝ} {pu : Plane → Plane} (hu : IsH10 U u pu) :
    IsH10 U (fun x => ρ x * u x) (fun x => ρ x • pu x + u x • p x) := by
  obtain ⟨M, hM, hb⟩ := h.isCoeff.bounds
  refine (h10Mul U hU u ρ pu p M hu hp ?_ (memLp_smul_grad hU h hr hβ hB hp hq hc hu)).congr_ae
    (Eventually.of_forall fun x => mul_comm _ _) (Eventually.of_forall fun x => add_comm _ _)
  filter_upwards [hb] with x hx
  rw [abs_of_pos ((inv_pos.2 hM).trans_le hx.1)]
  exact hx.2.1

/-- The quotient of `u ∈ H¹₀(U)` and the density, with its gradient. -/
theorem isH10_div_density (hU : IsOpen U) (h : IsLocalGauge U r β ρ k e) (hr : 0 < r)
    {B : ℝ} (hβ : AEStronglyMeasurable β (volume.restrict U)) (hB : ∀ x, ‖β x‖ ≤ B)
    {p q : Plane → Plane} (hp : IsH1 U ρ p) (hq : IsH1 U k q)
    (hc : ∀ᵐ x ∂volume.restrict U, ρ x • β x = e x - p x - rot (q x))
    {u : Plane → ℝ} {pu : Plane → Plane} (hu : IsH10 U u pu) :
    IsH10 U (fun x => u x / ρ x) (fun x => (ρ x)⁻¹ • pu x - (u x / ρ x ^ 2) • p x) := by
  obtain ⟨M, hM, hb⟩ := h.isCoeff.bounds
  exact (h1Div U hU u ρ pu p M⁻¹ (inv_pos.2 hM) hp (hb.mono fun x hx => hx.1)
    (memLp_smul_grad hU h hr hβ hB hp hq hc hu)).2 hu

/-- Products and quotients of a bounded function in `H¹(V)` with the density, in an open subset
`V`, with their gradients. -/
theorem isH1_density_mul_div {V : Set Plane} (hV : IsOpen V) (hVU : V ⊆ U)
    (hc : IsCoeff U ρ k) {p : Plane → Plane} (hp : IsH1 U ρ p) {u : Plane → ℝ}
    {pu : Plane → Plane} (hu : IsH1 V u pu) {K : ℝ} (hK : ∀ᵐ x ∂volume.restrict V, |u x| ≤ K) :
    IsH1 V (fun x => ρ x * u x) (fun x => ρ x • pu x + u x • p x) ∧
      IsH1 V (fun x => u x / ρ x) (fun x => (ρ x)⁻¹ • pu x - (u x / ρ x ^ 2) • p x) := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  have hb' := ae_restrict_of_ae_restrict_of_subset hVU hb
  have hp' := hp.mono hV hVU
  have hpos : ∀ᵐ x ∂volume.restrict V, 0 < ρ x :=
    hb'.mono fun x hx => (inv_pos.2 hM).trans_le hx.1
  have mu : MemLp u ∞ (volume.restrict V) := memLp_top_of_bound hu.memLp.aestronglyMeasurable K hK
  have mρ : MemLp ρ ∞ (volume.restrict V) :=
    memLp_top_of_bound hp'.memLp.aestronglyMeasurable M (by
      filter_upwards [hb', hpos] with x hx h0
      rw [Real.norm_of_nonneg h0.le]
      exact hx.2.1)
  have m1 : MemLp (fun x => u x • p x) 2 (volume.restrict V) := mu.smul (r := 2) hp'.gradMemLp
  have m2 : MemLp (fun x => ρ x • pu x) 2 (volume.restrict V) := mρ.smul (r := 2) hu.gradMemLp
  have m3 : MemLp (fun x => ρ x * u x) 2 (volume.restrict V) := mρ.fun_mul (r := 2) hu.memLp
  exact ⟨(h1Mul V hV ρ u p pu hp' hu).2 m3 (m2.add m1),
    (h1Div V hV u ρ pu p M⁻¹ (inv_pos.2 hM) hp' (hb'.mono fun x hx => hx.1) m1).1 hu⟩

/-- A function which is continuous in `U` is bounded in a square whose closure lies in `U`. -/
theorem exists_bound_square {u : Plane → ℝ} (hu : ContinuousOn u U) {z : Plane} {l : ℝ}
    (hz : closure (openSquare z l) ⊆ U) :
    ∃ K, ∀ᵐ x ∂volume.restrict (openSquare z l), |u x| ≤ K := by
  obtain ⟨K, hK⟩ := (isBounded_openSquare z l).isCompact_closure.exists_bound_of_continuousOn
    (hu.mono hz)
  exact ⟨K, (ae_restrict_mem (isOpen_openSquare z l).measurableSet).mono fun x hx =>
    hK x (subset_closure hx)⟩

end GoodExit

open GoodExit in
/-- Products and quotients with the density, §6.4, §8.3. -/
theorem Good.GaugeProduct.proof : Good.GaugeProduct.Stmt := by
  intro U η b ρ k e r hU hb hb1 hr h u pu
  have hβ : AEStronglyMeasurable (fun y => η • b y) (volume.restrict U) :=
    (hb.const_smul η).aestronglyMeasurable
  have hB : ∀ x, ‖η • b x‖ ≤ |η| := fun x => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb1 x)
  obtain ⟨p, q, hp, hq, hc⟩ := h.current
  refine ⟨fun hu => ⟨⟨_, isH10_density_mul hU h hr hβ hB hp hq hc hu⟩,
    ⟨_, isH10_div_density hU h hr hβ hB hp hq hc hu⟩⟩, fun hu ⟨K, hK⟩ => ?_, fun hu hcu => ?_⟩
  · have := isH1_density_mul_div hU Subset.rfl h.isCoeff hp hu hK
    exact ⟨⟨_, this.1⟩, ⟨_, this.2⟩⟩
  · have key : ∀ z l, closure (openSquare z l) ⊆ U → _ := fun z l hz =>
      isH1_density_mul_div (Spaces.isOpen_openSquare z l) (subset_closure.trans hz) h.isCoeff hp
        (hu z l hz) (exists_bound_square hcu hz).choose_spec
    exact ⟨⟨_, fun z l hz => (key z l hz).1⟩, ⟨_, fun z l hz => (key z l hz).2⟩⟩

end PlanarDrift
