module

public import PlanarDrift.Proofs.Model.Resolvent.Identify
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Target `Resolvent.Poly` (§5.1, §7.4, §12.4): `P_r(φ + r²𝓛φ) = φ` for functions
of class `C²` of polynomial growth, and the first two moments. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

namespace Res

variable {η r : ℝ} {b : Plane → Plane}

theorem poly_le_exp {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Plane,
    (1 + ‖y‖) ^ n ≤ K * Real.exp (κ * ‖y‖) := by
  refine ⟨(κ ^ n)⁻¹ * n.factorial * Real.exp κ, by positivity, fun y => ?_⟩
  have h := Real.pow_div_factorial_le_exp (κ * (1 + ‖y‖)) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  calc (1 + ‖y‖) ^ n = (κ ^ n)⁻¹ * (κ ^ n * (1 + ‖y‖) ^ n) := by field_simp
    _ ≤ (κ ^ n)⁻¹ * (Real.exp (κ * (1 + ‖y‖)) * n.factorial) := by gcongr
    _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring

theorem continuous_laplacian_of_contDiff {φ : Plane → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (Δ φ) := by
  have h : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  rw [funext (Basic.laplacian_eq_sum φ)]
  fun_prop

/-- Green's formula for a function of class `C²` and a test function. -/
theorem integral_inner_gradient_contDiff {φ ψ : Plane → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hψ : IsTest univ ψ) : ∫ x, ⟪∇ φ x, ∇ ψ x⟫ = -∫ x, Δ φ x * ψ x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have hψ1 := hψ.contDiff.continuous
  have hψ2 : Continuous (fderiv ℝ ψ) := hψ.contDiff.continuous_fderiv (by simp)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := h1.continuous_fderiv one_ne_zero
  have h3 := h1.continuous
  set e : Fin 2 → Plane := fun i => EuclideanSpace.single i 1 with he
  have i1 : ∀ i, Integrable fun x => fderiv ℝ φ x (e i) * fderiv ℝ ψ x (e i) := fun i =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hψ.compact.fderiv_apply ℝ (e i)).mul_left
  have i2 : ∀ i, Integrable fun x => fderiv ℝ (fderiv ℝ φ) x (e i) (e i) * ψ x := fun i =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hψ.compact.mul_left
  have i3 : ∀ i, Integrable fun x => fderiv ℝ φ x (e i) * ψ x := fun i =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hψ.compact.mul_left
  have d : ∀ i x, fderiv ℝ (fun y => fderiv ℝ φ y (e i)) x (e i) =
      fderiv ℝ (fderiv ℝ φ) x (e i) (e i) := fun i x => by
    rw [fderiv_clm_apply (h1.differentiable one_ne_zero x) (differentiableAt_const _)]
    simp
  have h : ∀ i, ∫ x, fderiv ℝ φ x (e i) * fderiv ℝ ψ x (e i) =
      -∫ x, fderiv ℝ (fderiv ℝ φ) x (e i) (e i) * ψ x := fun i => by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun x => fderiv ℝ φ x (e i)) (g := ψ) (v := e i) (by simpa only [d] using i2 i)
      (i1 i) (i3 i) (fun x _ => (h1.differentiable one_ne_zero x).clm_apply
        (differentiableAt_const _)) (fun x _ => hψ.contDiff.differentiable (by simp) x)
    simpa only [d] using this
  have e1 : ∀ x, ⟪∇ φ x, ∇ ψ x⟫ = fderiv ℝ φ x (e 0) * fderiv ℝ ψ x (e 0) +
      fderiv ℝ φ x (e 1) * fderiv ℝ ψ x (e 1) := fun x => by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Spaces.gradient_apply, he, RCLike.inner_apply,
      conj_trivial]
    ring
  have e2 : ∀ x, Δ φ x * ψ x = fderiv ℝ (fderiv ℝ φ) x (e 0) (e 0) * ψ x +
      fderiv ℝ (fderiv ℝ φ) x (e 1) (e 1) * ψ x := fun x => by
    rw [Basic.laplacian_eq_sum, Fin.sum_univ_two, add_mul]
  simp only [e1, e2]
  rw [integral_add (i1 0) (i1 1), integral_add (i2 0) (i2 1), h 0, h 1]
  ring

theorem measurable_generator (hb : Measurable b) {φ : Plane → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Measurable (generator η b φ) :=
  (continuous_laplacian_of_contDiff hφ).measurable.sub ((hb.inner
    (Basic.continuous_gradient (hφ.of_le (by norm_num))).measurable).const_mul η)

/-- `(r⁻²+𝓛)φ = r⁻²(φ + r²𝓛φ)`. -/
theorem weak_generator (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ 2 φ) : IsWeakDriftSol univ η b (r ^ 2)⁻¹
      (fun x => (r ^ 2)⁻¹ * (φ x - r ^ 2 * generator η b φ x)) φ (∇ φ) := by
  intro ψ hψ
  rw [setIntegral_univ, setIntegral_univ]
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hg := Basic.continuous_gradient hφ1
  have hψc := hψ.contDiff.continuous
  have hψg := hψ.continuous_gradient
  have hφc := hφ.continuous
  have hL := continuous_laplacian_of_contDiff hφ
  have j1 : Integrable fun x => ⟪∇ φ x, ∇ ψ x⟫ :=
    (hg.inner hψg).integrable_of_hasCompactSupport
      (hψ.hasCompactSupport_gradient.mono fun x hx h => hx (by simp only [h, inner_zero_right]))
  have j2 : Integrable fun x => Δ φ x * ψ x :=
    (hL.mul hψc).integrable_of_hasCompactSupport hψ.compact.mul_left
  have j3 : Integrable fun x => (r ^ 2)⁻¹ * φ x * ψ x :=
    ((hφc.const_mul _).mul hψc).integrable_of_hasCompactSupport hψ.compact.mul_left
  have j4 : Integrable fun x => η * ⟪b x, ∇ φ x⟫ * ψ x := by
    have : Integrable fun x => |η| * ‖∇ φ x‖ * |ψ x| := by
      refine ((continuous_const.mul hg.norm).mul hψc.abs).integrable_of_hasCompactSupport ?_
      exact (hψ.compact.comp_left (g := fun t : ℝ => |t|) abs_zero).mul_left
    refine this.mono' ((((hb.inner hg.measurable).const_mul η).mul
      hψc.measurable).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    gcongr
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb1 x))
  have j5 : Integrable fun x => η * ⟪b x, ∇ φ x⟫ * ψ x + (r ^ 2)⁻¹ * φ x * ψ x := j4.add j3
  have e1 : ∀ x, ⟪∇ φ x, ∇ ψ x⟫ + (η * ⟪b x, ∇ φ x⟫ + (r ^ 2)⁻¹ * φ x) * ψ x =
      ⟪∇ φ x, ∇ ψ x⟫ + (η * ⟪b x, ∇ φ x⟫ * ψ x + (r ^ 2)⁻¹ * φ x * ψ x) := fun x => by ring
  have e2 : ∀ x, (r ^ 2)⁻¹ * (φ x - r ^ 2 * generator η b φ x) * ψ x =
      (η * ⟪b x, ∇ φ x⟫ * ψ x + (r ^ 2)⁻¹ * φ x * ψ x) - Δ φ x * ψ x := fun x => by
    rw [generator]
    field_simp
    ring
  simp only [e1, e2]
  rw [integral_add j1 j5, integral_sub j5 j2, integral_inner_gradient_contDiff hφ hψ]
  ring

/-- The first clause, and the integrability of functions of polynomial growth. -/
theorem poly_main (hη : 0 ≤ η) (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    (∀ (g : Plane → ℝ) (B : ℝ) (n : ℕ), Measurable g → (∀ y, |g y| ≤ B * (1 + ‖y‖) ^ n) →
      ∀ x, Integrable g (resolventLaw η b r x)) ∧
    ∀ (φ : Plane → ℝ) (B : ℝ) (n : ℕ), ContDiff ℝ 2 φ →
      (∀ y, |φ y| + ‖∇ φ y‖ + |Δ φ y| ≤ B * (1 + ‖y‖) ^ n) → ∀ x,
      Integrable φ (resolventLaw η b r x) ∧ Integrable (generator η b φ) (resolventLaw η b r x) ∧
      ∫ y, φ y ∂(resolventLaw η b r x) =
        φ x + r ^ 2 * ∫ y, generator η b φ y ∂(resolventLaw η b r x) := by
  obtain ⟨κ, hκ, hI, hU⟩ := exists_identify hη hr hb hb1
  have hint : ∀ (g : Plane → ℝ) (B : ℝ) (n : ℕ), Measurable g →
      (∀ y, |g y| ≤ B * (1 + ‖y‖) ^ n) → ∀ x, Integrable g (resolventLaw η b r x) := by
    intro g B n hg hgB x
    obtain ⟨K, hK, hKe⟩ := poly_le_exp hκ n
    have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (hgB 0)
    refine hI g (B * K) hg.aestronglyMeasurable (.of_forall fun y => (hgB y).trans ?_) x
    rw [mul_assoc]
    gcongr
    exact hKe y
  refine ⟨hint, fun φ B n hφ hφB x => ?_⟩
  have hB : 0 ≤ B := by
    have := hφB 0
    simp only [norm_zero, add_zero, one_pow, mul_one] at this
    exact le_trans (by positivity) this
  have hgm := measurable_generator (η := η) hb hφ
  have b1 : ∀ y, |φ y| ≤ B * (1 + ‖y‖) ^ n := fun y => by
    linarith [hφB y, norm_nonneg (∇ φ y), abs_nonneg (Δ φ y)]
  have b2 : ∀ y, |generator η b φ y| ≤ (1 + η) * B * (1 + ‖y‖) ^ n := fun y => by
    have h1 : |⟪b y, ∇ φ y⟫| ≤ ‖∇ φ y‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb1 y))
    have h2 := hφB y
    have h3 := abs_nonneg (φ y)
    have h4 := abs_nonneg (Δ φ y)
    have h5 := norm_nonneg (∇ φ y)
    calc |generator η b φ y| ≤ |Δ φ y| + |η * ⟪b y, ∇ φ y⟫| := abs_sub _ _
      _ = |Δ φ y| + η * |⟪b y, ∇ φ y⟫| := by rw [abs_mul, abs_of_nonneg hη]
      _ ≤ B * (1 + ‖y‖) ^ n + η * (B * (1 + ‖y‖) ^ n) := by gcongr <;> linarith
      _ = _ := by ring
  have I1 := hint φ B n hφ.continuous.measurable b1 x
  have I2 := hint _ _ n hgm b2 x
  refine ⟨I1, I2, ?_⟩
  obtain ⟨K, hK, hKe⟩ := poly_le_exp hκ n
  set D := B + r ^ 2 * ((1 + η) * B) with hD
  have hD0 : 0 ≤ D := by positivity
  have key := hU (fun y => φ y - r ^ 2 * generator η b φ y) φ (D * K)
    (hφ.continuous.measurable.sub (hgm.const_mul _)).aestronglyMeasurable
    (hφ.of_le (by norm_num)) (.of_forall fun y => ?_) (fun y => ?_) (weak_generator hr hb hb1 hφ)
  · have h1 := congrFun key x
    have h2 : resolventMean η b r (fun y => φ y - r ^ 2 * generator η b φ y) x =
        (∫ y, φ y ∂(resolventLaw η b r x)) -
          r ^ 2 * ∫ y, generator η b φ y ∂(resolventLaw η b r x) := by
      rw [resolventMean, integral_sub I1 (I2.const_mul _), integral_const_mul]
    rw [h1, h2]
    ring
  · calc _ ≤ |φ y| + |r ^ 2 * generator η b φ y| := abs_sub _ _
      _ = |φ y| + r ^ 2 * |generator η b φ y| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      _ ≤ B * (1 + ‖y‖) ^ n + r ^ 2 * ((1 + η) * B * (1 + ‖y‖) ^ n) := by
          gcongr
          exacts [b1 y, b2 y]
      _ = D * (1 + ‖y‖) ^ n := by rw [hD]; ring
      _ ≤ D * (K * Real.exp (κ * ‖y‖)) := by gcongr; exact hKe y
      _ = _ := by ring
  · calc _ ≤ B * (1 + ‖y‖) ^ n := b1 y
      _ ≤ D * (K * Real.exp (κ * ‖y‖)) := by
          gcongr
          exacts [le_add_of_nonneg_right (by positivity), hKe y]
      _ = _ := by ring

/-! ### The derivatives of the two polynomials -/

theorem hasFDerivAt_inner_sub (p z y : Plane) :
    HasFDerivAt (fun y => ⟪p, y - z⟫) (innerSL ℝ p) y := by
  rw [show (fun y => ⟪p, y - z⟫) = fun y => innerSL ℝ p y - innerSL ℝ p z from
    funext fun y => by rw [← map_sub]; rfl]
  exact (innerSL ℝ p).hasFDerivAt.sub_const _

theorem contDiff_inner_sub (p z : Plane) : ContDiff ℝ 2 fun y : Plane => ⟪p, y - z⟫ :=
  contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)

theorem gradient_inner_sub (p z y : Plane) : ∇ (fun y => ⟪p, y - z⟫) y = p := by
  rw [gradient, (hasFDerivAt_inner_sub p z y).fderiv]
  exact (InnerProductSpace.toDual ℝ Plane).symm_apply_apply p

theorem laplacian_inner_sub (p z y : Plane) : Δ (fun y => ⟪p, y - z⟫) y = 0 := by
  rw [Basic.laplacian_eq_sum]
  rw [show fderiv ℝ (fun y => ⟪p, y - z⟫) = fun _ => innerSL ℝ p from
    funext fun y => (hasFDerivAt_inner_sub p z y).fderiv]
  simp

theorem hasFDerivAt_inner_sub_sq (p z y : Plane) :
    HasFDerivAt (fun y => ⟪p, y - z⟫ ^ 2) ((2 * ⟪p, y - z⟫) • innerSL ℝ p) y := by
  have := (hasFDerivAt_inner_sub p z y).pow 2
  simpa using this

theorem gradient_inner_sub_sq (p z y : Plane) :
    ∇ (fun y => ⟪p, y - z⟫ ^ 2) y = (2 * ⟪p, y - z⟫) • p := by
  rw [gradient, (hasFDerivAt_inner_sub_sq p z y).fderiv, map_smulₛₗ]
  exact congrArg _ ((InnerProductSpace.toDual ℝ Plane).symm_apply_apply p)

theorem laplacian_inner_sub_sq (p z y : Plane) :
    Δ (fun y => ⟪p, y - z⟫ ^ 2) y = 2 * ‖p‖ ^ 2 := by
  rw [Basic.laplacian_eq_sum]
  rw [show fderiv ℝ (fun y => ⟪p, y - z⟫ ^ 2) = fun y => (2 * ⟪p, y - z⟫) • innerSL ℝ p from
    funext fun y => (hasFDerivAt_inner_sub_sq p z y).fderiv]
  set L : Plane →L[ℝ] Plane →L[ℝ] ℝ := ((2 : ℝ) • innerSL ℝ p).smulRight (innerSL ℝ p) with hL
  rw [show (fun y => (2 * ⟪p, y - z⟫) • innerSL ℝ p) = fun y => L y - L z from
    funext fun y => by rw [← map_sub]; rfl]
  have h : HasFDerivAt (fun y => L y - L z) L y := L.hasFDerivAt.sub_const _
  rw [h.fderiv, EuclideanSpace.real_norm_sq_eq]
  simp only [hL, Fin.sum_univ_two, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul, conj_trivial, one_mul]
  ring

theorem abs_inner_sub_le (p z y : Plane) : |⟪p, y - z⟫| ≤ ‖p‖ * (1 + ‖z‖) * (1 + ‖y‖) := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_assoc]
  gcongr
  nlinarith [norm_sub_le y z, norm_nonneg y, norm_nonneg z]

end Res

/-- `u.model.res.poly`, §5.1, §7.4, §12.4. -/
theorem Resolvent.Poly.proof : Resolvent.Poly.Stmt := by
  intro η r b hη hr hb hb1
  obtain ⟨hint, hmain⟩ := Res.poly_main hη hr hb hb1
  have hbi : ∀ (p z y : Plane), |⟪p, b y⟫ * ⟪p, y - z⟫| ≤
      ‖p‖ * (‖p‖ * (1 + ‖z‖)) * (1 + ‖y‖) ^ 1 := fun p z y => by
    rw [abs_mul, pow_one, mul_assoc ‖p‖]
    gcongr
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb1 y))
    · exact Res.abs_inner_sub_le p z y
  have ib : ∀ (p z x : Plane), Integrable (fun y => ⟪p, b y⟫ * ⟪p, y - z⟫)
      (resolventLaw η b r x) := fun p z x =>
    hint _ _ 1 (by fun_prop) (hbi p z) x
  have hsq : ∀ (p z y : Plane), ⟪p, y - z⟫ ^ 2 ≤ (‖p‖ * (1 + ‖z‖)) ^ 2 * (1 + ‖y‖) ^ 2 :=
    fun p z y => by
      rw [← mul_pow, ← sq_abs]
      gcongr
      exact Res.abs_inner_sub_le p z y
  have is : ∀ (p z x : Plane), Integrable (fun y => ⟪p, y - z⟫ ^ 2) (resolventLaw η b r x) :=
    fun p z x => hint _ _ 2 (by fun_prop) (fun y => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hsq p z y) x
  have hP : ∀ x, IsProbabilityMeasure (resolventLaw η b r x) := fun x => by
    obtain ⟨C, c, -, h⟩ := Resolvent.Law.proof (η * r)
    exact ((h η r b hη hr le_rfl hb hb1).2 x).1
  have three : ∀ p x z : Plane, ∫ y, ⟪p, y - z⟫ ^ 2 ∂(resolventLaw η b r x) =
      ⟪p, x - z⟫ ^ 2 + 2 * r ^ 2 * ‖p‖ ^ 2 -
        2 * r ^ 2 * η * ∫ y, ⟪p, b y⟫ * ⟪p, y - z⟫ ∂(resolventLaw η b r x) := by
    intro p x z
    have hP := hP x
    set M := ‖p‖ * (1 + ‖z‖) with hM
    have hM0 : 0 ≤ M := by positivity
    have h := (hmain (fun y => ⟪p, y - z⟫ ^ 2) (M ^ 2 + 2 * M * ‖p‖ + 2 * ‖p‖ ^ 2) 2
      ((Res.contDiff_inner_sub p z).pow 2) (fun y => ?_) x).2.2
    · rw [h]
      have e : ∀ y, generator η b (fun y => ⟪p, y - z⟫ ^ 2) y =
          2 * ‖p‖ ^ 2 - 2 * η * (⟪p, b y⟫ * ⟪p, y - z⟫) := fun y => by
        rw [generator, Res.laplacian_inner_sub_sq, Res.gradient_inner_sub_sq, inner_smul_right,
          real_inner_comm p (b y)]
        ring
      simp only [e]
      rw [integral_sub (integrable_const _) ((ib p z x).const_mul _),
        integral_const_mul (2 * η)]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    · rw [Res.laplacian_inner_sub_sq, Res.gradient_inner_sub_sq, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_two, abs_of_nonneg (sq_nonneg ⟪p, y - z⟫),
        abs_of_nonneg (show 0 ≤ 2 * ‖p‖ ^ 2 by positivity)]
      have h1 := hsq p z y
      have h2 := Res.abs_inner_sub_le p z y
      have h3 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
      have h4 : 1 + ‖y‖ ≤ (1 + ‖y‖) ^ 2 := by nlinarith
      calc _ ≤ M ^ 2 * (1 + ‖y‖) ^ 2 + 2 * (M * (1 + ‖y‖) ^ 2) * ‖p‖ +
            2 * ‖p‖ ^ 2 * (1 + ‖y‖) ^ 2 := by
            refine add_le_add (add_le_add h1 ?_) ?_
            · gcongr
              exact h2.trans (by gcongr)
            · exact le_mul_of_one_le_right (by positivity) (h3.trans h4)
        _ = _ := by ring
  refine ⟨hmain, fun x z => ?_, three, fun x z => ?_⟩
  · have hP := hP x
    have hnb : Integrable b (resolventLaw η b r x) :=
      Integrable.of_bound hb.aestronglyMeasurable 1 (.of_forall hb1)
    have hny : Integrable (fun y => y - z) (resolventLaw η b r x) := by
      refine (hint (fun y => ‖y - z‖) (1 + ‖z‖) 1 (by fun_prop) (fun y => ?_) x).mono'
        (by fun_prop) (.of_forall fun y => le_rfl)
      rw [abs_norm, pow_one]
      nlinarith [norm_sub_le y z, norm_nonneg y, norm_nonneg z]
    refine ext_inner_left ℝ fun p => ?_
    have h := (hmain (fun y => ⟪p, y - z⟫) (‖p‖ * (1 + ‖z‖) + ‖p‖) 1
      (Res.contDiff_inner_sub p z) (fun y => ?_) x).2.2
    · have e : ∀ y, generator η b (fun y => ⟪p, y - z⟫) y = -η * ⟪p, b y⟫ := fun y => by
        rw [generator, Res.laplacian_inner_sub, Res.gradient_inner_sub, real_inner_comm p (b y)]
        ring
      simp only [e] at h
      rw [integral_const_mul, integral_inner hnb, integral_inner hny] at h
      rw [h, inner_sub_right (𝕜 := ℝ) p (x - z), inner_smul_right, resolventMean]
      ring
    · rw [Res.laplacian_inner_sub, Res.gradient_inner_sub, abs_zero, add_zero, pow_one, add_mul]
      have h1 : 0 ≤ ‖p‖ * ‖y‖ := by positivity
      linarith [Res.abs_inner_sub_le p z y]
  · set e : Fin 2 → Plane := fun i => EuclideanSpace.single i 1 with he
    have n1 : ∀ i, ‖e i‖ = 1 := fun i => by simp [he]
    have c1 : ∀ (i : Fin 2) (v : Plane), ⟪e i, v⟫ = v i := fun i v => by
      simp [he, EuclideanSpace.inner_single_left]
    have d1 : ∀ v : Plane, ‖v‖ ^ 2 = ⟪e 0, v⟫ ^ 2 + ⟪e 1, v⟫ ^ 2 := fun v => by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, c1, c1]
    have d2 : ∀ v w : Plane, ⟪v, w⟫ = ⟪e 0, v⟫ * ⟪e 0, w⟫ + ⟪e 1, v⟫ * ⟪e 1, w⟫ := fun v w => by
      rw [PiLp.inner_apply, Fin.sum_univ_two, c1, c1, c1, c1]
      simp [mul_comm]
    simp only [d1, d2 (b _)]
    rw [integral_add (is _ _ _) (is _ _ _), integral_add (ib _ _ _) (ib _ _ _), three, three,
      n1, n1]
    ring

end PlanarDrift
