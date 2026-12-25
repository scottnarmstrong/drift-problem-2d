module

public import PlanarDrift.Proofs.Density.Octave.Fields
public import PlanarDrift.Proofs.Density.Octave.Correlation

/-! The removal of the two averages in Step 3 of the proof of Lemma 9.2, §9.1: the
integral of `Υ` against `φ(· - a - t)` is, up to its sign, the integral of `𝐞_ℓ` against `∇φ(· - a)`
with an error of the second order in `ℓ`, since `ψ_ℓ` is even. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensOctave

/-- The error field. -/
@[expose] noncomputable def smoothError (φ ψ : Plane → ℝ) (a t x : Plane) : Plane :=
  ∇ φ (x - a) - ∫ τ, ψ τ • ∇ φ (x - a + τ - t)

lemma integral_gradient_eq_zero {h : Plane → ℝ} (hh : IsTest univ h) : ∫ x, ∇ h x = 0 := by
  have hi : Integrable (∇ h) :=
    hh.continuous_gradient.integrable_of_hasCompactSupport hh.hasCompactSupport_gradient
  ext i
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).integral_comp_comm hi
  have h2 : ∫ x, ∇ h x i = 0 := by
    have hs := hh.hasCompactSupport_fderiv_apply (EuclideanSpace.single i 1)
    have hc := hh.continuous_fderiv_apply (EuclideanSpace.single i 1)
    simp only [Spaces.gradient_apply]
    have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
      (f := fun _ => (1 : ℝ)) (g := h) (v := EuclideanSpace.single i 1) (by simp)
      (by simpa using hc.integrable_of_hasCompactSupport hs)
      (by simpa using hh.continuous.integrable_of_hasCompactSupport hh.compact)
      (fun x _ => differentiableAt_const _) (fun x _ => hh.differentiable x)
    simpa using h4
  exact h1.symm.trans h2

variable {φ ψ : Plane → ℝ} {ρ ℓ : ℝ} {A A' : ℕ → ℝ}

lemma continuous_smoothError (hφ : Bump φ ρ A) (hψ : Bump ψ ℓ A') (a t : Plane) :
    Continuous (smoothError φ ψ a t) := by
  have hg := hφ.continuous_grad
  refine (hg.comp (continuous_id.sub continuous_const)).sub ?_
  have hi : Integrable fun τ => A 1 * ‖ψ τ‖ :=
    (hψ.test.continuous.integrable_of_hasCompactSupport hψ.test.compact).norm.const_mul _
  refine continuous_of_dominated (fun x => ?_) (fun x => .of_forall fun τ => ?_) hi
    (.of_forall fun τ => ?_)
  · exact (hψ.test.continuous.smul (hg.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_smul, mul_comm]
    gcongr
    exact hφ.grad_le _
  · have h : Continuous fun x : Plane => x - a + τ - t := by fun_prop
    exact (hg.comp h).const_smul (ψ τ)

/-- The error field is small and lives in a disk. -/
lemma norm_smoothError_le (hφ : Bump φ ρ A) (hψ : Bump ψ ℓ A') (hψ0 : ∀ y, 0 ≤ ψ y)
    (h1 : ∫ y, ψ y = 1) (he : ∀ y, ψ (-y) = ψ y) (hℓ : 0 ≤ ℓ) (hA2 : 0 ≤ A 2) (hA3 : 0 ≤ A 3)
    {a t : Plane} (ht : ‖t‖ ≤ 2) (x : Plane) :
    ‖smoothError φ ψ a t x‖ ≤ A 3 * ℓ ^ 2 + 2 * A 2 ∧
      (ρ + ℓ + 2 < ‖x - a‖ → smoothError φ ψ a t x = 0) := by
  have hg := hφ.continuous_grad
  have hψi : Integrable ψ := hψ.test.continuous.integrable_of_hasCompactSupport hψ.test.compact
  set u := x - a with hu
  have int (v : Plane → Plane) (hv : Continuous v) : Integrable fun τ => ψ τ • ∇ φ (v τ) :=
    (hψ.test.continuous.smul (hg.comp hv)).integrable_of_hasCompactSupport
      hψ.test.compact.smul_right
  have hsupp (τ : Plane) (h : ψ τ ≠ 0) : ‖τ‖ ≤ ℓ := by
    by_contra h2
    exact h (hψ.zero_of τ (not_le.1 h2))
  constructor
  · have i0 : Integrable fun τ => ψ τ • ∇ φ u := int (fun _ => u) continuous_const
    have i1 := int (fun τ => u + τ) (by fun_prop)
    have i2 := int (fun τ => u - τ) (by fun_prop)
    have i3 := int (fun τ => u + τ - t) (by fun_prop)
    have c0 : ∫ τ, ψ τ • ∇ φ u = ∇ φ u := by rw [integral_smul_const, h1, one_smul]
    have c2 : ∫ τ, ψ τ • ∇ φ (u - τ) = ∫ τ, ψ τ • ∇ φ (u + τ) := by
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun τ => ?_)
      simp only [he, sub_neg_eq_add]
    have second : ‖(∫ τ, ψ τ • ∇ φ (u + τ)) + (∫ τ, ψ τ • ∇ φ (u + τ)) - (2 : ℝ) • ∇ φ u‖ ≤
        2 * A 3 * ℓ ^ 2 := by
      have e : (∫ τ, ψ τ • ∇ φ (u + τ)) + (∫ τ, ψ τ • ∇ φ (u + τ)) - (2 : ℝ) • ∇ φ u =
          ∫ τ, ψ τ • (∇ φ (u + τ) + ∇ φ (u - τ) - (2 : ℝ) • ∇ φ u) := by
        have e1 (τ : Plane) : ψ τ • (∇ φ (u + τ) + ∇ φ (u - τ) - (2 : ℝ) • ∇ φ u) =
            ψ τ • ∇ φ (u + τ) + ψ τ • ∇ φ (u - τ) - (2 : ℝ) • (ψ τ • ∇ φ u) := by
          rw [smul_sub, smul_add, smul_comm (ψ τ) (2 : ℝ)]
        have i4 : Integrable fun τ => ψ τ • ∇ φ (u + τ) + ψ τ • ∇ φ (u - τ) := i1.add i2
        have i5 : Integrable fun τ => (2 : ℝ) • (ψ τ • ∇ φ u) := i0.smul (2 : ℝ)
        simp only [e1]
        rw [integral_sub i4 i5, integral_add i1 i2, c2, integral_smul, c0]
      rw [e]
      refine (norm_integral_le_of_norm_le (hψi.mul_const (2 * A 3 * ℓ ^ 2))
        (.of_forall fun τ => ?_)).trans (by rw [integral_mul_const, h1, one_mul])
      rw [norm_smul, Real.norm_of_nonneg (hψ0 τ)]
      by_cases h : ψ τ = 0
      · rw [h, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ((hφ.second u τ).trans ?_) (hψ0 τ)
      gcongr
      exact hsupp τ h
    have first : ‖(∫ τ, ψ τ • ∇ φ (u + τ)) - ∫ τ, ψ τ • ∇ φ (u + τ - t)‖ ≤ 2 * A 2 := by
      rw [← integral_sub i1 i3]
      refine (norm_integral_le_of_norm_le (hψi.mul_const (2 * A 2))
        (.of_forall fun τ => ?_)).trans (by rw [integral_mul_const, h1, one_mul])
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hψ0 τ)]
      refine mul_le_mul_of_nonneg_left ((hφ.grad_sub_le _ _).trans ?_) (hψ0 τ)
      rw [sub_sub_cancel, mul_comm]
      gcongr
    set I := ∫ τ, ψ τ • ∇ φ (u + τ)
    have e : smoothError φ ψ a t x =
        (-(1 / 2 : ℝ)) • (I + I - (2 : ℝ) • ∇ φ u) + (I - ∫ τ, ψ τ • ∇ φ (u + τ - t)) := by
      rw [smoothError, ← hu]
      module
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ first)
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]
    linarith
  · intro h
    rw [smoothError, ← hu, hφ.grad_zero_of u (by linarith), zero_sub, neg_eq_zero]
    refine integral_eq_zero_of_ae (.of_forall fun τ => ?_)
    by_cases h2 : ψ τ = 0
    · simp [h2]
    have h3 : ‖u‖ ≤ ‖u + τ - t‖ + ‖τ‖ + ‖t‖ := by
      have e : u = (u + τ - t) - τ + t := by abel
      calc ‖u‖ = ‖(u + τ - t) - τ + t‖ := by rw [← e]
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    simp only [Pi.zero_apply]
    rw [hφ.grad_zero_of _ (by linarith [hsupp τ h2]), smul_zero]

/-- The integral of `Υ` against `φ(· - a - t)`. -/
lemma integral_smeared_mul (hφ : Bump φ ρ A) (hψ : Bump (ringDensity ℓ) ℓ A') {η : ℝ} {b : Drift}
    (hc : Continuous (residual η b ℓ)) {M : ℝ} (hM : ∀ x, ‖residual η b ℓ x‖ ≤ M)
    (a t : Plane) :
    (∫ x, ⟪residual η b ℓ x, ∇ φ (x - a)⟫) + ∫ y, smearedDivergence η b ℓ y * φ (y - a - t) =
      ∫ x, ⟪residual η b ℓ x, smoothError φ (ringDensity ℓ) a t x⟫ := by
  set ψ := ringDensity ℓ
  set e := residual η b ℓ
  have hg := hφ.continuous_grad
  have hgψ := hψ.continuous_grad
  have hφi : Integrable φ := hφ.test.continuous.integrable_of_hasCompactSupport hφ.test.compact
  have hgi : Integrable (∇ φ) :=
    hg.integrable_of_hasCompactSupport hφ.test.hasCompactSupport_gradient
  have hgψi : Integrable (∇ ψ) :=
    hgψ.integrable_of_hasCompactSupport hψ.test.hasCompactSupport_gradient
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- the exchange of the integrals
  have hi : Integrable fun r : Plane × Plane => ⟪e r.2, ∇ ψ (r.1 - r.2)⟫ * φ (r.1 - a - t) := by
    have hT : MeasurePreserving (fun r : Plane × Plane => (r.1, r.1 - r.2)) volume volume := by
      have h1 := (measurePreserving_prod_add (volume : Measure Plane) (volume : Measure Plane)).comp
        ((MeasurePreserving.id (volume : Measure Plane)).prod
          (Measure.measurePreserving_neg (volume : Measure Plane)))
      have e : (fun r : Plane × Plane => (r.1, r.1 - r.2)) =
          (fun r : Plane × Plane => (r.1, r.1 + r.2)) ∘ Prod.map id Neg.neg := by
        funext r
        simp [sub_eq_add_neg]
      rw [e]
      exact h1
    have h3 : Integrable fun y => ‖φ (y - a - t)‖ := by
      have h4 := (hφi.comp_sub_right (a + t)).norm
      simpa only [← sub_sub] using h4
    have h2 : Integrable fun r : Plane × Plane => M * (‖φ (r.1 - a - t)‖ * ‖∇ ψ r.2‖) :=
      (h3.mul_prod hgψi.norm).const_mul M
    refine (hT.integrable_comp_of_integrable h2).mono' ?_ (.of_forall fun r => ?_)
    · exact (((hc.comp continuous_snd).inner (hgψ.comp (continuous_fst.sub continuous_snd))).mul
        (hφ.test.continuous.comp ((continuous_fst.sub continuous_const).sub
          continuous_const))).aestronglyMeasurable
    · simp only [Function.comp]
      rw [norm_mul]
      calc _ ≤ M * ‖∇ ψ (r.1 - r.2)‖ * ‖φ (r.1 - a - t)‖ := by
            gcongr
            exact (norm_inner_le_norm _ _).trans (by gcongr; exact hM _)
        _ = _ := by ring
  have h1 : ∫ y, smearedDivergence η b ℓ y * φ (y - a - t) =
      ∫ x, ∫ y, ⟪e x, ∇ ψ (y - x)⟫ * φ (y - a - t) := by
    rw [← integral_integral_swap (f := fun y x => ⟪e x, ∇ ψ (y - x)⟫ * φ (y - a - t)) hi]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [smearedDivergence]
    rw [integral_mul_const]
  -- the integration by parts
  have h2 (x : Plane) : ∫ y, ⟪e x, ∇ ψ (y - x)⟫ * φ (y - a - t) =
      ⟪e x, -∫ τ, ψ τ • ∇ φ (x - a + τ - t)⟫ := by
    have t1 : IsTest univ fun y => φ (y - a - t) := by
      have := hφ.isTest_comp_sub (a + t)
      simpa only [← sub_sub] using this
    have t2 : IsTest univ fun y => ψ (y - x) := hψ.isTest_comp_sub x
    have t3 : IsTest univ fun y => φ (y - a - t) * ψ (y - x) :=
      ⟨t1.contDiff.mul t2.contDiff, t2.compact.mul_left, subset_univ _⟩
    have g1 (y : Plane) : ∇ (fun y => φ (y - a - t)) y = ∇ φ (y - a - t) := by
      have := gradient_comp_sub φ (a + t) y
      simpa only [← sub_sub] using this
    have g3 (y : Plane) : ∇ (fun y => φ (y - a - t) * ψ (y - x)) y =
        φ (y - a - t) • ∇ ψ (y - x) + ψ (y - x) • ∇ φ (y - a - t) := by
      rw [Spaces.gradient_mul (t1.differentiable y) (t2.differentiable y), g1, gradient_comp_sub]
    have j1 : Integrable fun y => φ (y - a - t) • ∇ ψ (y - x) :=
      (t1.continuous.smul (hgψ.comp (continuous_sub_right x))).integrable_of_hasCompactSupport
        t1.compact.smul_right
    have j2 : Integrable fun y => ψ (y - x) • ∇ φ (y - a - t) :=
      (t2.continuous.smul (hg.comp (by fun_prop))).integrable_of_hasCompactSupport
        t2.compact.smul_right
    have h3 := integral_gradient_eq_zero t3
    simp only [g3] at h3
    rw [integral_add j1 j2] at h3
    have h4 : ∫ y, ψ (y - x) • ∇ φ (y - a - t) = ∫ τ, ψ τ • ∇ φ (x - a + τ - t) := by
      rw [← integral_add_right_eq_self _ x]
      refine integral_congr_ae (.of_forall fun τ => ?_)
      simp only [add_sub_cancel_right]
      congr 2
      abel
    rw [← h4, ← eq_neg_of_add_eq_zero_left h3, ← integral_inner j1]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [inner_smul_right]
    ring
  have h5 : Integrable fun x => ⟪e x, ∇ φ (x - a)⟫ := by
    refine ((hgi.comp_sub_right a).norm.const_mul M).mono'
      (hc.inner (hg.comp (continuous_sub_right a))).aestronglyMeasurable (.of_forall fun x => ?_)
    exact (norm_inner_le_norm _ _).trans (by gcongr; exact hM x)
  have h6 : Integrable fun x => ⟪e x, -∫ τ, ψ τ • ∇ φ (x - a + τ - t)⟫ := by
    refine hi.integral_prod_right.congr (.of_forall fun x => ?_)
    exact h2 x
  rw [h1]
  simp only [h2]
  rw [← integral_add h5 h6]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [smoothError, inner_sub_right, inner_neg_right]
  ring

end PlanarDrift.DensOctave
