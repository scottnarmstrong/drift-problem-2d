module

public import PlanarDrift.Proofs.Residual.LeadingB.Periodic
public import PlanarDrift.Proofs.Residual.LeadingB.True

/-! `u.CU.mean`, §11.4: the expectation of the integral of the leading field. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.LeadingB

variable {ω : Plane → ℝ} {ψ : Plane → Plane} {B : ℝ}

/-- Taylor's formula with the second derivative. -/
lemma norm_taylor_le (h : ContDiff ℝ 2 ψ) (hB : ∀ x, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ B) (y s : Plane) :
    ‖ψ (y + s) - ψ y - fderiv ℝ ψ y s‖ ≤ B * ‖s‖ ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1 (z : Plane) : ‖fderiv ℝ ψ z - fderiv ℝ ψ y‖ ≤ B * ‖z - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => differentiable_fderiv h z) (fun z _ => by rw [norm_fderiv_fderiv]; exact hB z)
      (mem_univ y) (mem_univ z)
  have h2 := (convex_closedBall y ‖s‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := ψ) (f' := fderiv ℝ ψ) (φ := fderiv ℝ ψ y) (C := B * ‖s‖)
    (fun z _ => (h.differentiable two_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (h1 z).trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz) hB0))
    (Metric.mem_closedBall_self (norm_nonneg s)) (y := y + s) (by simp)
  rw [add_sub_cancel_left] at h2
  rw [sq, ← mul_assoc]
  exact h2

lemma norm_second_difference_le (h : ContDiff ℝ 2 ψ) (hB : ∀ x, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ B)
    (y s : Plane) : ‖ψ y - (1 / 2 : ℝ) • (ψ (y + s) + ψ (y + -s))‖ ≤ B * ‖s‖ ^ 2 := by
  have h1 := norm_taylor_le h hB y s
  have h2 := norm_taylor_le h hB y (-s)
  rw [norm_neg] at h2
  have e : ψ y - (1 / 2 : ℝ) • (ψ (y + s) + ψ (y + -s)) =
      -((1 / 2 : ℝ) • ((ψ (y + s) - ψ y - fderiv ℝ ψ y s) +
        (ψ (y + -s) - ψ y - fderiv ℝ ψ y (-s)))) := by
    rw [map_neg]; module
  rw [e, norm_neg, norm_smul]
  have := norm_add_le (ψ (y + s) - ψ y - fderiv ℝ ψ y s) (ψ (y + -s) - ψ y - fderiv ℝ ψ y (-s))
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- The integral of a periodic odd field against a smooth field, §11.4. -/
lemma abs_integral_periodic_le (hω : IsLatticeProfile ω) {F : Plane → Plane} (hF : Continuous F)
    (hper : ∀ k : Fin 2 → ℤ, ∀ x, F (x + latticePoint k) = F x) (hodd : ∀ x, F (-x) = -F x)
    {D : ℝ} (hD : ∀ x, ‖F x‖ ≤ D) (h : ContDiff ℝ 2 ψ)
    (hB : ∀ x, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ B) {c : Plane} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hs : ∀ x, ψ x ≠ 0 → ‖x - c‖ ≤ ρ) :
    |∫ y, ⟪F y, ψ y⟫| ≤ 16 * D * B * (ρ + 2) ^ 2 := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall c ρ) fun x hx => by
      by_contra h'
      exact hx (by simpa [dist_eq_norm] using hs x h')
  have hκc := continuous_evenKernel hω
  have hκs : ∀ x, evenKernel ω x ≠ 0 → ‖x‖ ≤ 2 := fun x => norm_le_of_evenKernel hω
  set J : Plane → ℝ := fun s => ∫ y, ⟪F y, ψ (y + s)⟫ with hJ
  have hJi (s : Plane) : Integrable fun y => ⟪F y, ψ (y + s)⟫ := by
    refine (hF.inner (h.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport ?_
    have h1 : HasCompactSupport fun y => ψ (y + s) :=
      hψc.comp_homeomorph (Homeomorph.addRight s)
    exact h1.mono' fun y hy => subset_tsupport _ fun h0 => hy (by simp [h0])
  -- the average of `J`
  have hi : Integrable (Function.uncurry fun s y => evenKernel ω s * ⟪F (y - s), ψ y⟫)
      ((volume : Measure Plane).prod (volume : Measure Plane)) := by
    have hcont : Continuous (Function.uncurry fun s y => evenKernel ω s * ⟪F (y - s), ψ y⟫) :=
      (hκc.comp continuous_fst).mul ((hF.comp (continuous_snd.sub continuous_fst)).inner
        (h.continuous.comp continuous_snd))
    rw [← Measure.volume_eq_prod]
    refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro
      ((isCompact_closedBall (0 : Plane) 2).prod (isCompact_closedBall c ρ)) fun q hq => ?_)
    by_contra h'
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h'
    refine hq ⟨by simpa using hκs _ h1, ?_⟩
    have h3 : ψ q.2 ≠ 0 := fun h0 => h2 (by simp [h0])
    simpa [dist_eq_norm] using hs _ h3
  have eJ (s : Plane) : ∫ y, evenKernel ω s * ⟪F (y - s), ψ y⟫ = evenKernel ω s * J s := by
    rw [integral_const_mul]
    congr 1
    rw [← integral_add_right_eq_self _ s]
    simp only [add_sub_cancel_right, hJ]
  have hκJ : Integrable fun s => evenKernel ω s * J s := by
    have := hi.integral_prod_left
    simpa only [Function.uncurry_apply_pair, eJ] using this
  have h0 : ∫ s, evenKernel ω s * J s = 0 := by
    calc _ = ∫ s, ∫ y, evenKernel ω s * ⟪F (y - s), ψ y⟫ := by simp only [eJ]
      _ = ∫ y, ∫ s, evenKernel ω s * ⟪F (y - s), ψ y⟫ := integral_integral_swap hi
      _ = ∫ y : Plane, (0 : ℝ) := by
          refine integral_congr_ae (.of_forall fun y => ?_)
          have h1 : Integrable fun s => evenKernel ω s • F (y - s) :=
            ((hκc.smul (hF.comp (by fun_prop)))).integrable_of_hasCompactSupport
              (HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 2) fun s hs' => by
                by_contra h'
                exact hs' (by simpa using hκs s (smul_ne_zero_iff.1 h').1))
          have h2 := integral_inner (𝕜 := ℝ) h1 (ψ y)
          rw [integral_evenKernel_smul hω hF hper hodd y, inner_zero_right] at h2
          simp only
          rw [← h2]
          refine integral_congr_ae (.of_forall fun s => ?_)
          simp only [inner_smul_right, real_inner_comm]
      _ = 0 := integral_zero _ _
  have hκJ' : Integrable fun s => evenKernel ω s * J (-s) := by
    have := hκJ.comp_neg
    simpa only [evenKernel_neg] using this
  have h0' : ∫ s, evenKernel ω s * J (-s) = 0 := by
    rw [← h0, ← integral_neg_eq_self]
    simp only [evenKernel_neg, neg_neg]
  -- the difference
  have hκi : Integrable (evenKernel ω) :=
    hκc.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_closedBall (0 : Plane) 2) fun s hs' => by
        by_contra h'
        exact hs' (by simpa using hκs s h'))
  have hd (s : Plane) (hs2 : ‖s‖ ≤ 2) :
      |J 0 - 1 / 2 * (J s + J (-s))| ≤ 16 * D * B * (ρ + 2) ^ 2 := by
    have e : J 0 - 1 / 2 * (J s + J (-s)) =
        ∫ y, ⟪F y, ψ y - (1 / 2 : ℝ) • (ψ (y + s) + ψ (y + -s))⟫ := by
      have h1 : J 0 = ∫ y, ⟪F y, ψ y⟫ := by simp only [hJ, add_zero]
      rw [h1]
      simp only [hJ]
      rw [← integral_add (hJi s) (hJi (-s)), ← integral_const_mul, ← integral_sub]
      · refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [inner_sub_right, inner_smul_right, inner_add_right]
      · simpa only [add_zero] using hJi 0
      · exact ((hJi s).add (hJi (-s))).const_mul _
    rw [e, ← Real.norm_eq_abs]
    have hz : ∀ y, y ∉ Metric.closedBall c (ρ + 2) →
        ⟪F y, ψ y - (1 / 2 : ℝ) • (ψ (y + s) + ψ (y + -s))⟫ = 0 := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      have key (v : Plane) (hv : ‖v‖ ≤ 2) : ψ (y + v) = 0 := by
        by_contra h'
        have h1 := hs _ h'
        have h2 : ‖y - c‖ ≤ ‖y + v - c‖ + ‖v‖ := by
          calc _ = ‖(y + v - c) - v‖ := by congr 1; abel
            _ ≤ _ := norm_sub_le _ _
        linarith
      have h1 := key 0 (by simp)
      rw [add_zero] at h1
      rw [h1, key s hs2, key (-s) (by rwa [norm_neg])]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (norm_setIntegral_le_of_norm_le_const (C := D * (B * 4))
      measure_closedBall_lt_top fun y _ => ?_).trans ?_
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul (hD y) ?_ (norm_nonneg _) hD0)
      refine (norm_second_difference_le h hB y s).trans (mul_le_mul_of_nonneg_left ?_ hB0)
      nlinarith [norm_nonneg s]
    · have hv : volume.real (Metric.closedBall c (ρ + 2)) = Real.pi * (ρ + 2) ^ 2 := by
        rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), mul_comm,
          ENNReal.toReal_ofReal Real.pi_pos.le]
      rw [hv]
      have hp := Real.pi_le_four
      have : D * (B * 4) * (Real.pi * (ρ + 2) ^ 2) ≤ D * (B * 4) * (4 * (ρ + 2) ^ 2) := by gcongr
      linarith
  have e0 : ∫ y, ⟪F y, ψ y⟫ = J 0 := by simp only [hJ, add_zero]
  have e1 : J 0 = ∫ s, evenKernel ω s * (J 0 - 1 / 2 * (J s + J (-s))) := by
    have : ∀ s, evenKernel ω s * (J 0 - 1 / 2 * (J s + J (-s))) = evenKernel ω s * J 0 -
        1 / 2 * (evenKernel ω s * J s + evenKernel ω s * J (-s)) := fun s => by ring
    simp only [this]
    have hadd : Integrable fun s => evenKernel ω s * J s + evenKernel ω s * J (-s) := hκJ.add hκJ'
    rw [integral_sub (hκi.mul_const _) (hadd.const_mul _), integral_const_mul,
      integral_add hκJ hκJ', h0, h0', integral_mul_const, integral_evenKernel hω]
    ring
  rw [e0, e1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (hκi.mul_const (16 * D * B * (ρ + 2) ^ 2)) (.of_forall fun s => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_of_nonneg (evenKernel_nonneg hω s)]
    by_cases hk : evenKernel ω s = 0
    · simp [hk]
    · exact mul_le_mul_of_nonneg_left (hd s (hκs s hk)) (evenKernel_nonneg hω s)
  · rw [integral_mul_const, integral_evenKernel hω, one_mul]

end PlanarDrift.LeadingB
