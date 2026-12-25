module

public import PlanarDrift.Statements.Excess.Theorems
public import PlanarDrift.Proofs.Bg.Spaces.Affine

/-! Target `Drift.Rescale` (§4.6): the Dirichlet problem in `V = K⁻¹U`, with the norms. The
change of variables `x ↦ K x` is that of `Proofs/Bg/Spaces/Affine.lean` with `z = 0`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace MainSteps

variable {U : Set Plane} {K : ℝ}

/-- A dilation carries a Lipschitz domain into a Lipschitz domain. -/
theorem isLipschitzDomain_preimage (hK : 0 < K) (h : IsLipschitzDomain U) :
    IsLipschitzDomain ((K • ·) ⁻¹' U) := by
  have hcont : Continuous fun x : Plane => K • x := continuous_const_smul K
  refine ⟨h.isOpen.preimage hcont, ?_, fun x hx => ?_⟩
  · rw [preimage_smul₀ hK.ne']
    exact h.isBounded.smul₀ _
  · obtain ⟨O, l, L, γ, hl, hγ, H⟩ := h.graph (K • x) (hcont.frontier_preimage_subset U hx)
    refine ⟨O, l / K, L, fun t => K⁻¹ * γ (K * t), by positivity, ?_, fun y hy => ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun s t => ?_
      have h1 := hγ.dist_le_mul (K * s) (K * t)
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hK] at h1
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hK),
        inv_mul_le_iff₀ hK]
      exact h1.trans_eq (by ring)
    · have h1 : dist (K • y) (K • x) < l := by
        rw [dist_smul₀, Real.norm_of_nonneg hK.le]
        rwa [lt_div_iff₀ hK, mul_comm] at hy
      have h2 := H (K • y) h1
      rw [← smul_sub, map_smul, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul] at h2
      rw [mem_preimage, h2, inv_mul_lt_iff₀ hK]

/-- The norm of `L²` under a dilation. -/
theorem eLpNorm_dilation {E : Type*} [NormedAddCommGroup E] (hK : 0 < K) (g : Plane → E) :
    eLpNorm g 2 (volume.restrict U) =
      ENNReal.ofReal K * eLpNorm (fun x => g (K • x)) 2 (volume.restrict ((K • ·) ⁻¹' U)) := by
  have h1 := Spaces.map_affine_restrict (0 : Plane) hK.ne' U
  have h2 := (Spaces.measurableEmbedding_affine (0 : Plane) hK.ne').eLpNorm_map_measure (g := g)
    (p := 2) (μ := volume.restrict ((fun y : Plane => 0 + K • y) ⁻¹' U))
  have hc : ENNReal.ofReal (K ^ 2)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have e : ENNReal.ofReal (K ^ 2)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal = ENNReal.ofReal K⁻¹ := by
    rw [← inv_pow, ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    simp
  rw [h1, eLpNorm_smul_measure_of_ne_zero hc, e, smul_eq_mul] at h2
  simp only [zero_add, Function.comp_def] at h2
  rw [← h2, ← mul_assoc, ← ENNReal.ofReal_mul hK.le, mul_inv_cancel₀ hK.ne', ENNReal.ofReal_one,
    one_mul]

theorem isH1_dilation (hK : 0 < K) {u : Plane → ℝ} {p : Plane → Plane} (h : IsH1 U u p) :
    IsH1 ((K • ·) ⁻¹' U) (fun x => u (K • x)) (fun x => K • p (K • x)) := by
  simpa only [zero_add] using h.comp_affine 0 hK.ne'

theorem isH10_dilation (hK : 0 < K) {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p) :
    IsH10 ((K • ·) ⁻¹' U) (fun x => u (K • x)) (fun x => K • p (K • x)) := by
  simpa only [zero_add] using h.comp_affine 0 hK.ne'

theorem setIntegral_dilation (hK : 0 < K) (f : Plane → ℝ) :
    ∫ x in (K • ·) ⁻¹' U, K ^ 2 * f (K • x) = ∫ x in U, f x := by
  have h := Spaces.setIntegral_affine 0 hK.ne' U f
  simp only [zero_add] at h
  rw [integral_const_mul, h, mul_inv_cancel_left₀ (by positivity)]

/-- A multiple of a dilated function: the norm of `L²`. -/
theorem eLpNorm_const_dilation_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hK : 1 ≤ K) (hc : 0 ≤ c) (hcK : c ≤ K ^ 3) (g : Plane → E) :
    eLpNorm (fun x => c • g (K • x)) 2 (volume.restrict ((K • ·) ⁻¹' U)) ≤
      ENNReal.ofReal (K ^ 2) * eLpNorm g 2 (volume.restrict U) := by
  have hK0 : 0 < K := by linarith
  rw [show (fun x => c • g (K • x)) = c • fun x => g (K • x) from rfl, eLpNorm_const_smul,
    eLpNorm_dilation hK0 g, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    Real.enorm_eq_ofReal hc]
  gcongr
  linarith [show K ^ 2 * K = K ^ 3 by ring]

/-- The solution of the Dirichlet problem under a dilation. -/
theorem solvesDirichlet_dilation (hK : 0 < K) {σ : ℝ} {β : Plane → Plane} {f h u : Plane → ℝ}
    (H : SolvesDirichlet U σ β f h u) :
    SolvesDirichlet ((K • ·) ⁻¹' U) σ (fun x => K • β (K • x)) (fun x => K ^ 2 * f (K • x))
      (fun x => h (K • x)) (fun x => u (K • x)) := by
  obtain ⟨p, q, h1, h2, h3⟩ := H
  refine ⟨_, _, isH1_dilation hK h1, isH10_dilation hK h2, fun φ hφ => ?_⟩
  set ψ : Plane → ℝ := fun x => φ (K⁻¹ • x) with hψd
  have hψ : IsTest U ψ := by
    have := Spaces.isTest_comp_inv_affine (z := 0) (l := K) (U := U) (φ := φ)
      (by simpa only [zero_add] using hφ) hK.ne'
    simpa only [neg_zero, zero_add] using this
  have e0 : ∀ x, φ x = ψ (K • x) := fun x => by rw [hψd]; simp only [inv_smul_smul₀ hK.ne']
  have e1 : ∀ x, ∇ φ x = K • ∇ ψ (K • x) := fun x => by
    have h3 : HasFDerivAt (fun y : Plane => K • y) (K • ContinuousLinearMap.id ℝ Plane) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).const_smul K
    have h4 := ((hψ.differentiable (K • x)).hasFDerivAt.comp x h3).fderiv
    have h5 : (ψ ∘ fun y : Plane => K • y) = φ := funext fun y => (e0 y).symm
    rw [h5] at h4
    have h6 : fderiv ℝ φ x = K • fderiv ℝ ψ (K • x) := by
      rw [h4]; ext v; simp
    rw [gradient, gradient, h6, map_smul]
  have i1 : ∫ x in (K • ·) ⁻¹' U, ⟪K • p (K • x), ∇ φ x⟫ = ∫ x in U, ⟪p x, ∇ ψ x⟫ := by
    rw [← setIntegral_dilation (U := U) hK fun x => ⟪p x, ∇ ψ x⟫]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [e1, real_inner_smul_left, real_inner_smul_right]
    ring
  have i2 : ∫ x in (K • ·) ⁻¹' U, ⟪K • β (K • x), K • p (K • x)⟫ * φ x =
      ∫ x in U, ⟪β x, p x⟫ * ψ x := by
    rw [← setIntegral_dilation (U := U) hK fun x => ⟪β x, p x⟫ * ψ x]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [← e0, real_inner_smul_left, real_inner_smul_right]
    ring
  have i3 : ∫ x in (K • ·) ⁻¹' U, K ^ 2 * f (K • x) * φ x = ∫ x in U, f x * ψ x := by
    rw [← setIntegral_dilation (U := U) hK fun x => f x * ψ x]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [← e0]
    ring
  rw [i1, i2, i3]
  exact h3 ψ hψ

end MainSteps

open MainSteps

/-- §4.6: the Dirichlet problem in `V = K⁻¹U`, with the norms. -/
theorem Drift.Rescale.proof : Drift.Rescale.Stmt := by
  intro U K _ hK
  have hK0 : 0 < K := by linarith
  refine ⟨isLipschitzDomain_preimage hK0, fun f h p ph H hf hh => ?_,
    fun σ β f h u => solvesDirichlet_dilation hK0, fun g => eLpNorm_dilation hK0 g⟩
  have a0 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have a1 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have a2 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  refine ⟨fun x => K ^ 2 • K • p (K • x), fun x => K • ph (K • x),
    fun i x => K • K • H i (K • x), (isH1_dilation hK0 hf).const_smul (K ^ 2),
    ⟨isH1_dilation hK0 hh.isH1, fun i => (isH1_dilation hK0 (hh.grad i)).const_smul K⟩, ?_⟩
  have b1 := eLpNorm_const_dilation_le (U := U) hK (sq_nonneg K) a2 f
  have b2 := eLpNorm_const_dilation_le (U := U) hK (by positivity)
    (show K ^ 2 * K ≤ K ^ 3 from (pow_succ K 2).ge) p
  have b3 := eLpNorm_const_dilation_le (U := U) hK zero_le_one a0 h
  have b4 := eLpNorm_const_dilation_le (U := U) hK hK0.le a1 ph
  have b5 := fun i => eLpNorm_const_dilation_le (U := U) hK (mul_self_nonneg K)
    ((sq K).ge.trans a2) (H i)
  simp only [one_smul, mul_smul] at b2 b3 b5
  simp only [smul_eq_mul] at b1
  unfold h2Norm h1Norm
  rw [mul_add, mul_add, mul_add, mul_add, Finset.mul_sum]
  exact add_le_add (add_le_add b1 b2)
    (add_le_add (add_le_add b3 b4) (Finset.sum_le_sum fun i _ => b5 i))

end PlanarDrift
