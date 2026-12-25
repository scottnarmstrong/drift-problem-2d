module

public import PlanarDrift.Proofs.Good.RatiosA.Estimates
public import PlanarDrift.Proofs.Good.RatiosA.PotentialMain
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! For the target `Good.AveragesGauged`, §8.5: the differences of the averages of `ζ` and of
`ρζ` against `ψ_s` and `ψ_{2s}` are at most `CδM`, with `M` the supremum of `ζ` in a ring. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace Laplacian

namespace PlanarDrift.RatiosA

open Norms

variable {a : Plane} {s : ℝ}

/-- The partial derivatives of `φ_1`. -/
@[expose] noncomputable def dphi (i : Fin 2) (y : Plane) : ℝ :=
  fderiv ℝ (ringPotential 1) y (EuclideanSpace.single i 1)

theorem isTest_dphi (i : Fin 2) : IsTest ringU (dphi i) := by
  have h := Contraction.isTest_partial isTest_ringPotential_one i
  refine ⟨h.contDiff, h.compact, ?_⟩
  have hsub : tsupport (dphi i) ⊆ {y : Plane | 1 / 2 ≤ dist y 0 ∧ dist y 0 ≤ 2} := by
    refine closure_minimal (fun y hy => ?_) (isCompact_closedAnnulus 0 _ _).isClosed
    by_contra hn
    rw [mem_ofPred_eq, dist_zero_right, not_and_or, not_le, not_le] at hn
    refine hy ?_
    rcases hn with h1 | h1
    · have h2 : ringPotential 1 =ᶠ[nhds y] fun _ => ringPotential 1 0 :=
        (continuous_norm.continuousAt.eventually_lt_const h1).mono fun z hz =>
          ringPotential_one_of_le hz.le
      rw [dphi, h2.fderiv_eq]; simp
    · have h2 : ringPotential 1 =ᶠ[nhds y] fun _ => 0 :=
        (continuous_norm.continuousAt.eventually_const_lt h1).mono fun z hz =>
          ringPotential_one_of_ge hz.le
      rw [dphi, h2.fderiv_eq]; simp
  exact hsub.trans fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem isTest_density_one : IsTest ringU (ringDensity 1) :=
  (isTest_ringDensity one_pos).mono fun _ hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem isTest_density_two : IsTest ringU (ringDensity 2) :=
  (isTest_ringDensity two_pos).mono fun _ hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem ringDensity_two_comp (s : ℝ) (x : Plane) :
    ringDensity (2 * s) x = (s ^ 2)⁻¹ * ringDensity 2 (s⁻¹ • x) := by
  rw [ringDensity, ringDensity, smul_smul, ← mul_inv, mul_pow, mul_inv]
  ring

theorem mem_ring (hs : 0 < s) {x : Plane} (h : s⁻¹ • (x - a) ∈ ringU) :
    x ∈ annulus a (s / 4) (3 * s) := by
  rw [ringU, annulus, mem_ofPred_eq, dist_zero_right, norm_smul, norm_inv,
    Real.norm_of_nonneg hs.le, inv_mul_eq_div, lt_div_iff₀ hs, div_lt_iff₀ hs] at h
  rw [annulus, mem_ofPred_eq, dist_eq_norm]
  constructor <;> linarith [h.1, h.2]

theorem fderiv_comp_scale {ψ : Plane → ℝ} (hψ : Differentiable ℝ ψ) (a : Plane) (s : ℝ)
    (x v : Plane) : fderiv ℝ (fun x => ψ (s⁻¹ • (x - a))) x v =
      s⁻¹ * fderiv ℝ ψ (s⁻¹ • (x - a)) v := by
  have h1 : HasFDerivAt (fun x : Plane => s⁻¹ • (x - a)) (s⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
    ((hasFDerivAt_id x).sub_const a).const_smul s⁻¹
  have h2 : HasFDerivAt (fun x => ψ (s⁻¹ • (x - a))) _ x :=
    (hψ (s⁻¹ • (x - a))).hasFDerivAt.comp x h1
  rw [h2.fderiv]
  simp

/-- `∇(φ_1((·-a)/s))`, by components. -/
theorem inner_gradient_phi (u : Plane) (x : Plane) :
    ⟪u, ∇ (fun x => ringPotential 1 (s⁻¹ • (x - a))) x⟫ =
      s⁻¹ * (u 0 * dphi 0 (s⁻¹ • (x - a)) + u 1 * dphi 1 (s⁻¹ • (x - a))) := by
  have h : ∀ i : Fin 2, (∇ (ringPotential 1) (s⁻¹ • (x - a))) i = dphi i (s⁻¹ • (x - a)) := fun i =>
    Spaces.gradient_apply _ _ i
  rw [gradient_comp isTest_ringPotential_one.differentiable, real_inner_smul_right,
      Basic.inner_eq_sum,
    h, h]

theorem isFluxTest_phi (hs : 0 < s) :
    IsFluxTest (annulus a (s / 4) (3 * s)) fun x => ringPotential 1 (s⁻¹ • (x - a)) := by
  have h := isTest_comp (a := a) (W := univ) isTest_ringPotential_one hs fun _ _ => mem_univ _
  refine ⟨h.contDiff, h.compact, ?_⟩
  have hK : IsCompact (tsupport (dphi 0) ∪ tsupport (dphi 1)) :=
    (isTest_dphi 0).compact.union (isTest_dphi 1).compact
  refine (closure_minimal (t := (fun x : Plane => s⁻¹ • (x - a)) ⁻¹'
    (tsupport (dphi 0) ∪ tsupport (dphi 1))) (fun x hx => ?_)
    (hK.isClosed.preimage (by fun_prop))).trans fun x hx => mem_ring hs
      (hx.elim (fun h => (isTest_dphi 0).support h) fun h => (isTest_dphi 1).support h)
  by_contra hn
  rw [mem_preimage, mem_union, not_or] at hn
  refine hx (ext_inner_left ℝ fun u => ?_)
  rw [inner_gradient_phi, image_eq_zero_of_notMem_tsupport hn.1,
    image_eq_zero_of_notMem_tsupport hn.2]
  simp

/-- By parts, §8.5: `∫ ∇ζ·∇φ_s = ∫ ζ(ψ_s - ψ_{2s})`. -/
theorem integral_by_parts (hs : 0 < s) {ζ : Plane → ℝ} {q : Plane → Plane}
    (h : IsH1 (annulus a (s / 4) (3 * s)) ζ q) :
    ∫ x in annulus a (s / 4) (3 * s), ⟪q x, ∇ (fun x => ringPotential 1 (s⁻¹ • (x - a))) x⟫ =
      (∫ x, ζ x * ringDensity s (x - a)) - ∫ x, ζ x * ringDensity (2 * s) (x - a) := by
  set V := annulus a (s / 4) (3 * s) with hV
  have ht : ∀ i, IsTest V fun x => dphi i (s⁻¹ • (x - a)) := fun i =>
    isTest_comp (isTest_dphi i) hs fun x => mem_ring hs
  have hp := fun i => h.weakGrad _ (ht i) i
  have i1 : ∀ i, Integrable (fun x => q x i * dphi i (s⁻¹ • (x - a))) (volume.restrict V) :=
    fun i => (Spaces.memLp_apply h.gradMemLp i).integrable_mul ((ht i).memLp 2 _)
  have i2 : ∀ i : Fin 2, Integrable (fun x => ζ x * fderiv ℝ
      (fun x => dphi i (s⁻¹ • (x - a))) x (EuclideanSpace.single i 1)) (volume.restrict V) :=
    fun i => h.memLp.integrable_mul ((ht i).memLp_fderiv_apply _ 2 _)
  have hd : ∀ {g : Plane → ℝ}, IsTest ringU g →
      IsTest V fun x => g (s⁻¹ • (x - a)) := fun hg => isTest_comp hg hs fun x => mem_ring hs
  have i3 : ∀ {g : Plane → ℝ}, IsTest ringU g →
      Integrable (fun x => ζ x * g (s⁻¹ • (x - a))) (volume.restrict V) := fun hg =>
    h.memLp.integrable_mul ((hd hg).memLp 2 _)
  have e0 : ∀ {g : Plane → ℝ}, IsTest ringU g →
      ∫ x in V, ζ x * g (s⁻¹ • (x - a)) = ∫ x, ζ x * g (s⁻¹ • (x - a)) := fun hg =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [(hd hg).eq_zero_of_notMem hx, mul_zero]
  simp only [inner_gradient_phi, integral_const_mul]
  rw [integral_add (i1 0) (i1 1), ← neg_eq_iff_eq_neg.2 (hp 0), ← neg_eq_iff_eq_neg.2 (hp 1),
    ← neg_add, ← integral_add (i2 0) (i2 1)]
  have e1 : ∀ x, ζ x * fderiv ℝ (fun x => dphi 0 (s⁻¹ • (x - a))) x (EuclideanSpace.single 0 1) +
      ζ x * fderiv ℝ (fun x => dphi 1 (s⁻¹ • (x - a))) x (EuclideanSpace.single 1 1) =
      s⁻¹ * (ζ x * ringDensity 2 (s⁻¹ • (x - a)) - ζ x * ringDensity 1 (s⁻¹ • (x - a))) := by
    intro x
    have h1 := laplacian_ringPotential_one (s⁻¹ • (x - a))
    rw [Contraction.laplacian_eq_partial isTest_ringPotential_one, Fin.sum_univ_two] at h1
    rw [fderiv_comp_scale (isTest_dphi 0).differentiable,
      fderiv_comp_scale (isTest_dphi 1).differentiable, ← mul_sub, ← h1]
    have h2 : ∀ i, dphi i = fun y => fderiv ℝ (ringPotential 1) y (EuclideanSpace.single i 1) :=
      fun i => rfl
    simp only [h2]
    ring
  simp only [e1, integral_const_mul]
  rw [integral_sub (i3 isTest_density_two) (i3 isTest_density_one), e0 isTest_density_two,
    e0 isTest_density_one]
  simp only [ringDensity_scale s, ringDensity_two_comp s, mul_left_comm (ζ _),
    integral_const_mul]
  field_simp
  ring

/-- The three differences, §8.5. -/
theorem exists_core {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Plane) (s σ δ M : ℝ) (ρ k ζ : Plane → ℝ) (e q : Plane → Plane),
      0 < s → 1 / 2 ≤ σ → 0 ≤ δ → 0 ≤ M → IsH1 (annulus a (s / 4) (3 * s)) ζ q →
      IsCoeff (annulus a (s / 4) (3 * s)) ρ k →
      ContinuousOn e (annulus a (s / 4) (3 * s)) →
      (∀ x ∈ annulus a (s / 4) (3 * s), ‖ζ x‖ ≤ M) →
      (∀ x ∈ annulus a (s / 4) (3 * s), ‖e x‖ ≤ δ / s) →
      (∀ c ∈ ringU, SquareBounds ρ k σ C₀ δ s M ζ q (a + s • c)) →
      (∀ φ, IsFluxTest (annulus a (s / 4) (3 * s)) φ →
        ∫ x in annulus a (s / 4) (3 * s), ⟪flux ρ (-k) q x + ζ x • e x, ∇ φ x⟫ = 0) →
      |(∫ x, ζ x * ringDensity (2 * s) (x - a)) - ∫ x, ζ x * ringDensity s (x - a)| ≤
        C * δ * M ∧
      |∫ x, (ρ x - 1) * ζ x * ringDensity s (x - a)| ≤ C * δ * M ∧
      |∫ x, (ρ x - 1) * ζ x * ringDensity (2 * s) (x - a)| ≤ C * δ * M := by
  obtain ⟨K₀, hK₀, p0⟩ := exists_pair (isTest_dphi 0) 0
  obtain ⟨K₁, hK₁, p1⟩ := exists_pair (isTest_dphi 1) 1
  obtain ⟨P₁, hP₁, r1⟩ := exists_source isTest_density_one
  obtain ⟨P₂, hP₂, r2⟩ := exists_source isTest_density_two
  obtain ⟨D, hD⟩ := isTest_ringPotential_one.hasCompactSupport_gradient.exists_bound_of_continuous
    isTest_ringPotential_one.continuous_gradient
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨2 * ((K₀ + K₁) * C₀ + 36 * D) + (P₁ + P₂) * C₀ + 1, by positivity,
    fun a s σ δ M ρ k ζ e q hs hσ hδ hM hζ hc he hζM heM hB hflux => ?_⟩
  set V := annulus a (s / 4) (3 * s) with hV
  have hVo : IsOpen V := isOpen_annulus _ _ _
  have hδM : 0 ≤ δ * M := mul_nonneg hδ hM
  have a1 : 0 ≤ (K₀ + K₁) * C₀ * (δ * M) := by positivity
  have a2 : 0 ≤ D * (δ * M) := by positivity
  have a3 : 0 ≤ P₁ * C₀ * (δ * M) := by positivity
  have a4 : 0 ≤ P₂ * C₀ * (δ * M) := by positivity
  have hsq : ∀ c ∈ ringU, MemLp (fun x => (ρ x - 1) * ζ x) 2
      (volume.restrict (openSquare (a + s • c) (s * (1 / 8)))) := fun c hc =>
    ((DirichletAux.memLp_rho (hB c hc).isCoeff).sub (memLp_top_const 1)).mul (r := 2)
      (hB c hc).isH1.memLp
  have dens : ∀ {g : Plane → ℝ} {P : ℝ}, 0 ≤ P → (∀ (a : Plane) (s B : ℝ) (F : Plane → ℝ), 0 < s →
      0 ≤ B → (∀ c ∈ ringU, MemLp F 2 (volume.restrict (openSquare (a + s • c) (s * (1 / 8)))) ∧
        sourceNorm (1 / 10) (a + s • c) (s * (1 / 8))
          (source (a + s • c) (s * (1 / 8)) 0 F) ≤ ENNReal.ofReal B) →
      |∫ x, F x * g (s⁻¹ • (x - a))| ≤ P * B) →
      |∫ x, (ρ x - 1) * ζ x * ((s ^ 2)⁻¹ * g (s⁻¹ • (x - a)))| ≤ P * C₀ * (δ * M) := by
    intro g P hP h
    have h1 := h a s (C₀ * δ * s ^ 2 * M) (fun x => (ρ x - 1) * ζ x) hs (by positivity)
      fun c hc => ⟨hsq c hc, (hB c hc).density_le⟩
    simp only [mul_left_comm _ ((s ^ 2)⁻¹) _, integral_const_mul]
    rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact h1.trans_eq (by ring)
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · simp only [ringDensity_scale s]
    exact (dens hP₁ r1).trans (by linarith)
  · simp only [ringDensity_two_comp s]
    exact (dens hP₂ r2).trans (by linarith)
  -- the difference of the averages of `ζ`
  set φ : Plane → ℝ := fun x => ringPotential 1 (s⁻¹ • (x - a)) with hφ
  have hft : IsFluxTest V φ := isFluxTest_phi hs
  have hgr : MemLp (∇ φ) 2 (volume.restrict V) := (isH1_fluxTest hVo hft).gradMemLp
  have hF : MemLp (flux ρ (-k) q) 2 (volume.restrict V) :=
    hc.neg.memLp_flux hζ.gradMemLp
  set G : Plane → Plane := fun x => flux ρ (-k) q x - σ • q x with hG
  have hGm : MemLp G 2 (volume.restrict V) := hF.sub (hζ.gradMemLp.const_smul σ)
  have hvol : volume.real V ≤ 36 * s ^ 2 := by
    have h1 : V ⊆ openSquare a (6 * s) := annulus_subset_square a _ (by linarith)
    refine (measureReal_mono h1 (Spaces.volume_openSquare_ne_top a _)).trans_eq ?_
    rw [measureReal_def, volume_openSquare a (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hem : MemLp (fun x => ζ x • e x) 2 (volume.restrict V) :=
    have h1 : MemLp e ∞ (volume.restrict V) := memLp_top_of_bound
      (he.aestronglyMeasurable hVo.measurableSet) (δ / s)
      (ae_restrict_of_forall_mem hVo.measurableSet heM)
    hζ.memLp.smul (r := 2) h1
  have j1 := DirichletAux.integrable_inner hGm hgr
  have j2 := DirichletAux.integrable_inner hζ.gradMemLp hgr
  have j3 := DirichletAux.integrable_inner hem hgr
  have e1 := hflux φ hft
  have e2 : ∀ x, ⟪flux ρ (-k) q x + ζ x • e x, ∇ φ x⟫ =
      ⟪G x, ∇ φ x⟫ + σ * ⟪q x, ∇ φ x⟫ + ⟪ζ x • e x, ∇ φ x⟫ := fun x => by
    rw [hG]; simp only [inner_add_left, inner_sub_left, real_inner_smul_left]; ring
  simp only [e2] at e1
  have j4 : Integrable (fun x => ⟪G x, ∇ φ x⟫ + σ * ⟪q x, ∇ φ x⟫) (volume.restrict V) :=
    j1.add (j2.const_mul σ)
  rw [integral_add j4 j3, integral_add j1 (j2.const_mul σ),
    integral_const_mul, integral_by_parts hs hζ] at e1
  -- the term with the residual
  have b1 : |∫ x in V, ⟪ζ x • e x, ∇ φ x⟫| ≤ 36 * D * (δ * M) := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := V)
      (f := fun x => ⟪ζ x • e x, ∇ φ x⟫) (C := M * (δ / s) * (s⁻¹ * D))
      ((measure_mono (annulus_subset_square a _ (by linarith : 2 * (3 * s) ≤ 6 * s))).trans_lt
        (Spaces.volume_openSquare_ne_top a _).lt_top) fun x hx => by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [hφ, gradient_comp isTest_ringPotential_one.differentiable, norm_smul, norm_smul,
          norm_inv, Real.norm_of_nonneg hs.le]
        have := hζM x hx
        have := heM x hx
        have := hD (s⁻¹ • (x - a))
        gcongr
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left hvol (by positivity)).trans_eq ?_)
    field_simp
  -- the term with the flux
  have b2 : |∫ x in V, ⟪G x, ∇ φ x⟫| ≤ (K₀ + K₁) * C₀ * (δ * M) := by
    have ht : ∀ i, IsTest V fun x => dphi i (s⁻¹ • (x - a)) := fun i =>
      isTest_comp (isTest_dphi i) hs fun x => mem_ring hs
    have i1 : ∀ i, Integrable (fun x => G x i * dphi i (s⁻¹ • (x - a))) (volume.restrict V) :=
      fun i => (Spaces.memLp_apply hGm i).integrable_mul ((ht i).memLp 2 _)
    have e0 : ∀ i, ∫ x in V, G x i * dphi i (s⁻¹ • (x - a)) =
        ∫ x, G x i * dphi i (s⁻¹ • (x - a)) := fun i =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [(ht i).eq_zero_of_notMem hx, mul_zero]
    have hGb : ∀ c ∈ ringU, MemLp G 2 (volume.restrict (openSquare (a + s • c) (s * (1 / 8)))) ∧
        ENNReal.ofReal s * negNorm (1 / 10) (a + s • c) (s * (1 / 8)) G ≤
          ENNReal.ofReal (C₀ * δ * M) := fun c hc =>
      ⟨((hB c hc).isCoeff.neg.memLp_flux (hB c hc).isH1.gradMemLp).sub
        ((hB c hc).isH1.gradMemLp.const_smul σ), (hB c hc).flux_le⟩
    have c0 := p0 a s (C₀ * δ * M) G hs (by positivity) hGb
    have c1 := p1 a s (C₀ * δ * M) G hs (by positivity) hGb
    simp only [hφ, inner_gradient_phi, integral_const_mul]
    rw [integral_add (i1 0) (i1 1), e0, e0, abs_mul, abs_of_pos (by positivity),
      inv_mul_le_iff₀ hs]
    refine (abs_add_le _ _).trans ((add_le_add c0 c1).trans_eq ?_)
    ring
  set I₁ := ∫ x, ζ x * ringDensity s (x - a)
  set I₂ := ∫ x, ζ x * ringDensity (2 * s) (x - a)
  have b3 : σ * |I₂ - I₁| ≤ (K₀ + K₁) * C₀ * (δ * M) + 36 * D * (δ * M) := by
    have : σ * (I₂ - I₁) = (∫ x in V, ⟪G x, ∇ φ x⟫) + ∫ x in V, ⟪ζ x • e x, ∇ φ x⟫ := by
      linarith
    have hσ0 : |σ| = σ := abs_of_pos (by linarith)
    rw [← hσ0, ← abs_mul, this]
    exact (abs_add_le _ _).trans (add_le_add b2 b1)
  have b4 : 1 / 2 * |I₂ - I₁| ≤ σ * |I₂ - I₁| := by gcongr
  linarith

end PlanarDrift.RatiosA
