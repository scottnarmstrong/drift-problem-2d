module

public import PlanarDrift.Statements.Model.Continuity
import PlanarDrift.Proofs.Bg.Kernels.YukawaConv
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Model.Continuity.Joint
import PlanarDrift.Proofs.Model.Continuity.Mean
import PlanarDrift.Proofs.Model.Continuity.Modulus
import PlanarDrift.Proofs.Model.KilledB.Basic
import PlanarDrift.Proofs.Model.SetupMaps
import PlanarDrift.Proofs.Bg.Dirichlet.Basic

/-! Target `Model.Continuous` (`u.model.cont`, §1.8): the density, the residual, the stream function
and the means `P_r f` with their gradients are continuous in the drift and the point together.

For the density: `∫ ρ_r φ = ∫ P_r φ` for test functions (`Gauge.Duality`), so the densities converge
weakly, and the equation (`Gauge.Density`) gives a common modulus of continuity. The residual and
its gradient are convolutions of `G_r` and `∇G_r` with `η ρ_r b`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ModelCont

variable {η r : ℝ}

private theorem density_modulus (hρ : Gauge.Density.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (x : Plane)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (b : Drift) (y : Plane), dist y x < δ →
      dist (density η b r y) (density η b r x) < ε := by
  obtain ⟨C, hC, H⟩ := hρ (η * r)
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  set θ := (r ^ 2)⁻¹ with hθd
  set N₀ := √((max C (θ * (1 + C))) ^ 2) with hN
  obtain ⟨δ, hδ, h1⟩ := exists_modulus isOpen_univ (mem_univ x) η N₀ hε
  refine ⟨δ, hδ, fun b y hy => ?_⟩
  obtain ⟨c1, c2, p, c3, c4⟩ := H η r b hη hr le_rfl b.measurable_coe b.norm_value_le
  set ρ := density η b r with hρd
  have hC0 : 0 < C := by linarith
  have hρ0 (z : Plane) : 0 ≤ ρ z := (inv_pos.2 hC0).le.trans (c2 z).1
  have hfb (z : Plane) : |θ - θ * ρ z| ≤ θ * (1 + C) := by
    rw [show θ - θ * ρ z = θ * (1 - ρ z) by ring, abs_mul, abs_of_pos hθ]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hθ.le
    · linarith [(c2 z).2]
    · linarith [hρ0 z]
  have hfc : Continuous fun z => θ - θ * ρ z := by fun_prop
  have hfl (K : Set Plane) (hK : IsCompact K) := memLp_of_bdd hfc.aestronglyMeasurable
    (.of_forall hfb) K hK
  have hsq (g : Plane → ℝ) (M : ℝ) (hM : 0 ≤ M) (hMN : M ≤ max C (θ * (1 + C)))
      (hg : ∀ z, |g z| ≤ M) (l : ℝ) (hl : l ≤ 1) : √(∫ z in openSquare x l, g z ^ 2) ≤ N₀ := by
    refine Real.sqrt_le_sqrt ?_
    have hv : volume (openSquare x l) ≤ 1 := by
      rw [Hoelder.volume_openSquare]
      exact pow_le_one' (ENNReal.ofReal_le_one.2 hl) 2
    have h2 : ‖∫ z in openSquare x l, g z ^ 2‖ ≤ M ^ 2 * volume.real (openSquare x l) :=
      norm_setIntegral_le_of_norm_le_const (hv.trans_lt ENNReal.one_lt_top) fun z _ => by
        rw [norm_pow, Real.norm_eq_abs]
        gcongr
        exact hg z
    have h3 : volume.real (openSquare x l) ≤ 1 := by
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hv).trans_eq ENNReal.toReal_one
    calc _ ≤ _ := (le_abs_self _).trans h2
      _ ≤ M ^ 2 * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  refine h1 (fun z => η • b z) 0 p ρ (fun z => θ - θ * ρ z)
    (b.measurable_coe.const_smul η).aestronglyMeasurable aestronglyMeasurable_const
    (.of_forall fun z => ⟨?_, by simpa using hη⟩) c3 c1.continuousOn
    (fun z l _ => (hfl _ (Spaces.isBounded_openSquare z l).isCompact_closure).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)) (fun φ hφ => ?_)
    (fun l hl _ => ⟨hsq _ C hC0.le (le_max_left _ _) (fun z => ?_) l hl,
      hsq _ _ (by positivity) (le_max_right _ _) hfb l hl⟩) y hy
  · rw [norm_smul, Real.norm_of_nonneg hη]
    exact mul_le_of_le_one_right hη (b.norm_value_le z)
  · have h2 := c4 φ hφ
    have i1 := KilledB.integrableOn_rhs (fun K hK (_ : K ⊆ univ) => hfl K hK) hφ
    have hρl (K : Set Plane) (hK : IsCompact K) (_ : K ⊆ univ) := (memLp_of_bdd
      c1.aestronglyMeasurable (.of_forall fun z => (abs_of_nonneg (hρ0 z)).trans_le (c2 z).2)
      K hK).const_mul θ
    have i2 := KilledB.integrableOn_rhs hρl hφ
    have i3 := KilledB.integrableOn_rhs (f := fun _ => θ) (fun K hK (_ : K ⊆ univ) =>
      memLp_of_bdd aestronglyMeasurable_const (B := |θ|) (.of_forall fun _ => le_rfl) K hK) hφ
    have i4 : IntegrableOn (fun z => ⟪p z + (η * ρ z) • b z, ∇ φ z⟫ + θ * ρ z * φ z) univ := by
      obtain ⟨k1, k2⟩ := KilledB.memLp_of_isH1Loc isOpen_univ c3 hφ.compact hφ.support
      refine KilledB.integrableOn_of_tsupport (φ := φ) (fun z hz => ?_) ?_
      · rw [KilledB.gradient_eq_zero_off hz, image_eq_zero_of_notMem_tsupport hz]; simp
      · refine Integrable.add
          (DirichletAux.integrable_inner (k2.add ?_) (hφ.memLp_gradient 2 _))
          ((k1.const_mul θ).integrable_mul (hφ.memLp 2 _))
        refine (k1.const_mul η).of_le (((c1.const_mul η).aestronglyMeasurable).smul
          b.measurable_coe.aestronglyMeasurable) (.of_forall fun z => ?_)
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (b.norm_value_le z)
    have e1 : ∫ z in univ, (θ - θ * ρ z) * φ z =
        (∫ z in univ, θ * φ z) - ∫ z in univ, θ * ρ z * φ z := by
      rw [← integral_sub i3 i2]
      exact integral_congr_ae (.of_forall fun z => by ring)
    rw [e1, ← h2, ← integral_sub i4 i2]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, add_sub_cancel_right, smul_smul,
      mul_comm (ρ z)]
  · rw [abs_of_nonneg (hρ0 z)]; exact (c2 z).2

private theorem continuous_density (hK : Resolvent.Kernel.Stmt) (hS : Resolvent.Solves.Stmt)
    (hQ : Resolvent.Unique.Stmt) (hG : Gauge.Duality.Stmt) (hρ : Gauge.Density.Stmt) (hη : 0 ≤ η)
    (hr : 0 < r) : Continuous fun q : Drift × Plane => density η q.1 r q.2 := by
  refine continuous_joint (F := fun (b : Drift) x => density η b r x) (fun x => ?_)
    fun x ε hε => density_modulus hρ hη hr x hε
  refine Drift.continuous_of_ae fun bs b hb => ?_
  obtain ⟨C, hC, H⟩ := hρ (η * r)
  have hc (b : Drift) : Continuous (density η b r) :=
    (H η r b hη hr le_rfl b.measurable_coe b.norm_value_le).1
  refine tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_weak isOpen_univ (mem_univ x)
    (d := fun n y => density η (bs n) r y - density η b r y)
    (fun n => ((hc _).sub (hc _)).continuousOn) (fun φ hφ => ?_) fun ε hε => ?_)
  · simp only [Measure.restrict_univ]
    have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφ.compact
    have hi (b : Drift) : Integrable fun y => density η b r y * φ y := by
      have hH := H η r b hη hr le_rfl b.measurable_coe b.norm_value_le
      refine hφi.bdd_mul (c := C) (hc b).aestronglyMeasurable (.of_forall fun y => ?_)
      have h1 := hH.2.1 y
      rw [Real.norm_of_nonneg ((inv_nonneg.2 (zero_le_one.trans hC)).trans h1.1)]
      exact h1.2
    have e (n : ℕ) : ∫ y, (density η (bs n) r y - density η b r y) * φ y =
        (∫ y, resolventMean η (bs n) r φ y) - ∫ y, resolventMean η b r φ y := by
      have hd (b : Drift) := ((hG η r b hη hr b.measurable_coe b.norm_value_le).2 φ hφi).2.2
      rw [hd, hd, ← integral_sub (hi _) (hi _)]
      simp only [sub_mul]
    simp only [e]
    refine tendsto_sub_nhds_zero_iff.2 ?_
    obtain ⟨K, hK1, ⟨-, hK2⟩, hK3⟩ := exists_majorant hK η hr
    obtain ⟨B, hB⟩ := hφ.compact.exists_bound_of_continuous hφ.continuous
    have hKφ (x : Plane) : Integrable fun y => K (x - y) * |φ y| :=
      (hK1.comp_sub_left x).mul_bdd (c := B) hφ.continuous.abs.aestronglyMeasurable
        (.of_forall fun y => by simpa using hB y)
    refine tendsto_integral_of_dominated_convergence
      (fun x => (r ^ 2)⁻¹ * ∫ y, K (x - y) * |φ y|) (fun n =>
        ((hG η r (bs n) hη hr (bs n).measurable_coe (bs n).norm_value_le).2 φ
          hφi).2.1.aestronglyMeasurable) (Integrable.const_mul ?_ _)
      (fun n => .of_forall fun x => abs_resolventMean_le hr hK2
        (hK3 _ (bs n).measurable_coe (bs n).norm_value_le) x (hKφ x)) (.of_forall fun x => ?_)
    · have h1 := (hφi.abs.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hK1)
      refine h1.congr (.of_forall fun x => ?_)
      simp [convolution, mul_comm]
    · exact tendsto_mean hK hS hQ hη hr (fun n => ⟨(bs n).measurable_coe, (bs n).norm_value_le⟩)
        b.measurable_coe b.norm_value_le hb (B := B)
        (fun _ => ⟨hφ.continuous.aestronglyMeasurable, .of_forall hB⟩)
        hφ.continuous.aestronglyMeasurable (.of_forall hB)
          (.of_forall fun _ => tendsto_const_nhds) x
  · obtain ⟨δ, hδ, h1⟩ := density_modulus hρ hη hr x (half_pos hε)
    refine ⟨δ, hδ, fun n y hy => ?_⟩
    have h2 := h1 (bs n) y hy
    have h3 := h1 b y hy
    rw [Real.dist_eq] at h2 h3
    calc _ = |(density η (bs n) r y - density η (bs n) r x) -
          (density η b r y - density η b r x)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ ε := by linarith

/-- The field `r⁻² η ρ_r b`, whose convolution with `(r⁻²-Δ)⁻¹` is the residual. -/
private noncomputable def src (η r : ℝ) (b : Drift) (y : Plane) : Plane :=
  ((r ^ 2)⁻¹ * (η * density η b r y)) • b y

private theorem src_props (hK : Resolvent.Kernel.Stmt) (hS : Resolvent.Solves.Stmt)
    (hQ : Resolvent.Unique.Stmt) (hG : Gauge.Duality.Stmt) (hρ : Gauge.Density.Stmt) (hη : 0 ≤ η)
    (hr : 0 < r) : ∃ B : ℝ, (∀ b, AEStronglyMeasurable (src η r b) volume) ∧
      (∀ b x, ‖src η r b x‖ ≤ B) ∧ ∀ (bs : ℕ → Drift) (b : Drift),
        (∀ᵐ x, Tendsto (fun n => bs n x) atTop (𝓝 (b x))) →
        ∀ᵐ x, Tendsto (fun n => src η r (bs n) x) atTop (𝓝 (src η r b x)) := by
  obtain ⟨C, hC, H⟩ := hρ (η * r)
  have hc := continuous_density hK hS hQ hG hρ hη hr
  have hH (b : Drift) := H η r b hη hr le_rfl b.measurable_coe b.norm_value_le
  refine ⟨(r ^ 2)⁻¹ * (η * C), fun b => ?_, fun b x => ?_, fun bs b hb => ?_⟩
  · exact (((hH b).1.const_mul η).const_mul _).aestronglyMeasurable.smul
      b.measurable_coe.aestronglyMeasurable
  · have h0 : 0 ≤ density η b r x :=
      (inv_nonneg.2 (zero_le_one.trans hC)).trans ((hH b).2.1 x).1
    have h1 : 0 ≤ (r ^ 2)⁻¹ * (η * density η b r x) := by positivity
    rw [src, norm_smul, Real.norm_of_nonneg h1]
    refine (mul_le_of_le_one_right h1 (b.norm_value_le x)).trans ?_
    have := ((hH b).2.1 x).2
    gcongr
  · have hb' := Drift.tendsto_of_ae hb
    filter_upwards [hb] with x hx
    have hx' : Continuous fun b : Drift => (b, x) := by fun_prop
    have h0 : Continuous fun b : Drift => density η b r x :=
      Continuous.comp (f := fun b : Drift => (b, x))
        (g := fun q : Drift × Plane => density η q.1 r q.2) hc hx'
    have h1 : Tendsto (fun n => density η (bs n) r x) atTop (𝓝 (density η b r x)) :=
      Tendsto.comp (g := fun b : Drift => density η b r x) (h0.tendsto b) hb'
    simp only [src]
    exact ((h1.const_mul η).const_mul _).smul hx

private theorem residual_eq (η r : ℝ) (b : Drift) (x : Plane) :
    residual η b r x = ∫ y, yukawa (r ^ 2)⁻¹ (x - y) • src η r b y := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [src, smoothing, smul_smul]
  congr 1
  ring

private theorem residual_apply (hη : 0 < r) {η : ℝ} {b : Drift} {B : ℝ}
    (hm : AEStronglyMeasurable (src η r b) volume) (hB : ∀ x, ‖src η r b x‖ ≤ B) (i : Fin 2)
    (x : Plane) : residual η b r x i = ∫ y, yukawa (r ^ 2)⁻¹ (x - y) * src η r b y i := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have h1 := ((Kernels.conv_bounded (ContinuousLinearMap.lsmul ℝ ℝ) (fun k e => by simp [norm_smul])
    (Kernels.integrable_yukawa hθ) hm (.of_forall hB)).2 x).1
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm h1
  rw [residual_eq]
  exact h2.symm

private theorem fderiv_residual (hR : Gauge.Residual.Stmt) (hη : 0 ≤ η) (hr : 0 < r) {b : Drift}
    {B : ℝ} (hm : AEStronglyMeasurable (src η r b) volume) (hB : ∀ x, ‖src η r b x‖ ≤ B)
    (i j : Fin 2) (x : Plane) :
    fderiv ℝ (residual η b r) x (EuclideanSpace.single i 1) j =
      (∫ y, src η r b y j • ∇ (yukawa (r ^ 2)⁻¹) (x - y)) i := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  obtain ⟨C, H⟩ := hR (η * r)
  have hd : DifferentiableAt ℝ (residual η b r) x := (H η r b hη hr le_rfl b.measurable_coe
    b.norm_value_le).1.differentiable one_ne_zero x
  have hm' : AEStronglyMeasurable (fun y => src η r b y j) volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hm
  obtain ⟨-, -, h3, -⟩ := (Bg.YukawaConv.proof _ hθ).1 (fun y => src η r b y j)
    (fun x => residual η b r x j) B hm'
    (.of_forall fun y => (PiLp.norm_apply_le (src η r b y) j).trans (hB y))
    (residual_apply hr hm hB j)
  rw [← h3 x, Spaces.gradient_apply]
  have h4 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h4).symm

end ModelCont

open ModelCont

theorem Model.Continuous.proof_of (hK : Resolvent.Kernel.Stmt) (hL : Resolvent.Law.Stmt)
    (hS : Resolvent.Solves.Stmt) (hQ : Resolvent.Unique.Stmt) (hG : Gauge.Duality.Stmt)
    (hρ : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) : Model.Continuous.Stmt := by
  intro η r hη hr
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  obtain ⟨B, s1, s2, s3⟩ := src_props hK hS hQ hG hρ hη hr
  refine ⟨continuous_density hK hS hQ hG hρ hη hr, ?_, ?_, ?_, fun f B hf hlim =>
    continuous_mean hK hS hQ hη hr hf hlim⟩
  · simp only [residual_eq]
    exact continuous_conv (ContinuousLinearMap.lsmul ℝ ℝ) (fun k e => by simp [norm_smul])
      (Kernels.integrable_yukawa hθ) s1 (fun b => .of_forall (s2 b)) s3
  · have h1 (i j : Fin 2) : Continuous fun q : Drift × Plane =>
        fderiv ℝ (residual η q.1 r) q.2 (EuclideanSpace.single i 1) j := by
      simp only [fun q : Drift × Plane => fderiv_residual hR hη hr (s1 q.1) (s2 q.1) i j q.2]
      refine (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp ?_
      exact continuous_conv (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun k e => by simp [norm_smul, mul_comm]) (Kernels.integrable_gradient_yukawa hθ)
        (h := fun b y => src η r b y j)
        (fun b => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable (s1 b))
        (fun b => .of_forall fun y => (PiLp.norm_apply_le (src η r b y) j).trans (s2 b y))
        (fun bs b h => (s3 bs b h).mono fun x hx =>
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto _).comp hx)
    exact ((h1 0 1).sub (h1 1 0)).const_mul (r ^ 2)
  · have h1 (i : Fin 2) : Continuous fun q : Drift × Plane => resolventMean η q.1 r q.1 q.2 i := by
      have h2 := (continuous_mean hK hS hQ hη hr (f := fun b y => b y i) (B := 1)
        (fun b => ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
          b.measurable_coe.aestronglyMeasurable, .of_forall fun y =>
            (PiLp.norm_apply_le (b y) i).trans (b.norm_value_le y)⟩)
        (fun bs b h => h.mono fun x hx =>
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp hx)).1
      refine h2.congr fun q => ?_
      have := KilledB.isProbabilityMeasure_resolventLaw hL (η := η) hr q.1.measurable_coe
        q.1.norm_value_le q.2
      have h3 : Integrable q.1 (resolventLaw η q.1 r q.2) :=
        Integrable.of_bound q.1.measurable_coe.aestronglyMeasurable 1
          (.of_forall q.1.norm_value_le)
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm h3
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi h1)

end PlanarDrift
