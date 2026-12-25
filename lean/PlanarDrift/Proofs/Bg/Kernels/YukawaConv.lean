module

public import PlanarDrift.Proofs.Bg.Kernels.ConvBounded
public import PlanarDrift.Proofs.Bg.Kernels.HeatConv
public import PlanarDrift.Proofs.Bg.Spaces.Test
public import Mathlib.Analysis.Convolution

/-! `Bg.YukawaConv` (§5.1): the bounded weak solution of `θv - Δv = h`. The convolution is the
integral over the time of `e^{-θt} P_t h`, which is differentiated under the integral sign. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Kernels

/-! ### The identity for the kernel at one point -/

theorem iteratedFDeriv_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Plane → E} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (n : ℕ) (x z : Plane) :
    iteratedFDeriv ℝ n (fun z => u (x - z)) z = (-1 : ℝ) ^ n • iteratedFDeriv ℝ n u (x - z) := by
  have h : ContDiff ℝ n fun w => u (w + x) :=
    (hu.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast le_top)
  have h1 := congrFun (iteratedFDeriv_comp_const_smul (-1 : ℝ) h) z
  simp only [neg_smul, one_smul, iteratedFDeriv_comp_add_right, neg_add_eq_sub] at h1
  exact h1

theorem BddSmooth.reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Plane → E}
    (hu : BddSmooth u) (x : Plane) : BddSmooth fun z => u (x - z) where
  contDiff := hu.contDiff.comp (contDiff_const.sub contDiff_id)
  bound n := by
    obtain ⟨M, hM⟩ := hu.bound n
    refine ⟨M, fun z => ?_⟩
    rw [iteratedFDeriv_reflect hu.contDiff, norm_smul]
    simpa using hM (x - z)

theorem laplacian_eq_sum_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Plane → E) (x : Plane) : Δ u x = ∑ i : Fin 2, iteratedFDeriv ℝ 2 u x
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  rw [Basic.laplacian_eq_sum]; simp [iteratedFDeriv_two_apply]

theorem laplacian_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Plane → E}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x z : Plane) : Δ (fun z => u (x - z)) z = Δ u (x - z) := by
  simp [laplacian_eq_sum_iterated, iteratedFDeriv_reflect hu]

theorem integral_yukawa_sub_mul_apply {θ : ℝ} (hθ : 0 < θ) {u : Plane → ℝ} (hu : BddSmooth u)
    (x : Plane) : ∫ y, yukawa θ (x - y) * (θ * u y - Δ u y) = u x := by
  have h := integral_yukawa_mul_apply hθ (hu.reflect x)
  simp only [laplacian_reflect hu.contDiff, sub_zero] at h
  rw [← h, ← integral_sub_left_eq_self (fun y => yukawa θ (x - y) * (θ * u y - Δ u y)) volume x]
  simp

theorem bddSmooth_of_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Plane → E}
    (h : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) : BddSmooth φ where
  contDiff := h
  bound n := (h.continuous_iteratedFDeriv
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv n)

theorem _root_.PlanarDrift.IsTest.bddSmooth {U : Set Plane} {φ : Plane → ℝ} (hφ : IsTest U φ) :
    BddSmooth φ := bddSmooth_of_compact hφ.contDiff hφ.compact

/-! ### The gradient of the convolution -/

theorem integral_smul_gradient_yukawa {θ : ℝ} (hθ : 0 < θ) {w : Plane → ℝ} {M : ℝ}
    (hw : AEStronglyMeasurable w volume) (hM : ∀ᵐ z, ‖w z‖ ≤ M) :
    IntegrableOn (fun t => Real.exp (-(θ * t)) • ∫ z, w z • ∇ (heat t) z) (Ioi 0) ∧
    ∫ z, w z • ∇ (yukawa θ) z =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) • ∫ z, w z • ∇ (heat t) z := by
  have hi : Integrable (fun p : ℝ × Plane => w p.2 • (Real.exp (-(θ * p.1)) • ∇ (heat p.1) p.2))
      ((volume.restrict (Ioi 0)).prod volume) :=
    (integrable_prod_gradient_heat hθ).bdd_smul M hw.comp_snd
      (Measure.quasiMeasurePreserving_snd.ae hM)
  simp_rw [← integral_smul, smul_comm (Real.exp _) (w _)]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun t x => w x • (Real.exp (-(θ * t)) • ∇ (heat t) x)) hi]
  refine integral_congr_ae ((gradient_yukawa_ae hθ).mono fun z hz => ?_)
  dsimp only
  rw [hz, integral_smul]

variable {θ B : ℝ} {h : Plane → ℝ}

private theorem reflect_bdd (hm : AEStronglyMeasurable h volume) (hB : ∀ᵐ x, |h x| ≤ B)
    (x : Plane) : AEStronglyMeasurable (fun z => h (x - z)) volume ∧
      ∀ᵐ z, ‖h (x - z)‖ ≤ B :=
  have hq := ((volume : Measure Plane).measurePreserving_sub_left x).quasiMeasurePreserving
  ⟨hm.comp_quasiMeasurePreserving hq, hq.ae hB⟩

theorem hasFDerivAt_heat_conv {t : ℝ} (ht : 0 < t) (hm : AEStronglyMeasurable h volume)
    (hB : ∀ᵐ x, |h x| ≤ B) (x : Plane) :
    HasFDerivAt (fun x => ∫ y, h y * heat t (x - y))
      (InnerProductSpace.toDual ℝ Plane (∫ y, h y • ∇ (heat t) (x - y))) x := by
  have hs := smoothFamily_heat_conv ht hm hB
  have h1 := hs.fderiv_integral isOpen_univ (mem_univ x)
  have h2 : DifferentiableAt ℝ (fun x => ∫ y, h y * heat t (x - y)) x :=
    ((contDiffOn_univ.1 (hs.contDiffOn isOpen_univ)).differentiable (by simp)) x
  have h3 := h2.hasFDerivAt
  refine h3.congr_fderiv (h1.2.trans ?_)
  have e : ∀ y, fderiv ℝ (fun x => h y * heat t (x - y)) x =
      InnerProductSpace.toDual ℝ Plane (h y • ∇ (heat t) (x - y)) := by
    intro y
    have hd : DifferentiableAt ℝ (heat t) (x - y) :=
      (contDiff_heat t).differentiable (by simp) _
    have h4 : HasFDerivAt (fun x => heat t (x - y)) (fderiv ℝ (heat t) (x - y)) x := by
      have h5 := hd.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
      rw [ContinuousLinearMap.comp_id] at h5
      exact h5
    rw [(h4.const_mul (h y)).fderiv, map_smul, gradient, LinearIsometryEquiv.apply_symm_apply]
  simp_rw [e]
  exact (InnerProductSpace.toDual ℝ Plane).toContinuousLinearEquiv.integral_comp_comm _

theorem norm_heat_conv_gradient_le {t : ℝ} (ht : 0 < t) (hm : AEStronglyMeasurable h volume)
    (hB : ∀ᵐ x, |h x| ≤ B) (x : Plane) :
    ‖∫ y, h y • ∇ (heat t) (x - y)‖ ≤ B * (√Real.pi / 2 * t ^ (-(1 / 2) : ℝ)) := by
  have := ((conv_bounded (ContinuousLinearMap.lsmul ℝ ℝ).flip
    (fun k e => by simp [norm_smul, mul_comm]) (integrable_gradient_heat ht) hm hB).2 x).2
  rwa [integral_norm_gradient_heat ht] at this

/-- The convolution of the kernel with a bounded function is differentiable. -/
theorem hasFDerivAt_yukawa_conv (hθ : 0 < θ) (hm : AEStronglyMeasurable h volume)
    (hB : ∀ᵐ x, |h x| ≤ B) (x : Plane) :
    HasFDerivAt (fun x => ∫ y, yukawa θ (x - y) * h y)
      (InnerProductSpace.toDual ℝ Plane (∫ y, h y • ∇ (yukawa θ) (x - y))) x := by
  have r1 : ∀ x, IntegrableOn (fun t => Real.exp (-(θ * t)) * ∫ y, h y * heat t (x - y)) (Ioi 0) ∧
      ∫ y, yukawa θ (x - y) * h y =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) * ∫ y, h y * heat t (x - y) := by
    intro x
    have a := integral_yukawa_mul hθ (reflect_bdd hm hB x).1 (reflect_bdd hm hB x).2
    have e : ∀ k : Plane → ℝ, ∫ z, k z * h (x - z) = ∫ y, h y * k (x - y) := by
      intro k
      rw [← integral_sub_left_eq_self (fun y => h y * k (x - y)) volume x]
      simp [mul_comm]
    simp_rw [e] at a
    simp_rw [mul_comm (yukawa θ _)]
    exact a
  have r2 : IntegrableOn (fun t => Real.exp (-(θ * t)) • ∫ y, h y • ∇ (heat t) (x - y)) (Ioi 0) ∧
      ∫ y, h y • ∇ (yukawa θ) (x - y) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) • ∫ y, h y • ∇ (heat t) (x - y) := by
    have a := integral_smul_gradient_yukawa hθ (reflect_bdd hm hB x).1 (reflect_bdd hm hB x).2
    have e : ∀ k : Plane → Plane, ∫ z, h (x - z) • k z = ∫ y, h y • k (x - y) := by
      intro k
      rw [← integral_sub_left_eq_self (fun y => h y • k (x - y)) volume x]
      simp
    simp_rw [e] at a
    exact a
  set L := (InnerProductSpace.toDual ℝ Plane).toContinuousLinearEquiv
  have e1 : (fun x => ∫ y, yukawa θ (x - y) * h y) = fun x =>
      ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * t)) * ∫ y, h y * heat t (x - y) :=
    funext fun x => (r1 x).2
  have e2 : InnerProductSpace.toDual ℝ Plane (∫ y, h y • ∇ (yukawa θ) (x - y)) =
      ∫ t in Ioi (0 : ℝ), L (Real.exp (-(θ * t)) • ∫ y, h y • ∇ (heat t) (x - y)) := by
    rw [r2.2]; exact (L.integral_comp_comm _).symm
  rw [e1, e2]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (F := fun x t => Real.exp (-(θ * t)) * ∫ y, h y * heat t (x - y))
    (F' := fun x t => L (Real.exp (-(θ * t)) • ∫ y, h y • ∇ (heat t) (x - y)))
    (bound := fun t => B * (√Real.pi / 2) * (Real.exp (-(θ * t)) * t ^ (-(1 / 2) : ℝ)))
    univ_mem (.of_forall fun x => (r1 x).1.aestronglyMeasurable) (r1 x).1
    (L.continuous.comp_aestronglyMeasurable r2.1.aestronglyMeasurable) ?_
    ((integrableOn_exp_mul_rpow_neg_half hθ).const_mul _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    refine ((InnerProductSpace.toDual ℝ Plane).norm_map _).le.trans ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (norm_heat_conv_gradient_le ht hm hB x)
      (Real.exp_pos _).le).trans_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x _
    refine ((hasFDerivAt_heat_conv ht hm hB x).const_mul (Real.exp (-(θ * t)))).congr_fderiv ?_
    exact (map_smul L _ _).symm

theorem gradient_yukawa_conv (hθ : 0 < θ) (hm : AEStronglyMeasurable h volume)
    (hB : ∀ᵐ x, |h x| ≤ B) (x : Plane) :
    ∇ (fun x => ∫ y, yukawa θ (x - y) * h y) x = ∫ y, h y • ∇ (yukawa θ) (x - y) := by
  rw [gradient, (hasFDerivAt_yukawa_conv hθ hm hB x).fderiv, LinearIsometryEquiv.symm_apply_apply]

theorem contDiff_yukawa_conv (hθ : 0 < θ) (hm : AEStronglyMeasurable h volume)
    (hB : ∀ᵐ x, |h x| ≤ B) : ContDiff ℝ 1 (fun x => ∫ y, yukawa θ (x - y) * h y) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hasFDerivAt_yukawa_conv hθ hm hB x).differentiableAt, ?_⟩
  rw [funext fun x => (hasFDerivAt_yukawa_conv hθ hm hB x).fderiv]
  exact (InnerProductSpace.toDual ℝ Plane).continuous.comp
    (conv_bounded (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (fun k e => by simp [norm_smul, mul_comm]) (integrable_gradient_yukawa hθ) hm hB).1.continuous

theorem abs_yukawa_conv_le (hθ : 0 < θ) (hm : AEStronglyMeasurable h volume)
    (hB : ∀ᵐ x, |h x| ≤ B) (x : Plane) : |∫ y, yukawa θ (x - y) * h y| ≤ B / θ := by
  have := ((conv_bounded (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun k e => by simp) (integrable_yukawa hθ) hm hB).2 x).2
  simp_rw [Real.norm_of_nonneg (yukawa_nonneg θ _)] at this
  rwa [integral_yukawa hθ] at this

/-! ### The weak equation -/

/-- Integration by parts against a test function. -/
theorem integral_inner_gradient_test {v φ : Plane → ℝ} (hv : ContDiff ℝ 1 v)
    (hφ : IsTest univ φ) : ∫ x, ⟪∇ v x, ∇ φ x⟫ = -∫ x, v x * Δ φ x := by
  have hc := hφ.contDiff
  have cd (e : Plane) : ContDiff ℝ (⊤ : ℕ∞) fun y => fderiv ℝ φ y e :=
    (hc.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
  have cs (e : Plane) : HasCompactSupport fun y => fderiv ℝ φ y e := hφ.compact.fderiv_apply ℝ e
  have hv1 (e : Plane) : Continuous fun y => fderiv ℝ v y e :=
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have key (e : Plane) : Integrable (fun x => fderiv ℝ v x e * fderiv ℝ φ x e) ∧
      Integrable (fun x => v x * fderiv ℝ (fderiv ℝ φ) x e e) ∧
      ∫ x, fderiv ℝ v x e * fderiv ℝ φ x e = -∫ x, v x * fderiv ℝ (fderiv ℝ φ) x e e := by
    have i1 : Integrable (fun x => fderiv ℝ v x e * fderiv ℝ φ x e) :=
      ((hv1 e).mul (cd e).continuous).integrable_of_hasCompactSupport (cs e).mul_left
    have i2 : Integrable (fun x => v x * fderiv ℝ (fun y => fderiv ℝ φ y e) x e) :=
      (hv.continuous.mul (((cd e).continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport ((cs e).fderiv_apply ℝ e).mul_left
    have i3 : Integrable (fun x => v x * fderiv ℝ φ x e) :=
      (hv.continuous.mul (cd e).continuous).integrable_of_hasCompactSupport (cs e).mul_left
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
      (fun x _ => hv.differentiable one_ne_zero x) (fun x _ => (cd e).differentiable (by simp) x)
    simp_rw [fderiv_fderiv_apply hc] at i2 this
    exact ⟨i1, i2, by rw [this, neg_neg]⟩
  have e1 : ∀ x, ⟪∇ v x, ∇ φ x⟫ = ∑ i : Fin 2, fderiv ℝ v x (EuclideanSpace.single i 1) *
      fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    intro x
    simp only [PiLp.inner_apply, Spaces.gradient_apply]
    simp [mul_comm]
  simp only [e1, Basic.laplacian_eq_sum, Fin.sum_univ_two, mul_add]
  rw [integral_add (key _).1 (key _).1, integral_add (key _).2.1 (key _).2.1, (key _).2.2,
    (key _).2.2]
  ring

theorem integral_yukawa_conv_mul (hθ : 0 < θ) (hm : AEStronglyMeasurable h volume)
    (hB : ∀ᵐ x, |h x| ≤ B) {w : Plane → ℝ} (hw : Integrable w) :
    ∫ x, (∫ y, yukawa θ (x - y) * h y) * w x = ∫ y, h y * ∫ x, yukawa θ (y - x) * w x := by
  have hi : Integrable (fun p : Plane × Plane => (w p.2 * yukawa θ (p.1 - p.2)) * h p.1)
      (volume.prod volume) :=
    (Integrable.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hw
      (integrable_yukawa hθ)).mul_bdd hm.comp_fst (Measure.quasiMeasurePreserving_fst.ae hB)
  have := integral_integral_swap (f := fun y x => (w x * yukawa θ (y - x)) * h y) hi
  simp_rw [← integral_mul_const, ← integral_const_mul]
  refine (Eq.trans ?_ this.symm).trans ?_
  · refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
    dsimp only
    rw [← yukawa_neg, neg_sub]; ring
  · refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
    dsimp only
    ring

theorem yukawa_conv_weak (hθ : 0 < θ) (hm : AEStronglyMeasurable h volume)
    (hB : ∀ᵐ x, |h x| ≤ B) {φ : Plane → ℝ} (hφ : IsTest univ φ) :
    ∫ x, (θ * ((∫ y, yukawa θ (x - y) * h y) * φ x) +
      ⟪∇ (fun x => ∫ y, yukawa θ (x - y) * h y) x, ∇ φ x⟫) = ∫ x, h x * φ x := by
  have hv := contDiff_yukawa_conv hθ hm hB
  have cΔ := Basic.continuous_laplacian hφ.contDiff
  have sΔ : HasCompactSupport (Δ φ) := by
    have e : Δ φ = fun x => ∑ i : Fin 2, iteratedFDeriv ℝ 2 φ x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] :=
      funext (laplacian_eq_sum_iterated φ)
    refine (hφ.compact.iteratedFDeriv (𝕜 := ℝ) 2).mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    rw [e] at hx
    simp [h0] at hx
  have k := integral_yukawa_conv_mul hθ hm hB (w := fun x => θ * φ x - Δ φ x)
    (((hφ.continuous.integrable_of_hasCompactSupport hφ.compact).const_mul θ).sub
      (cΔ.integrable_of_hasCompactSupport sΔ))
  simp_rw [integral_yukawa_sub_mul_apply hθ hφ.bddSmooth] at k
  rw [← k]
  set v := fun x => ∫ y, yukawa θ (x - y) * h y with hvdef
  have i1 : Integrable fun x => θ * (v x * φ x) :=
    ((hv.continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      hφ.compact.mul_left).const_mul θ
  have i2 : Integrable fun x => v x * Δ φ x :=
    (hv.continuous.mul cΔ).integrable_of_hasCompactSupport sΔ.mul_left
  have i3 : Integrable fun x => ⟪∇ v x, ∇ φ x⟫ := by
    refine Continuous.integrable_of_hasCompactSupport (Continuous.inner
      ((InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hv.continuous_fderiv one_ne_zero))
      hφ.continuous_gradient) (hφ.hasCompactSupport_gradient.mono fun x hx => ?_)
    rw [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by rw [h0, inner_zero_right])
  calc _ = (∫ x, θ * (v x * φ x)) + ∫ x, ⟪∇ v x, ∇ φ x⟫ := integral_add i1 i3
    _ = (∫ x, θ * (v x * φ x)) - ∫ x, v x * Δ φ x := by
      rw [integral_inner_gradient_test hv hφ, sub_eq_add_neg]
    _ = ∫ x, v x * (θ * φ x - Δ φ x) := by
      rw [← integral_sub i1 i2]; congr 1; ext x; ring

end Kernels

theorem Bg.YukawaConv.proof : Bg.YukawaConv.Stmt := by
  intro θ hθ
  refine ⟨fun h v B hm hB hv => ?_, fun φ hφ x =>
    Kernels.integral_yukawa_sub_mul_apply hθ hφ.bddSmooth x⟩
  obtain rfl : v = fun x => ∫ y, yukawa θ (x - y) * h y := funext hv
  have hB0 : 0 ≤ B := by
    obtain ⟨y, hy⟩ := hB.exists
    exact (abs_nonneg _).trans hy
  refine ⟨Kernels.contDiff_yukawa_conv hθ hm hB, Kernels.abs_yukawa_conv_le hθ hm hB,
    Kernels.gradient_yukawa_conv hθ hm hB, fun x => ?_,
    fun φ hφ => Kernels.yukawa_conv_weak hθ hm hB hφ⟩
  rw [Kernels.gradient_yukawa_conv hθ hm hB]
  refine ((Kernels.conv_bounded (ContinuousLinearMap.lsmul ℝ ℝ).flip
    (fun k e => by simp [norm_smul, mul_comm]) (Kernels.integrable_gradient_yukawa hθ) hm
    hB).2 x).2.trans ?_
  exact mul_le_mul_of_nonneg_left (Kernels.integral_norm_gradient_yukawa_le hθ) hB0

end PlanarDrift
