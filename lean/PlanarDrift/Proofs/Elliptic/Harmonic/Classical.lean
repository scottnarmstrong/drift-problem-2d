module

public import PlanarDrift.Proofs.Bg.Harmonic.Interior
public import PlanarDrift.Proofs.Excess.Contraction.Interior

/-! Classical and weak solutions of `-σ Δh = c₃ h` in an open set, for Proposition 6.9, §6.5: a
solution in `H¹` has a smooth version with the classical gradient, and a classical solution
satisfies the weak equation. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.HarmonicSq

open Spaces

variable {U : Set Plane}

/-- Integration by parts against a test function, for a function of class `C¹` in `U` only. -/
theorem integral_mul_partial (hU : IsOpen U) {f φ : Plane → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hφ : IsTest U φ) (i : Fin 2) :
    ∫ x in U, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      -∫ x in U, fderiv ℝ f x (EuclideanSpace.single i 1) * φ x := by
  set v : Plane := EuclideanSpace.single i 1
  have hs1 : ∀ x ∉ U, f x * fderiv ℝ φ x v = 0 := fun x hx => by
    rw [hφ.fderiv_eq_zero_of_notMem hx]; simp
  have hs2 : ∀ x ∉ U, fderiv ℝ f x v * φ x = 0 := fun x hx => by
    rw [hφ.eq_zero_of_notMem hx, mul_zero]
  have key : ∀ a b : Plane → ℝ, ContinuousOn a U → Continuous b → tsupport b ⊆ tsupport φ →
      Integrable (fun x => a x * b x) := fun a b ha hb hs => by
    have hsub : tsupport (fun x => a x * b x) ⊆ tsupport b :=
      closure_mono (Function.support_mul_subset_right a b)
    refine Continuous.integrable_of_hasCompactSupport ?_
      (hφ.compact.of_isClosed_subset (isClosed_tsupport _) (hsub.trans hs))
    exact (ha.mul hb.continuousOn).continuous_of_tsupport_subset hU
      ((hsub.trans hs).trans hφ.support)
  have hd : ContinuousOn (fun x => fderiv ℝ f x v) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hs2]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (key _ _ hd hφ.continuous Subset.rfl)
    (key _ _ hf.continuousOn (hφ.continuous_fderiv_apply v) (tsupport_fderiv_apply_subset ℝ v))
    (key _ _ hf.continuousOn hφ.continuous Subset.rfl)
    (fun x hx => (hf.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hφ.support hx)))
    fun x _ => hφ.differentiable x

lemma laplacian_eq_partial (hU : IsOpen U) {h : Plane → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
    {x : Plane} (hx : x ∈ U) :
    Δ h x = ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ h) U := hh.fderiv_of_isOpen hU (by norm_cast)
  have d : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (h1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply,
    fderiv_clm_apply d (differentiableAt_const _)]
  simp

/-- A classical solution of `-σ Δh = c₃ h` which is in `H¹` satisfies the weak equation. -/
theorem weak_of_classical (hU : IsOpen U) {h : Plane → ℝ} {σ c₃ : ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U) (heq : ∀ x ∈ U, -(σ * Δ h x) = c₃ * h x)
    (hH : MemLp (∇ h) 2 (volume.restrict U)) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    σ * ∫ x in U, ⟪∇ h x, ∇ φ x⟫ = c₃ * ∫ x in U, h x * φ x := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ h) U := hh.fderiv_of_isOpen hU (by norm_cast)
  have hp : ∀ i : Fin 2, ContDiffOn ℝ 1
      (fun y => fderiv ℝ h y (EuclideanSpace.single i 1)) U := fun i =>
    h1.clm_apply contDiffOn_const
  have e := fun i => integral_mul_partial hU (hp i) hφ i
  have i1 : ∀ i : Fin 2, Integrable (fun x => fderiv ℝ h x (EuclideanSpace.single i 1) *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict U) := fun i => by
    simp only [← gradient_apply]
    exact (memLp_apply hH i).integrable_mul
      (memLp_apply (hφ.memLp_gradient 2 (volume.restrict U)) i)
  have i2 : ∀ i : Fin 2, IntegrableOn (fun x => fderiv ℝ
      (fun y => fderiv ℝ h y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) * φ x)
      U := fun i => by
    have hc : ContinuousOn (fun x => fderiv ℝ
        (fun y => fderiv ℝ h y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) U :=
      ((hp i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    have hsub := closure_mono (Function.support_mul_subset_right (fun x => fderiv ℝ
        (fun y => fderiv ℝ h y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) φ)
    exact (Continuous.integrable_of_hasCompactSupport
      ((hc.mul hφ.continuous.continuousOn).continuous_of_tsupport_subset hU
        (hsub.trans hφ.support))
      (hφ.compact.of_isClosed_subset (isClosed_tsupport _) hsub)).integrableOn
  have e1 : ∫ x in U, ⟪∇ h x, ∇ φ x⟫ = -∫ x in U, Δ h x * φ x := by
    have e2 : ∫ x in U, Δ h x * φ x = ∫ x in U, (fderiv ℝ
        (fun y => fderiv ℝ h y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) * φ x +
        fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 1 1) * φ x) :=
      setIntegral_congr_fun hU.measurableSet fun x hx => by
        simp only [laplacian_eq_partial hU hh hx, Fin.sum_univ_two, add_mul]
    rw [e2, integral_add (i2 0) (i2 1)]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      gradient_apply, mul_comm (fderiv ℝ φ _ _) _]
    rw [integral_add (i1 0) (i1 1), e 0, e 1]
    ring
  have e3 : ∫ x in U, -(σ * Δ h x) * φ x = ∫ x in U, c₃ * h x * φ x :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by simp only [heq x hx]
  rw [e1]
  simp only [neg_mul, mul_assoc, integral_neg, integral_const_mul] at e3
  linarith

/-- The weak equation in `H¹` implies the one in the sense of distributions. -/
theorem integral_distribution {u : Plane → ℝ} {p : Plane → Plane} {σ c₃ : ℝ}
    (hσ : 0 < σ) (hu : IsH1 U u p) (hs : ∀ φ, IsTest U φ →
      σ * ∫ x in U, ⟪p x, ∇ φ x⟫ = c₃ * ∫ x in U, u x * φ x) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∫ x in U, u x * (Δ φ x - -c₃ / σ * φ x) = 0 := by
  have hi : ∀ i : Fin 2, Integrable (fun x => p x i *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict U) := fun i =>
    (memLp_apply hu.gradMemLp i).integrable_mul (hφ.memLp_fderiv_apply _ 2 _)
  have hj : ∀ i : Fin 2, Integrable (fun x => u x *
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1))
      (volume.restrict U) := fun i =>
    hu.memLp.integrable_mul ((Contraction.isTest_partial hφ i).memLp_fderiv_apply _ 2 _)
  have hk : Integrable (fun x => u x * φ x) (volume.restrict U) :=
    hu.memLp.integrable_mul (hφ.memLp 2 _)
  have e1 : ∫ x in U, u x * Δ φ x = -∫ x in U, ⟪p x, ∇ φ x⟫ := by
    simp only [Contraction.laplacian_eq_partial hφ, Fin.sum_univ_two, mul_add,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradient_apply,
      mul_comm (fderiv ℝ φ _ _) _]
    rw [integral_add (hj 0) (hj 1), integral_add (hi 0) (hi 1),
      hu.weakGrad _ (Contraction.isTest_partial hφ 0) 0,
      hu.weakGrad _ (Contraction.isTest_partial hφ 1) 1]
    ring
  have hl : Integrable (fun x => u x * Δ φ x) (volume.restrict U) := by
    simp only [Contraction.laplacian_eq_partial hφ, Fin.sum_univ_two, mul_add]
    exact (hj 0).add (hj 1)
  have e2 : ∀ x, u x * (Δ φ x - -c₃ / σ * φ x) = u x * Δ φ x - -c₃ / σ * (u x * φ x) :=
    fun x => by ring
  simp only [e2]
  rw [integral_sub hl (hk.const_mul _), integral_const_mul, e1]
  have := hs φ hφ
  field_simp
  linarith

/-- A solution of `-σ Δu = c₃ u` in `H¹` has a smooth version, which solves the equation in the
classical sense and whose classical gradient is the weak one. -/
theorem exists_classical (hU : IsOpen U) {u : Plane → ℝ} {p : Plane → Plane} {σ c₃ : ℝ}
    (hσ : 0 < σ) (hu : IsH1 U u p) (hs : ∀ φ, IsTest U φ →
      σ * ∫ x in U, ⟪p x, ∇ φ x⟫ = c₃ * ∫ x in U, u x * φ x) :
    ∃ h : Plane → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) h U ∧ (∀ x ∈ U, -(σ * Δ h x) = c₃ * h x) ∧
      h =ᵐ[volume.restrict U] u ∧ ∇ h =ᵐ[volume.restrict U] p ∧ IsH1 U h (∇ h) := by
  obtain ⟨C, HC⟩ := Bg.InteriorDerivatives.proof 0
  obtain ⟨h, hh, hhu, heq, -⟩ := HC U (-c₃ / σ) u hU hu.memLp fun φ hφ =>
    integral_distribution hσ hu hs hφ
  have hg : ∇ h =ᵐ[volume.restrict U] p := by
    have hc : ∀ i : Fin 2, ContinuousOn (fun x => fderiv ℝ h x (EuclideanSpace.single i 1)) U :=
      fun i => (hh.continuousOn_fderiv_of_isOpen hU (by norm_cast)).clm_apply continuousOn_const
    have key : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict U, ∇ h x i = p x i := fun i => by
      have hp : MemLp (fun x => p x i) 2 (volume.restrict U) := memLp_apply hu.gradMemLp i
      have l1 : LocallyIntegrableOn (fun x => fderiv ℝ h x (EuclideanSpace.single i 1)) U :=
        (hc i).locallyIntegrableOn hU.measurableSet
      have l2 : LocallyIntegrableOn (fun x => p x i) U := by
        rw [locallyIntegrableOn_iff hU.isLocallyClosed]
        intro K hKU hK
        have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
        exact (hp.mono_measure (Measure.restrict_mono hKU le_rfl)).integrable one_le_two
      have h0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (l1.sub l2)
        fun φ hφ hφc hφs => by
          have ht : IsTest U φ := ⟨hφ, hφc, hφs⟩
          have a1 := integral_mul_partial hU (hh.of_le (by norm_cast)) ht i
          have a2 := hu.weakGrad φ ht i
          have a3 : ∫ x in U, h x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
              ∫ x in U, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
            integral_congr_ae (hhu.mono fun x hx => by simp only [hx])
          have b2 : Integrable (fun x => p x i * φ x) (volume.restrict U) :=
            hp.integrable_mul (ht.memLp 2 _)
          have hsub := closure_mono (Function.support_mul_subset_right
            (fun x => fderiv ℝ h x (EuclideanSpace.single i 1)) φ)
          have b1 : IntegrableOn (fun x => fderiv ℝ h x (EuclideanSpace.single i 1) * φ x) U :=
            (Continuous.integrable_of_hasCompactSupport
              (((hc i).mul ht.continuous.continuousOn).continuous_of_tsupport_subset hU
                (hsub.trans hφs))
              (hφc.of_isClosed_subset (isClosed_tsupport _) hsub)).integrableOn
          have hz : ∀ x ∉ U, φ x • (fderiv ℝ h x (EuclideanSpace.single i 1) - p x i) = 0 :=
            fun x hx => by rw [ht.eq_zero_of_notMem hx, zero_smul]
          change ∫ x, φ x • (fderiv ℝ h x (EuclideanSpace.single i 1) - p x i) = 0
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
          have e : ∀ x, φ x • (fderiv ℝ h x (EuclideanSpace.single i 1) - p x i) =
              fderiv ℝ h x (EuclideanSpace.single i 1) * φ x - p x i * φ x := fun x => by
            rw [smul_eq_mul]; ring
          simp only [e]
          rw [integral_sub b1 b2]
          linarith
      refine (ae_restrict_iff' hU.measurableSet).2 (h0.mono fun x hx hxU => ?_)
      have := hx hxU
      simp only [Pi.sub_apply] at this
      rw [gradient_apply]
      linarith
    filter_upwards [key 0, key 1] with x h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  refine ⟨h, hh, fun x hx => ?_, hhu, hg, hu.congr_ae hhu.symm hg.symm⟩
  rw [heq x hx]
  field_simp

end PlanarDrift.HarmonicSq
