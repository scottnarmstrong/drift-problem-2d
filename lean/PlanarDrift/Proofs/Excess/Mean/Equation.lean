module

public import PlanarDrift.Proofs.Excess.Mean.Regular
public import PlanarDrift.Proofs.Good.Exit.GaugeEquations
public import PlanarDrift.Proofs.Closing.Excess1
import PlanarDrift.Defs.FlowSpace
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! `Excess.PhiEquation`, (12.23), §12.4: `∇·(𝐚∇Φ) = ξ/r² + 𝐞·p + ∇·(ξ𝐞)`.

First `𝓛Φ = -ξ/r²` weakly in the plane, then (3.2) for weak solutions (`Good.GaugePrimal`) and
`ρ = 1 + r²∇·𝐞`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace ExcMean

/-! ### General facts -/

lemma inner_gradient' (f : Plane → ℝ) (x v : Plane) : ⟪∇ f x, v⟫ = fderiv ℝ f x v :=
  InnerProductSpace.toDual_symm_apply

lemma memLp_square_of_continuous {E : Type*} [NormedAddCommGroup E] {f : Plane → E}
    (hf : Continuous f) (q : ℝ≥0∞) (z : Plane) (l : ℝ) :
    MemLp f q (volume.restrict (openSquare z l)) := by
  have := Spaces.isFiniteMeasure_openSquare z l
  obtain ⟨M, hM⟩ := (Spaces.isBounded_openSquare z l).isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_mem (Spaces.isOpen_openSquare z l).measurableSet).mono fun x hx =>
      hM x (subset_closure hx))

/-- A function of class `C¹` with compact support in a square is in `H¹₀` of the square. -/
lemma isH10_of_contDiff {f : Plane → ℝ} (h : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {z : Plane} {l : ℝ} (hs : tsupport f ⊆ openSquare z l) : IsH10 (openSquare z l) f (∇ f) :=
  Bg.H10OfCompact.proof _ (tsupport f) (Spaces.isOpen_openSquare z l) hc hs f (∇ f)
    (LocalSpace.isH1_of_contDiff h z l) fun _ hx => image_eq_zero_of_notMem_tsupport hx

/-- The integral of a derivative of a function of class `C¹` with compact support is zero. -/
lemma integral_fderiv_c1 {f : Plane → ℝ} (h : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : Plane) : ∫ x, fderiv ℝ f x v = 0 := by
  have h1 : Integrable (fun x => fderiv ℝ f x v) :=
    ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Plane => (1 : ℝ)) (g := f) (v := v) (by simp) (by simpa using h1)
    (by simpa using h.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => h.differentiable one_ne_zero x)
  simpa using h2

/-! ### The equation of `Φ` -/

variable {η r : ℝ}

/-- `𝓛(Φ - p·x₀) = -ξ/r²` weakly in the plane. -/
lemma phi_weak (hP : Resolvent.Poly.Stmt) (hL : Resolvent.Law.Stmt)
    (hS : Resolvent.Solves.Stmt) (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (p : Plane) (φ : Plane → ℝ)
    (hφ : IsTest univ φ) :
    ∫ x, (⟪positionGrad η b r p x, ∇ φ x⟫ + (η * ⟪b x, positionGrad η b r p x⟫) * φ x) =
      ∫ x, -(meanShift η b r p x / r ^ 2) * φ x := by
  obtain ⟨K, -, hK⟩ := dot_solves hS hη hr
  obtain ⟨hc1, hbd, heq⟩ := hK b p
  set u := resolventMean η b r (dotDrift p b) with hu
  have hgu : Continuous (∇ u) := Basic.continuous_gradient hc1
  have hb := Drift.measurable_coe b
  have hmd : AEStronglyMeasurable (fun x => ⟪b x, ∇ u x⟫) volume :=
    (Measurable.inner (𝕜 := ℝ) hb hgu.measurable).aestronglyMeasurable
  have hdot : AEStronglyMeasurable (fun x => ⟪b x, p⟫) volume :=
    (Measurable.inner (𝕜 := ℝ) hb measurable_const).aestronglyMeasurable
  have hφc : Continuous φ := hφ.contDiff.continuous
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.compact
  have hgφ : Continuous (∇ φ) := hφ.continuous_gradient
  have hgφs : HasCompactSupport (∇ φ) := hφ.hasCompactSupport_gradient
  have i1 : Integrable (fun x => ⟪p, ∇ φ x⟫) :=
    (hgφ.integrable_of_hasCompactSupport hgφs).const_inner p
  have i2 : Integrable (fun x => ⟪∇ u x, ∇ φ x⟫) := by
    refine ((hgu.inner hgφ).integrable_of_hasCompactSupport ?_)
    exact hgφs.mono fun x hx h0 => hx (by simp [h0])
  have i3 : Integrable (fun x => ⟪b x, p⟫ * φ x) := by
    refine hφi.bdd_mul (c := ‖p‖) hdot (ae_of_all _ fun x => ?_)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Drift.norm_value_le b x))
  have i4 : Integrable (fun x => ⟪b x, ∇ u x⟫ * φ x) := by
    refine hφi.bdd_mul (c := K * ‖p‖) hmd (ae_of_all _ fun x => ?_)
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (Drift.norm_value_le b x)).trans (hbd x).2)
  have i5 : Integrable (fun x => u x * φ x) :=
    hφi.bdd_mul (c := K * ‖p‖) hc1.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (hbd x).1)
  -- the equation of `u`
  have hu_eq := heq φ hφ
  simp only [Measure.restrict_univ] at hu_eq
  have e1 : ∫ x, (⟪∇ u x, ∇ φ x⟫ + (η * ⟪b x, ∇ u x⟫ + (r ^ 2)⁻¹ * u x) * φ x) =
      (∫ x, ⟪∇ u x, ∇ φ x⟫) + (η * ∫ x, ⟪b x, ∇ u x⟫ * φ x) +
        (r ^ 2)⁻¹ * ∫ x, u x * φ x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i2 (i4.const_mul η),
      ← integral_add (f := fun x => ⟪∇ u x, ∇ φ x⟫ + η * (⟪b x, ∇ u x⟫ * φ x))
        (i2.add (i4.const_mul η)) (i5.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have e2 : ∫ x, (r ^ 2)⁻¹ * dotDrift p b x * φ x = (r ^ 2)⁻¹ * ∫ x, ⟪b x, p⟫ * φ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [dotDrift_apply, real_inner_comm p, mul_assoc]
  rw [e1, e2] at hu_eq
  have e0 : ∫ x, ⟪p, ∇ φ x⟫ = 0 := by
    have : ∀ x, ⟪p, ∇ φ x⟫ = fderiv ℝ φ x p := fun x => by
      rw [real_inner_comm, inner_gradient']
    simp only [this]
    exact IsTest.integral_fderiv_apply hφ p
  have hG : ∀ x, positionGrad η b r p x = p + (-(r ^ 2 * η)) • ∇ u x := fun x => by
    rw [positionGrad, gradient_meanShift_eq hP hL hS hη hr]
  have e3 : ∫ x, (⟪positionGrad η b r p x, ∇ φ x⟫ +
        (η * ⟪b x, positionGrad η b r p x⟫) * φ x) =
      (∫ x, ⟪p, ∇ φ x⟫) + (-(r ^ 2 * η) * ∫ x, ⟪∇ u x, ∇ φ x⟫) +
        (η * ∫ x, ⟪b x, p⟫ * φ x) + (-(r ^ 2 * η) * η) * ∫ x, ⟪b x, ∇ u x⟫ * φ x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add i1 (i2.const_mul _),
      ← integral_add (f := fun x => ⟪p, ∇ φ x⟫ + -(r ^ 2 * η) * ⟪∇ u x, ∇ φ x⟫)
        (i1.add (i2.const_mul _)) (i3.const_mul _),
      ← integral_add (f := fun x => ⟪p, ∇ φ x⟫ + -(r ^ 2 * η) * ⟪∇ u x, ∇ φ x⟫ +
          η * (⟪b x, p⟫ * φ x))
        ((i1.add (i2.const_mul _)).add (i3.const_mul _)) (i4.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hG, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have e4 : ∫ x, -(meanShift η b r p x / r ^ 2) * φ x = η * ∫ x, u x * φ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [meanShift_eq hP hL hη hr, ← hu]
    field_simp
  rw [e3, e4, e0]
  have h2 : r ^ 2 ≠ 0 := by positivity
  have := congrArg (fun t => -(r ^ 2 * η) * t) hu_eq
  simp only [mul_add, ← mul_assoc] at this
  have c1 : -(r ^ 2 * η) * (r ^ 2)⁻¹ = -η := by field_simp
  rw [c1] at this
  linear_combination this

lemma hasFDerivAt_phi {ξ : Plane → ℝ} {x : Plane} (h : DifferentiableAt ℝ ξ x) (p : Plane) :
    HasFDerivAt (fun y => ⟪p, y⟫ + ξ y) (innerSL ℝ p + fderiv ℝ ξ x) x :=
  (innerSL ℝ p).hasFDerivAt.add h.hasFDerivAt

lemma gradient_phi {ξ : Plane → ℝ} {x : Plane} (h : DifferentiableAt ℝ ξ x) (p : Plane) :
    ∇ (fun y => ⟪p, y⟫ + ξ y) x = p + ∇ ξ x := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient', (hasFDerivAt_phi h p).fderiv, inner_add_left, inner_gradient']
  rfl

end ExcMean

open ExcMean

theorem Excess.PhiEquation.proof : Excess.PhiEquation.Stmt := by
  have hP : Resolvent.Poly.Stmt :=
    Resolvent.Poly.proof
  have hS : Resolvent.Solves.Stmt :=
    Resolvent.Solves.proof
  have hL : Resolvent.Law.Stmt :=
    Resolvent.Law.proof
  have hG : Good.GaugePrimal.Stmt :=
    Good.GaugePrimal.proof
  have hLG : Excess.LocalGauge.Stmt :=
    Excess.LocalGauge.proof
  intro η r b p hη hr z l hl φ hφ
  set U := openSquare z l with hU
  have hUo : IsOpen U := Spaces.isOpen_openSquare z l
  have hg := hLG η r b hη hr z l hl
  rw [← hU] at hg
  set ρ := density η b r
  set k := stream η b r
  set e := residual η b r
  set ξ := meanShift η b r p with hξ
  obtain ⟨K, -, hK⟩ := dot_solves hS hη.le hr
  have hξc : ContDiff ℝ 1 ξ := by
    have : ξ = fun y => -(r ^ 2 * η) * resolventMean η b r (dotDrift p b) y :=
      funext fun y => meanShift_eq hP hL hη.le hr b p y
    rw [this]
    exact contDiff_const.mul (hK b p).1
  have hξd : Differentiable ℝ ξ := hξc.differentiable one_ne_zero
  set Φ : Plane → ℝ := fun y => ⟪p, y⟫ + ξ y with hΦ
  have hΦc : ContDiff ℝ 1 Φ := (innerSL ℝ p).contDiff.add hξc
  have hGΦ : ∇ Φ = positionGrad η b r p :=
    funext fun x => gradient_phi (hξd x) p
  have hΦloc : IsH1Loc U Φ (positionGrad η b r p) := fun z' l' _ =>
    hGΦ ▸ LocalSpace.isH1_of_contDiff hΦc z' l'
  set f : Plane → ℝ := fun y => -(ξ y / r ^ 2) with hf
  have hfc : Continuous f := (hξc.continuous.div_const _).neg
  have hdrift : IsWeakDriftSol U η b 0 f Φ (positionGrad η b r p) := by
    intro ψ hψ
    have h1 := phi_weak hP hL hS hη.le hr b p ψ (IsTest.mono hψ (subset_univ _))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [IsTest.gradient_eq_zero_of_notMem hψ hx,
          IsTest.eq_zero_of_notMem hψ hx]
        simp,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [IsTest.eq_zero_of_notMem hψ hx, mul_zero]]
    simpa only [zero_mul, add_zero, hf] using h1
  have hgauged := (hG U η b ρ k e r hUo (Drift.measurable_coe b) (Drift.norm_value_le b) hr hg
    Φ f (positionGrad η b r p) hΦloc (memLp_square_of_continuous hfc 2 z l)).1 hdrift φ hφ
  rw [hgauged]
  -- integration by parts of `ξ φ 𝐞`
  have hφc : Continuous φ := hφ.contDiff.continuous
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by exact_mod_cast le_top)
  set F : Fin 2 → Plane → ℝ := fun i y => ξ y * φ y * e y i with hF
  have heU : ∀ x ∈ U, ContDiffAt ℝ 1 e x := fun x hx =>
    hg.contDiffOn.contDiffAt (hUo.mem_nhds hx)
  have hout : ∀ x ∉ U, ∀ i, F i =ᶠ[nhds x] fun _ => 0 := by
    intro x hx i
    have : x ∉ tsupport φ := fun h => hx (hφ.support h)
    refine (notMem_tsupport_iff_eventuallyEq.1 this).mono fun y hy => ?_
    simp [hF, hy]
  have hFc : ∀ i, ContDiff ℝ 1 (F i) := by
    intro i
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact (hξc.contDiffAt.mul hφ1.contDiffAt).mul
        ((contDiffAt_piLp 2).1 (heU x hx) i)
    · exact contDiffAt_const.congr_of_eventuallyEq (hout x hx i)
  have hFs : ∀ i, HasCompactSupport (F i) := fun i =>
    hφ.compact.mono fun x hx h0 => hx (by simp [hF, h0])
  have hFz : ∀ i, ∀ x ∉ U, fderiv ℝ (F i) x (EuclideanSpace.single i 1) = 0 := fun i x hx => by
    rw [(hout x hx i).fderiv_eq]; simp
  have hFi : ∀ i, Integrable (fun x => fderiv ℝ (F i) x (EuclideanSpace.single i 1))
      (volume.restrict U) := fun i =>
    ((((hFc i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hFs i).fderiv_apply ℝ _)).integrableOn
  have hFint : ∫ x in U, (∑ i : Fin 2, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0 := by
    rw [integral_finsetSum _ fun i _ => hFi i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hFz i)]
    exact integral_fderiv_c1 (hFc i) (hFs i) _
  have hUm : MeasurableSet U := hUo.measurableSet
  set A : Plane → ℝ := fun x => -(ξ x / r ^ 2 + ⟪e x, p⟫) * φ x - ⟪-(ξ x • e x), ∇ φ x⟫ with hA
  have hpt : ∀ x ∈ U, (ρ x * f x - ⟪e x, positionGrad η b r p x⟫) * φ x -
      ⟪(0 : Plane → Plane) x, ∇ φ x⟫ =
      A x - ∑ i : Fin 2, fderiv ℝ (F i) x (EuclideanSpace.single i 1) := by
    intro x hx
    have hed : DifferentiableAt ℝ e x := (heU x hx).differentiableAt one_ne_zero
    have hφd : DifferentiableAt ℝ φ x := hφ1.differentiable one_ne_zero x
    have hder : ∀ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1) =
        ξ x * φ x * fderiv ℝ e x (EuclideanSpace.single i 1) i +
          e x i * (ξ x * fderiv ℝ φ x (EuclideanSpace.single i 1) +
            φ x * fderiv ℝ ξ x (EuclideanSpace.single i 1)) := by
      intro i
      have h1 := ((hξd x).hasFDerivAt.mul hφd.hasFDerivAt).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hed.hasFDerivAt)
      have h2 : HasFDerivAt (F i) _ x := h1
      rw [h2.fderiv]
      simp
      ring
    have hdiv : ρ x - 1 = r ^ 2 * divergence e x := (hg.divergence_eq x hx).symm
    have hsum : ∀ (g : Plane → ℝ) (v : Plane),
        v 0 * fderiv ℝ g x (EuclideanSpace.single 0 1) +
          v 1 * fderiv ℝ g x (EuclideanSpace.single 1 1) = fderiv ℝ g x v := by
      intro g v
      have : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp
      conv_rhs => rw [this]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hρ : ρ x = 1 + r ^ 2 * divergence e x := by linarith
    have he1 : ⟪e x, ∇ ξ x⟫ = fderiv ℝ ξ x (e x) := by
      rw [real_inner_comm, inner_gradient']
    have he2 : ⟪e x, ∇ φ x⟫ = fderiv ℝ φ x (e x) := by
      rw [real_inner_comm, inner_gradient']
    have hs : ∑ i : Fin 2, fderiv ℝ (F i) x (EuclideanSpace.single i 1) =
        ξ x * φ x * divergence e x + ξ x * ⟪e x, ∇ φ x⟫ + φ x * ⟪e x, ∇ ξ x⟫ := by
      rw [Fin.sum_univ_two, hder 0, hder 1, he1, he2, ← hsum ξ (e x), ← hsum φ (e x), divergence]
      ring
    have hpg : positionGrad η b r p x = p + ∇ ξ x := rfl
    rw [hs, hA, hpg]
    simp only [Pi.zero_apply, inner_zero_left, sub_zero, inner_add_right, inner_neg_left,
      real_inner_smul_left, hf, hρ]
    have h2 : r ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hAi : Integrable A (volume.restrict U) := by
    have hecont : ContinuousOn e U := hg.contDiffOn.continuousOn
    have hAc : Continuous A := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases hx : x ∈ U
      · have hex : ContinuousAt e x := hecont.continuousAt (hUo.mem_nhds hx)
        have hgφ : Continuous (∇ φ) := hφ.continuous_gradient
        have hξx := hξc.continuous.continuousAt (x := x)
        exact ((((hξx.div_const _).add (hex.inner continuousAt_const)).neg).mul
          hφc.continuousAt).sub (((hξx.smul hex).neg).inner hgφ.continuousAt)
      · have : x ∉ tsupport φ := fun h => hx (hφ.support h)
        have h0 : A =ᶠ[nhds x] fun _ => 0 := by
          have h1 : ∀ᶠ y in nhds x, y ∈ (tsupport φ)ᶜ :=
            (isClosed_tsupport φ).isOpen_compl.mem_nhds this
          refine h1.mono fun y hy => ?_
          simp [hA, image_eq_zero_of_notMem_tsupport hy, fderiv_of_notMem_tsupport ℝ hy]
        exact continuousAt_const.congr h0.symm
    refine (hAc.integrable_of_hasCompactSupport ?_).integrableOn
    refine HasCompactSupport.intro hφ.compact fun x hx => ?_
    simp [hA, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  rw [setIntegral_congr_fun hUm hpt,
    integral_sub hAi (integrable_finsetSum _ fun i _ => hFi i), hFint, sub_zero]

end PlanarDrift
