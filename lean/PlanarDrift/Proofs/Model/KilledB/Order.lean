module

public import PlanarDrift.Statements.Model.Killed
import PlanarDrift.Proofs.Bg.Spaces.Product
import PlanarDrift.Proofs.Bg.SpacesNew.ContDiff
import PlanarDrift.Proofs.Model.KilledB.Basic
import PlanarDrift.Proofs.Model.KilledB.Calc

/-! Target `Killed.Order` (`u.model.killed.order`, §7.1, §9.1, §11.4): the order
of the resolvents in open sets and the probability of leaving a set.

For the plane both functions `P_r f` solve the same equation. The mass of `P_r^U` is positive in `U`
by the formula `φ = (θ+𝓛)⁻¹(θ+𝓛)φ` for a test function `φ` with `φ(x) = 1`. It is less than one in
a bounded set by the same formula in the plane, for a function which is `e^{a y₁}` in `U`; there
`(θ+𝓛)e^{a y₁} ≤ 0` if `a` is large. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

namespace KilledB

variable {U V : Set Plane} {η r : ℝ} {b : Plane → Plane}

theorem killedMean_eq (U : Set Plane) (η : ℝ) (b : Plane → Plane) (r : ℝ) (f : Plane → ℝ)
    (x : Plane) : killedMean U η b r f x = (r ^ 2)⁻¹ * killedSol U η b (r ^ 2)⁻¹ f x := by
  rw [killedMean, killedLaw, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, killedSol]

theorem isFiniteMeasure_killedLaw (hL : Resolvent.Law.Stmt) (hr : 0 < r) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (U : Set Plane) (x : Plane) :
    IsFiniteMeasure (killedLaw U η b r x) := by
  have := isProbabilityMeasure_resolventLaw (η := η) hL hr hb hb1 x
  exact isFiniteMeasure_of_le _ (killedLaw_le_resolventLaw U r x)

theorem killedLaw_real_le_one (hL : Resolvent.Law.Stmt) (hr : 0 < r) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (U : Set Plane) (x : Plane) (s : Set Plane) :
    (killedLaw U η b r x).real s ≤ 1 := by
  have := isProbabilityMeasure_resolventLaw (η := η) hL hr hb hb1 x
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (killedLaw_le_resolventLaw U r x s)).trans
    measureReal_le_one

theorem killedLaw_absolutelyContinuous (U : Set Plane) (η : ℝ) (b : Plane → Plane) (r : ℝ)
    (x : Plane) : killedLaw U η b r x ≪ volume :=
  Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

/-- A function of class `C¹` is in `H¹_loc` of the plane. -/
theorem isH1Loc_of_contDiff {u : Plane → ℝ} (hu : ContDiff ℝ 1 u) : IsH1Loc univ u (∇ u) := by
  intro z l _
  have hf := Spaces.isFiniteMeasure_openSquare z l
  have hg : Continuous (∇ u) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hu.continuous_fderiv (by simp))
  have key : ∀ {E : Type} [NormedAddCommGroup E] (F : Plane → E), Continuous F →
      AEStronglyMeasurable F (volume.restrict (openSquare z l)) →
      MemLp F 2 (volume.restrict (openSquare z l)) := fun F hF hFm => by
    have hcp := (Spaces.isBounded_openSquare z l).isCompact_closure
    obtain ⟨C, hC⟩ := hcp.exists_bound_of_continuousOn hF.continuousOn
    exact MemLp.of_bound hFm C ((ae_restrict_mem
      (Spaces.isOpen_openSquare z l).measurableSet).mono fun x hx => hC x (subset_closure hx))
  exact Bg.H1OfContDiff.proof _ (Spaces.isOpen_openSquare z l) u hu.contDiffOn
    (key u hu.continuous hu.continuous.aestronglyMeasurable)
    (key _ hg hg.aestronglyMeasurable)

/-- For the plane one finds the resolvent in the plane. -/
theorem killedLaw_univ (hK : Killed.Solves.Stmt) (hL : Resolvent.Law.Stmt)
    (hS : Resolvent.Solves.Stmt) (hU : Resolvent.Unique.Stmt) (hr : 0 < r) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (x : Plane) : killedLaw univ η b r x = resolventLaw η b r x := by
  refine measure_ext_bounded fun s hs hsb => ?_
  have hf1 := fun x => isFiniteMeasure_killedLaw (η := η) hL hr hb hb1 univ x
  have hf2 := fun x => isProbabilityMeasure_resolventLaw (η := η) hL hr hb hb1 x
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (killedLaw univ η b r x).real s = (resolventLaw η b r x).real s
  set f : Plane → ℝ := s.indicator 1 with hf
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  obtain ⟨-, -, hc, p, hp, he, -⟩ := hK univ η (r ^ 2)⁻¹ b isOpen_univ (Or.inl hθ) hb hb1 f
    (memLp_indicator_one hs hsb _)
  obtain ⟨η', b', h0, h1, h2, h3, h4, h5⟩ := exists_nonneg η hb hb1
  obtain ⟨C, c, hc0, H⟩ := hS (η' * r)
  obtain ⟨-, k1, -, k2⟩ := H η' r b' h0 hr le_rfl h2 h3 f 0 1
    (measurable_one.indicator hs).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [one_mul]
      refine le_trans ?_ (Real.one_le_exp (by positivity))
      by_cases hy : y ∈ s <;> simp [hf, hy])
  obtain ⟨c', hc', H'⟩ := hU (η' * r)
  have e1 : ∀ y, killedMean univ η b r f y = (killedLaw univ η b r y).real s := fun y =>
    integral_indicator_one hs
  have e2 : ∀ y, resolventMean η' b' r f y = (resolventLaw η b r y).real s := fun y => by
    rw [h4]; exact integral_indicator_one hs
  have hw : IsWeakDriftSol univ η b (r ^ 2)⁻¹ (fun x => (r ^ 2)⁻¹ * f x)
      (resolventMean η' b' r f) (∇ (resolventMean η' b' r f)) := fun φ hφ => by
    simpa only [h5] using k2 φ hφ
  have hv := weakSol_const_mul (r ^ 2)⁻¹ he
  simp only [← killedMean_eq] at hv
  have hv1 := isH1Loc_const_mul (isH1Loc_of_isH1 hp.toIsH1) (r ^ 2)⁻¹
  simp only [← killedMean_eq] at hv1
  have hd := weakSol_sub isOpen_univ hb hb1 hv1 (isH1Loc_of_contDiff k1) hv hw
  have hz := H' η' r b' h0 hr le_rfl h2 h3 _ _ 0 1 (isH1Loc_sub hv1 (isH1Loc_of_contDiff k1))
    (Eventually.of_forall fun y => by
      rw [one_mul, e1, e2]
      refine le_trans ?_ (Real.one_le_exp (by positivity))
      have a1 := killedLaw_real_le_one (η := η) hL hr hb hb1 univ y s
      have a2 : (resolventLaw η b r y).real s ≤ 1 := measureReal_le_one
      have a3 : 0 ≤ (killedLaw univ η b r y).real s := measureReal_nonneg
      have a4 : 0 ≤ (resolventLaw η b r y).real s := measureReal_nonneg
      rw [abs_le]
      constructor <;> linarith)
    (Or.inl fun φ hφ => by simpa only [h5] using hd φ hφ)
  have hcont : Continuous (killedMean univ η b r f) := by
    rw [funext (killedMean_eq univ η b r f)]
    exact continuous_const.mul (continuousOn_univ.1 hc)
  have h := congrFun ((hcont.sub k1.continuous).ae_eq_iff_eq volume continuous_const |>.1 hz) x
  rw [← e1, ← e2]
  exact sub_eq_zero.1 h

/-- The kernel in `U` does not charge the complement of `U`, from any starting point. -/
theorem killedGreen_compl (hK : Killed.Solves.Stmt) (hU : IsOpen U) {θ : ℝ}
    (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (x : Plane) : killedGreen U η b θ x Uᶜ = 0 := by
  rw [← Measure.restrict_eq_zero]
  refine measure_ext_bounded fun s hs hsb => ?_
  have hs' := hs.inter hU.measurableSet.compl
  have hsb' : Bornology.IsBounded (s ∩ Uᶜ) := hsb.subset inter_subset_left
  rw [Measure.restrict_apply hs, Measure.coe_zero, Pi.zero_apply]
  refine ((ENNReal.toReal_eq_zero_iff _).1 ?_).resolve_right
    (killedGreen_ne_top hK hU hθ hb hb1 hs' hsb' x)
  refine (killedSol_indicator (U := U) (η := η) (θ := θ) (b := b) hs' x).symm.trans ?_
  obtain ⟨-, h0, hc, p, -, -, hu⟩ := hK U η θ b hU hθ hb hb1 _ (memLp_indicator_one hs' hsb' U)
  by_cases hx : x ∈ U
  · refine (Measure.eqOn_open_of_ae_eq (hu 0 0 IsH10.zero fun φ hφ => ?_) hU
      continuousOn_const hc hx).symm
    simp only [Pi.zero_apply, inner_zero_left, inner_zero_right, mul_zero, zero_mul, add_zero,
      integral_zero]
    refine (setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_).symm
    rw [indicator_of_notMem fun h => h.2 hy, zero_mul]
  · exact h0 x hx

theorem exitProb_le_one (U : Set Plane) (η : ℝ) (b : Plane → Plane) (r : ℝ) (x : Plane) :
    exitProb U η b r x ≤ 1 :=
  sub_le_self _ measureReal_nonneg

theorem exitProb_of_notMem (hK : Killed.Solves.Stmt) (hU : IsOpen U) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {x : Plane} (hx : x ∉ U) :
    exitProb U η b r x = 1 := by
  have h : killedGreen U η b (r ^ 2)⁻¹ x = 0 := measure_ext_bounded fun s hs hsb => by
    have hθ : 0 < (r ^ 2)⁻¹ ∨ (0 ≤ (r ^ 2)⁻¹ ∧ Bornology.IsBounded U) := Or.inl (by positivity)
    have h1 := (hK U η _ b hU hθ hb hb1 _ (memLp_indicator_one hs hsb U)).2.1 x hx
    rw [killedSol_indicator hs] at h1
    exact ((ENNReal.toReal_eq_zero_iff _).1 h1).resolve_right
      (killedGreen_ne_top hK hU hθ hb hb1 hs hsb x)
  simp [exitProb, killedLaw, h]

theorem exitProb_lt_one (hK : Killed.Solves.Stmt) (hL : Resolvent.Law.Stmt) (hU : IsOpen U)
    (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {x : Plane} (hx : x ∈ U) :
    exitProb U η b r x < 1 := by
  have := isFiniteMeasure_killedLaw (η := η) hL hr hb hb1 U x
  obtain ⟨φ, hφ, h1⟩ := Spaces.exists_isTest_one_nhds (isCompact_singleton (x := x)) hU
    (singleton_subset_iff.2 hx)
  have h2 := killedSol_test (η := η) (θ := (r ^ 2)⁻¹) hK hU (Or.inl (by positivity)) hb hb1 hφ x
  rw [(h1 x rfl).self_of_nhds] at h2
  refine sub_lt_self _ (measureReal_nonneg.lt_of_ne' fun h => ?_)
  have h3 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  have h4 := killedMean_eq U η b r (fun y => (r ^ 2)⁻¹ * φ y - generator η b φ y) x
  rw [killedMean, Measure.measure_univ_eq_zero.1 h3, integral_zero_measure, h2, mul_one] at h4
  exact (inv_pos.2 (pow_pos hr 2)).ne h4

/-- `(θ+𝓛)e^{a y₁} ≤ 0` for large `a`, for a function which is `e^{a y₁}` near `y`. -/
private theorem dynkin_exp_nonpos {θ a : ℝ} (hθ : 0 < θ) (ha : a = |η| + θ + 1)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {φ : Plane → ℝ} {y : Plane}
    (h : φ =ᶠ[𝓝 y] fun y => Real.exp (a * y 0)) : θ * φ y - generator η b φ y ≤ 0 := by
  have hl : ContDiff ℝ (⊤ : ℕ∞) fun y : Plane => a * y 0 :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hd : ∀ y v : Plane, fderiv ℝ (fun y : Plane => a * y 0) y v = a * v 0 := fun y v => by
    have h1 : HasFDerivAt (fun y : Plane => a * y 0)
      (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)).const_mul a
    rw [h1.fderiv]; simp
  have hg : ∇ (fun y : Plane => a * y 0) y = EuclideanSpace.single 0 a := by
    ext i
    rw [Spaces.gradient_apply, hd]
    fin_cases i <;> simp
  have hL : Δ (fun y : Plane => a * y 0) y = 0 := by
    rw [laplacian_eq_sum_test hl]
    simp [hd]
  have e1 : ∇ φ y = Real.exp (a * y 0) • EuclideanSpace.single 0 a := by
    rw [h.gradient_eq, gradient_comp Real.contDiff_exp hl, hg, Real.deriv_exp]
  have e2 : Δ φ y = Real.exp (a * y 0) * a ^ 2 := by
    rw [(InnerProductSpace.laplacian_congr_nhds h).self_of_nhds,
      laplacian_comp Real.contDiff_exp hl, hg, hL, Real.deriv_exp, Real.deriv_exp]
    simp
  have hb0 : |η * b y 0| ≤ |η| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((PiLp.norm_apply_le (b y) 0).trans (hb1 y))
  rw [generator, e1, e2, h.self_of_nhds, real_inner_smul_right, EuclideanSpace.inner_single_right]
  have h1 : θ - a ^ 2 + a * (η * b y 0) ≤ 0 := by
    have h2 := (abs_le.1 hb0).2
    have h3 := abs_nonneg η
    have h4 : 0 ≤ a := by rw [ha]; positivity
    have h5 := mul_le_mul_of_nonneg_left h2 h4
    have h6 : a * |η| + θ ≤ a ^ 2 := by rw [ha]; nlinarith [mul_nonneg h3 hθ.le]
    linarith
  have h2 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (a * y 0)).le h1
  simp only [conj_trivial]
  linarith

theorem exitProb_pos (hK : Killed.Solves.Stmt) (hL : Resolvent.Law.Stmt)
    (hS : Resolvent.Solves.Stmt) (hQ : Resolvent.Unique.Stmt) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (x : Plane) : 0 < exitProb U η b r x := by
  by_cases hx : x ∉ U
  · rw [exitProb_of_notMem hK hU hr hb hb1 hx]; exact one_pos
  rw [not_not] at hx
  have hP := isProbabilityMeasure_resolventLaw (η := η) hL hr hb hb1 x
  have hF := isFiniteMeasure_killedLaw (η := η) hL hr hb hb1 U x
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  by_contra hneg
  have h1 : (resolventLaw η b r x) univ ≤ (killedLaw U η b r x) univ := by
    rw [measure_univ, ← ENNReal.toReal_le_toReal ENNReal.one_ne_top (measure_ne_top _ _),
      ENNReal.toReal_one]
    exact sub_nonpos.1 (not_lt.1 hneg)
  have h2 : killedLaw U η b r x = killedLaw univ η b r x := by
    rw [killedLaw_univ hK hL hS hQ hr hb hb1]
    exact Measure.eq_of_le_of_measure_univ_eq (killedLaw_le_resolventLaw U r x)
      (le_antisymm (killedLaw_le_resolventLaw U r x univ) h1)
  have h3 : ∀ᵐ y ∂killedLaw univ η b r x, y ∈ U := by
    rw [← h2]
    refine Measure.ae_smul_measure ?_ _
    exact mem_ae_iff.2 (killedGreen_compl hK hU (Or.inl hθ) hb hb1 x)
  obtain ⟨χ, hχ, hχ1⟩ := Spaces.exists_isTest_one_nhds hUb.isCompact_closure isOpen_univ
    (subset_univ _)
  set a : ℝ := |η| + (r ^ 2)⁻¹ + 1 with ha
  have hE : ContDiff ℝ (⊤ : ℕ∞) fun y : Plane => Real.exp (a * y 0) :=
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).exp
  have hφ := hχ.smooth_mul hE
  have h4 := killedSol_test (η := η) hK isOpen_univ (Or.inl hθ) hb hb1 hφ x
  have h5 := killedMean_eq univ η b r (fun y => (r ^ 2)⁻¹ * (Real.exp (a * y 0) * χ y) -
    generator η b (fun y => Real.exp (a * y 0) * χ y) y) x
  rw [h4, (hχ1 x (subset_closure hx)).self_of_nhds, mul_one] at h5
  have h6 : killedMean univ η b r (fun y => (r ^ 2)⁻¹ * (Real.exp (a * y 0) * χ y) -
      generator η b (fun y => Real.exp (a * y 0) * χ y) y) x ≤ 0 := by
    refine integral_nonpos_of_ae (h3.mono fun y hy => ?_)
    refine dynkin_exp_nonpos (φ := fun y => Real.exp (a * y 0) * χ y) hθ ha hb1 ?_
    filter_upwards [hχ1 y (subset_closure hy)] with w hw
    rw [hw, mul_one]
  rw [h5] at h6
  exact absurd h6 (not_le.2 (by positivity))

/-- The difference of the two resolvents in terms of the exit probabilities. -/
theorem abs_killedMean_sub_le (hL : Resolvent.Law.Stmt) (hUV : U ⊆ V)
    (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {f : Plane → ℝ} {B : ℝ}
    (hf : AEStronglyMeasurable f volume) (hB : ∀ᵐ x, |f x| ≤ B) (x : Plane) :
    |killedMean V η b r f x - killedMean U η b r f x| ≤ B * exitProb U η b r x := by
  have hV := isFiniteMeasure_killedLaw (η := η) hL hr hb hb1 V x
  have hU := isFiniteMeasure_killedLaw (η := η) hL hr hb hb1 U x
  have hle := killedLaw_mono (η := η) (b := b) hUV r x
  obtain ⟨y, hy⟩ := hB.exists
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hy
  have hac := killedLaw_absolutelyContinuous V η b r x
  have hi : Integrable f (killedLaw V η b r x) :=
    Integrable.of_bound (hf.mono_ac hac) B (hac.ae_le hB)
  have hsub : killedLaw V η b r x - killedLaw U η b r x ≤ killedLaw V η b r x := Measure.sub_le
  have e : killedMean V η b r f x = ∫ y, f y ∂(killedLaw V η b r x - killedLaw U η b r x) +
      killedMean U η b r f x := by
    rw [killedMean, killedMean, ← integral_add_measure (hi.mono_measure hsub)
      (hi.mono_measure hle), Measure.sub_add_cancel_of_le hle]
  rw [e, add_sub_cancel_right]
  have hfin : IsFiniteMeasure (killedLaw V η b r x - killedLaw U η b r x) :=
    isFiniteMeasure_of_le _ hsub
  refine (norm_integral_le_of_norm_le_const (C := B)
    ((hB.filter_mono (hsub.absolutelyContinuous.trans hac).ae_le).mono fun y hy => by
      rwa [Real.norm_eq_abs])).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hB0
  have h1 : (killedLaw V η b r x).real univ = (killedLaw V η b r x -
      killedLaw U η b r x).real univ + (killedLaw U η b r x).real univ := by
    rw [← measureReal_add_apply, Measure.sub_add_cancel_of_le hle]
  have h2 := killedLaw_real_le_one (η := η) hL hr hb hb1 V x univ
  rw [exitProb]
  linarith

end KilledB

open KilledB

theorem Killed.Order.proof_of (hK : Killed.Solves.Stmt) (hL : Resolvent.Law.Stmt)
    (hS : Resolvent.Solves.Stmt) (hQ : Resolvent.Unique.Stmt) : Killed.Order.Stmt := by
  intro U V η r b hU hV hUV hr hb hb1
  refine ⟨killedLaw_univ hK hL hS hQ hr hb hb1, fun x => ⟨killedLaw_mono hUV r x, ?_, ?_,
    exitProb_le_one U η b r x⟩, fun f B hf hB x => abs_killedMean_sub_le hL hUV hr hb hb1 hf hB x,
    fun x hx => exitProb_lt_one hK hL hU hr hb hb1 hx,
    fun hUb x => exitProb_pos hK hL hS hQ hU hUb hr hb hb1 x⟩
  · exact sub_nonneg.2 (killedLaw_real_le_one hL hr hb hb1 V x univ)
  · have := isFiniteMeasure_killedLaw (η := η) hL hr hb hb1 V x
    exact sub_le_sub_left (ENNReal.toReal_mono (measure_ne_top _ _)
      (killedLaw_mono hUV r x univ)) 1

end PlanarDrift
