module

public import PlanarDrift.Proofs.Bg.Products.Mul
public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Proofs.Good.AssemblyRatioStep

/-! Section 8, tools for the assembly of Proposition 4.6: integrals with a negative power of
the distance to the boundary from the bounds in layers, the normalized norm of `L²` in a small
square, and the integration by parts of §8.1 against the residual. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### Layers at the boundary -/

/-- In a subset of the unit square the distance to the complement is less than one. -/
theorem infDist_lt_one {U : Set Plane} (hU : U ⊆ openSquare 0 1) {x : Plane} (hx : x ∈ U) :
    Metric.infDist x Uᶜ < 1 := by
  set y : Plane := x + EuclideanSpace.single 0 (1 / 2 - x 0) with hy
  have h0 := abs_lt.1 (hU hx 0)
  simp only [PiLp.zero_apply, sub_zero] at h0
  have hyU : y ∈ Uᶜ := fun h => by
    have h1 := abs_lt.1 (hU h 0)
    simp only [hy, PiLp.add_apply, PiLp.single_apply, ite_true, PiLp.zero_apply,
      sub_zero] at h1
    linarith [h1.2]
  refine (Metric.infDist_le_dist_of_mem hyU).trans_lt ?_
  rw [hy, dist_eq_norm, sub_add_cancel_left, norm_neg, PiLp.norm_single,
    Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [h0.1, h0.2]

theorem infDist_compl_pos {U : Set Plane} (hUo : IsOpen U) (hU : U ⊆ openSquare 0 1) {x : Plane}
    (hx : x ∈ U) : 0 < Metric.infDist x Uᶜ := by
  have hne : (Uᶜ).Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    have h := hU (mem_univ (EuclideanSpace.single 0 1 : Plane)) 0
    norm_num at h
  exact (hUo.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hx

/-- The weight `dist^{-1/24}` is at most a sum over the dyadic layers. -/
theorem weight_le_tsum {d : ℝ} (h0 : 0 < d) (h1 : d < 1) :
    ENNReal.ofReal (d ^ (-(1 / 24) : ℝ)) ≤
      ∑' n : ℕ, if d < 2 * (1 / 2) ^ n then ENNReal.ofReal ((3 / 2) ^ (n + 1)) else 0 := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one h0 h1.le (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num)
  have hn2 : d < 2 * (1 / 2) ^ n := by
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith
  refine le_trans ?_ (ENNReal.le_tsum n)
  rw [ite_eq_left hn2]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (2 : ℝ) ^ (1 / 24 : ℝ) ≤ 3 / 2 := by
    calc (2 : ℝ) ^ (1 / 24 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = √2 := (Real.sqrt_eq_rpow 2).symm
      _ ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  calc d ^ (-(1 / 24) : ℝ) ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ (-(1 / 24) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hn1.le (by norm_num)
    _ = ((2 : ℝ) ^ (1 / 24 : ℝ)) ^ (n + 1) := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), ← inv_pow,
          one_div, inv_inv, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
    _ ≤ (3 / 2) ^ (n + 1) := pow_le_pow_left₀ (by positivity) h2 _

/-- If the integral of `F` over the layer of width `t` is at most `tK`, then the integral with the
weight `dist^{-1/24}` is at most `12 K`. -/
theorem lintegral_weight_le {U : Set Plane} (hUo : IsOpen U) (hU : U ⊆ openSquare 0 1)
    {F : Plane → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict U)) {K : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → ∫⁻ x in {x ∈ U | Metric.infDist x Uᶜ < t}, F x ≤ ENNReal.ofReal t * K) :
    ∫⁻ x in U, F x * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ≤ 12 * K := by
  have hd : Measurable fun x : Plane => Metric.infDist x Uᶜ :=
    (Metric.continuous_infDist_pt _).measurable
  have hms : ∀ t : ℝ, MeasurableSet {x : Plane | Metric.infDist x Uᶜ < t} := fun t =>
    hd measurableSet_Iio
  calc ∫⁻ x in U, F x * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ))
      ≤ ∫⁻ x in U, ∑' n : ℕ, ENNReal.ofReal ((3 / 2) ^ (n + 1)) *
          {x : Plane | Metric.infDist x Uᶜ < 2 * (1 / 2) ^ n}.indicator F x := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
        refine (mul_le_mul_right (weight_le_tsum (infDist_compl_pos hUo hU hx)
          (infDist_lt_one hU hx)) (F x)).trans (le_of_eq ?_)
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n => ?_
        by_cases hn : Metric.infDist x Uᶜ < 2 * (1 / 2) ^ n
        · simp only [indicator, mem_ofPred_eq, hn, ite_true, mul_comm]
        · simp only [indicator, mem_ofPred_eq, hn, ite_false, mul_zero]
    _ = ∑' n : ℕ, ENNReal.ofReal ((3 / 2) ^ (n + 1)) *
          ∫⁻ x in {x ∈ U | Metric.infDist x Uᶜ < 2 * (1 / 2) ^ n}, F x := by
        rw [lintegral_tsum fun n => (hF.indicator (hms _)).const_mul _]
        refine tsum_congr fun n => ?_
        rw [lintegral_const_mul'' _ (hF.indicator (hms _)), lintegral_indicator (hms _),
          Measure.restrict_restrict (hms _), inter_comm]
        rfl
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (3 / 4) ^ n * (3 * K) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        refine (mul_le_mul_right (h _ (by positivity)) _).trans (le_of_eq ?_)
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_pow (by norm_num), show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [pow_succ, show (3 / 4 : ℝ) = 3 / 2 * (1 / 2) by norm_num, mul_pow]
        ring
    _ = 12 * K := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
          ← ENNReal.ofReal_inv_of_pos (by norm_num), show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
          ← ENNReal.ofReal_mul (by norm_num), show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by simp]
        norm_num

/-! ### The norm of `L²` in a small square -/

/-- `ℓ ‖g‖_{L²(□_t)} ≤ (∫_{□_t} |g|²)^{1/2}` for `ℓ ≤ t`; the norm on the left is normalized. -/
theorem side_mul_avgNorm_le {E : Type*} [NormedAddCommGroup E] {y : Plane} {ℓ t : ℝ} (hℓ : 0 < ℓ)
    (ht : ℓ ≤ t) {g : Plane → E} (hg : AEStronglyMeasurable g (volume.restrict (openSquare y t))) :
    ENNReal.ofReal ℓ * avgNorm 2 y t g ≤
      (∫⁻ x in openSquare y t, ‖g x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have ht0 : 0 < t := hℓ.trans_le ht
  have h1 : avgNorm 2 y t g = (ENNReal.ofReal (t ^ 2))⁻¹ ^ (1 / 2 : ℝ) *
      (∫⁻ x in openSquare y t, ‖g x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [avgNorm, squareMeasure, Norms.volume_openSquare y ht0.le,
      eLpNorm_smul_measure_of_ne_top (by simp), eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
        (by simp) hg]
    · simp
    · exact hg
  have h2 : ENNReal.ofReal ℓ * (ENNReal.ofReal (t ^ 2))⁻¹ ^ (1 / 2 : ℝ) ≤ 1 := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul hℓ.le, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, Real.sqrt_sq ht0.le, ← div_eq_mul_inv]
    exact (div_le_one ht0).2 ht
  rw [h1, ← mul_assoc]
  exact mul_le_of_le_one_left' h2

/-! ### Integration by parts against the residual -/

/-- `∫ (ρ-1) f φ = -r² ∫ 𝐞·(φ∇f + f∇φ)`, §8.1, for `f ∈ H¹(U)` and test functions `φ`. -/
theorem IsLocalGauge.integral_density_sub_one {U : Set Plane} (hU : IsOpen U) {r : ℝ}
    {β e : Plane → Plane} {ρ k : Plane → ℝ} (h : IsLocalGauge U r β ρ k e) {f φ : Plane → ℝ}
    {q : Plane → Plane} (hf : IsH1 U f q) (hφ : IsTest U φ) :
    ∫ x in U, (ρ x - 1) * f x * φ x =
      -(r ^ 2 * ∫ x in U, (φ x * ⟪e x, q x⟫ + f x * ⟪e x, ∇ φ x⟫)) := by
  obtain ⟨V', hV'c, hφV, hV'U⟩ := exists_compact_between hφ.compact hU hφ.support
  set V := interior V' with hV
  have hVo : IsOpen V := isOpen_interior
  have hVV' : V ⊆ V' := interior_subset
  have hVU : V ⊆ U := hVV'.trans hV'U
  have hφ' : IsTest V φ := ⟨hφ.contDiff, hφ.compact, hφV⟩
  have hfV := IsH1.mono hVo hVU hf
  have hfin : IsFiniteMeasure (volume.restrict V) :=
    ⟨by simpa using (measure_mono hVV').trans_lt hV'c.measure_lt_top⟩
  have hbd : ∀ {g : Plane → ℝ}, ContinuousOn g U → MemLp g ∞ (volume.restrict V) := by
    intro g hg
    obtain ⟨M, hM⟩ := hV'c.exists_bound_of_continuousOn (hg.mono hV'U)
    refine memLp_top_of_bound ((hg.mono hVU).aestronglyMeasurable hVo.measurableSet) M ?_
    filter_upwards [ae_restrict_mem hVo.measurableSet] with x hx using hM x (hVV' hx)
  have hbd' : ∀ {g : Plane → Plane}, ContinuousOn g U → MemLp g ∞ (volume.restrict V) := by
    intro g hg
    obtain ⟨M, hM⟩ := hV'c.exists_bound_of_continuousOn (hg.mono hV'U)
    refine memLp_top_of_bound ((hg.mono hVU).aestronglyMeasurable hVo.measurableSet) M ?_
    filter_upwards [ae_restrict_mem hVo.measurableSet] with x hx using hM x (hVV' hx)
  have hde : ContinuousOn (fderiv ℝ e) U := h.contDiffOn.continuousOn_fderiv_of_isOpen hU le_rfl
  -- one component
  have hei : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun x => e x i) U := fun i =>
    contDiffOn_euclidean.1 h.contDiffOn i
  have key : ∀ i : Fin 2, ∫ x in V, e x i * f x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      -∫ x in V, (e x i * q x i + f x * (∇ (fun y => e y i) x) i) * φ x := by
    intro i
    have hgc : ContinuousOn (∇ (fun y => e y i)) U :=
      (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp_continuousOn
        ((hei i).continuousOn_fderiv_of_isOpen hU le_rfl)
    have hH : IsH1 V (fun x => e x i) (∇ (fun y => e y i)) :=
      Bg.H1OfContDiff.proof V hVo _ ((hei i).mono hVU)
        ((hbd (hei i).continuousOn).mono_exponent le_top) ((hbd' hgc).mono_exponent le_top)
    exact (Bg.H1Mul.proof_of Bg.H1Cutoff.proof V hVo _ _ _ _ hH hfV).1 φ hφ' i
  have hcomp : ∀ i : Fin 2, ∀ x ∈ V,
      (∇ (fun y => e y i) x) i = fderiv ℝ e x (EuclideanSpace.single i 1) i := by
    intro i x hx
    have h1 : HasFDerivAt e (fderiv ℝ e x) x :=
      ((h.contDiffOn.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hVU hx))).hasFDerivAt
    have h2 : HasFDerivAt (fun y => e y i)
        ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).comp (fderiv ℝ e x)) x :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp x h1
    rw [Spaces.gradient_apply, h2.fderiv]
    simp
  have int : ∀ {a u ψ : Plane → ℝ}, MemLp a ∞ (volume.restrict V) → MemLp u 2 (volume.restrict V) →
      MemLp ψ 2 (volume.restrict V) → Integrable (fun x => a x * u x * ψ x) (volume.restrict V) :=
    fun ha hu hψ => (MemLp.fun_mul (r := 2) ha hu).integrable_mul hψ
  have he : ∀ i : Fin 2, MemLp (fun x => e x i) ∞ (volume.restrict V) := fun i =>
    hbd (hei i).continuousOn
  have hde' : ∀ i : Fin 2,
      MemLp (fun x => fderiv ℝ e x (EuclideanSpace.single i 1) i) ∞ (volume.restrict V) := fun i =>
    hbd ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
      (hde.clm_apply continuousOn_const))
  have hφ2 : MemLp φ 2 (volume.restrict V) := hφ'.memLp 2 _
  have hq : ∀ i : Fin 2, MemLp (fun x => q x i) 2 (volume.restrict V) := fun i =>
    Spaces.memLp_apply hfV.gradMemLp i
  have hdφ : ∀ i : Fin 2, MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2
      (volume.restrict V) := fun i => hφ'.memLp_fderiv_apply _ 2 _
  have key' : ∀ i : Fin 2, ∫ x in V, fderiv ℝ e x (EuclideanSpace.single i 1) i * f x * φ x =
      -((∫ x in V, e x i * q x i * φ x) +
        ∫ x in V, e x i * f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    intro i
    have h1 : ∫ x in V, (e x i * q x i + f x * (∇ (fun y => e y i) x) i) * φ x =
        (∫ x in V, e x i * q x i * φ x) +
          ∫ x in V, fderiv ℝ e x (EuclideanSpace.single i 1) i * f x * φ x := by
      rw [← integral_add (int (he i) (hq i) hφ2) (int (hde' i) hfV.memLp hφ2)]
      refine setIntegral_congr_fun hVo.measurableSet fun x hx => ?_
      simp only [hcomp i x hx]
      ring
    rw [key i, h1]
    ring
  have hsum : ∫ x in V, divergence e x * f x * φ x =
      -∫ x in V, (φ x * ⟪e x, q x⟫ + f x * ⟪e x, ∇ φ x⟫) := by
    have e1 : ∫ x in V, divergence e x * f x * φ x =
        (∫ x in V, fderiv ℝ e x (EuclideanSpace.single 0 1) 0 * f x * φ x) +
          ∫ x in V, fderiv ℝ e x (EuclideanSpace.single 1 1) 1 * f x * φ x := by
      rw [← integral_add (int (hde' 0) hfV.memLp hφ2) (int (hde' 1) hfV.memLp hφ2)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [divergence]
      ring
    have e2 : ∫ x in V, (φ x * ⟪e x, q x⟫ + f x * ⟪e x, ∇ φ x⟫) =
        ((∫ x in V, e x 0 * q x 0 * φ x) + ∫ x in V, e x 1 * q x 1 * φ x) +
        ((∫ x in V, e x 0 * f x * fderiv ℝ φ x (EuclideanSpace.single 0 1)) +
          ∫ x in V, e x 1 * f x * fderiv ℝ φ x (EuclideanSpace.single 1 1)) := by
      have i1 := int (he 0) (hq 0) hφ2
      have i2 := int (he 1) (hq 1) hφ2
      have i3 := int (he 0) hfV.memLp (hdφ 0)
      have i4 := int (he 1) hfV.memLp (hdφ 1)
      have i5 := i1.add i2
      have i6 := i3.add i4
      simp only [Pi.add_def] at i5 i6
      rw [← integral_add i1 i2, ← integral_add i3 i4, ← integral_add i5 i6]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Spaces.gradient_apply]
      simp
      ring
    rw [e1, e2, key' 0, key' 1]
    ring
  rw [← setIntegral_test_mono hU.measurableSet hVU hφ' fun x h0 _ => by simp [h0],
    ← setIntegral_test_mono hU.measurableSet hVU hφ' fun x h0 h1 => by simp [h0, h1], ← mul_neg,
    ← hsum, ← integral_const_mul]
  refine setIntegral_congr_fun hVo.measurableSet fun x hx => ?_
  simp only [← h.divergence_eq x (hVU hx)]
  ring

end PlanarDrift
