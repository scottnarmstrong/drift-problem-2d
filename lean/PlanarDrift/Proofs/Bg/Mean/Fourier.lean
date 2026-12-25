module

public import PlanarDrift.Defs.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Fourier series of a function supported in the square of side four, for node `b.testexpansion`
(§11.4): the pointwise expansion when the coefficients are summable, and the integration by parts
which gives their decay. The series is that of the torus of Mathlib, after scaling by four. -/

public section

open MeasureTheory Set
open scoped Real RealInnerProductSpace

namespace PlanarDrift.BgMean

/-- The frequency of the index `n` for period four. -/
noncomputable def freq (n : Fin 2 → ℤ) : Plane := (π / 2) • latticePoint n

/-- The `n`-th Fourier coefficient, for period four, without the factor `1 / 16`. -/
noncomputable def coeff (ψ : Plane → ℂ) (w : Plane) : ℂ :=
  ∫ z, Complex.exp (-((⟪w, z⟫ : ℝ) * Complex.I)) * ψ z

theorem freq_eq (n : Fin 2 → ℤ) : freq n = (π / 2) • latticePoint n := by
  rfl

theorem coeff_eq (ψ : Plane → ℂ) (w : Plane) :
    coeff ψ w = ∫ z, Complex.exp (-((⟪w, z⟫ : ℝ) * Complex.I)) * ψ z := by
  rfl

theorem freq_apply (n : Fin 2 → ℤ) (i : Fin 2) : freq n i = π / 2 * n i := by
  simp [freq, latticePoint]

private theorem mFourier_coe (n : Fin 2 → ℤ) (s : Fin 2 → ℝ) :
    UnitAddTorus.mFourier n (fun i => (s i : UnitAddCircle))
      = Complex.exp ((⟪freq n, WithLp.toLp 2 ((4 : ℝ) • s)⟫ : ℝ) * Complex.I) := by
  have h : ⟪freq n, WithLp.toLp 2 ((4 : ℝ) • s)⟫ = ∑ i, 2 * π * (n i) * s i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [freq_apply]
    simp only [Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    ring
  rw [h, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  change ∏ i, fourier (n i) (s i : UnitAddCircle) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- **Fourier series on the square of side four.** If `ψ` is continuous, vanishes outside the open
square `(-2,2)²` and has summable coefficients, then its Fourier series converges to it at every
point of this square. -/
theorem hasSum_fourier_square {ψ : Plane → ℂ} (hψ : Continuous ψ)
    (hsupp : ∀ z, ψ z ≠ 0 → ∀ i, |z i| < 2)
    (hsum : Summable fun n => coeff ψ (freq n)) {z : Plane} (hz : ∀ i, |z i| < 2) :
    HasSum (fun n => (16 : ℂ)⁻¹ * coeff ψ (freq n)
      * Complex.exp ((⟪freq n, z⟫ : ℝ) * Complex.I)) (ψ z) := by
  -- the periodization on the unit torus
  set term : (Fin 2 → ℤ) → (Fin 2 → ℝ) → ℂ :=
    fun k s => ψ (WithLp.toLp 2 ((4 : ℝ) • (s + fun i => (k i : ℝ)))) with hterm
  set Φ : (Fin 2 → ℝ) → ℂ := fun s => ∑ᶠ k, term k s with hΦ
  have hne : ∀ k s, term k s ≠ 0 → ∀ i, |s i + k i| < 1 / 2 := by
    intro k s h i
    have h' := hsupp _ h i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_mul] at h'
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h'
    linarith
  have hlf : LocallyFinite fun k => Function.support (term k) := by
    intro s0
    refine ⟨Metric.ball s0 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
    set N : ℤ := ⌈‖s0‖⌉ + 2 with hN
    refine (Set.Finite.pi' (t := fun _ : Fin 2 => Icc (-N) N) fun _ => finite_Icc _ _).subset ?_
    rintro k ⟨s, hs, hsb⟩ i
    have h1 := hne k s hs i
    have h2 : |s i - s0 i| < 1 := by
      have := (norm_le_pi_norm (s - s0) i).trans_lt (mem_ball_iff_norm.1 hsb)
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    have h3 : |s0 i| ≤ ‖s0‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm s0 i
    have h4 := Int.le_ceil ‖s0‖
    have h5 : |(k i : ℝ)| < (N : ℝ) := by
      rw [abs_lt] at h1 h2 ⊢
      obtain ⟨h31, h32⟩ := abs_le.1 h3
      rw [hN]
      push_cast
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h6 : |k i| < N := by exact_mod_cast h5
    exact ⟨(abs_lt.1 h6).1.le, (abs_lt.1 h6).2.le⟩
  have hΦc : Continuous Φ :=
    continuous_finsum (fun k => hψ.comp ((PiLp.continuous_toLp 2 _).comp (by fun_prop))) hlf
  have hΦper : ∀ (m : Fin 2 → ℤ) (s : Fin 2 → ℝ), Φ (s + fun i => (m i : ℝ)) = Φ s := by
    intro m s
    have h : ∀ k, term k (s + fun i => (m i : ℝ)) = term (Equiv.addLeft m k) s := by
      intro k
      simp only [hterm, Equiv.coe_addLeft, Pi.add_apply, Int.cast_add]
      congr 3
      rw [add_assoc]
      rfl
    simp only [hΦ, h]
    exact finsum_comp_equiv (Equiv.addLeft m) (f := fun k => term k s)
  have hΦ0 : ∀ s : Fin 2 → ℝ, (∀ i, |s i| ≤ 1 / 2) → Φ s = ψ (WithLp.toLp 2 ((4 : ℝ) • s)) := by
    intro s hs
    have h0 : ∀ k, k ≠ 0 → term k s = 0 := by
      intro k hk
      by_contra h
      refine hk (funext fun i => ?_)
      have h1 := abs_lt.1 (hne k s h i)
      have h2 := abs_le.1 (hs i)
      have h3 : |(k i : ℝ)| < 1 := abs_lt.2 (by constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
      have h4 : |k i| < 1 := by exact_mod_cast h3
      simpa using Int.abs_lt_one_iff.1 h4
    simp only [hΦ]
    rw [finsum_eq_single _ 0 h0]
    simp only [hterm, Pi.zero_apply, Int.cast_zero]
    congr 3
    exact add_zero s
  -- descent to the torus
  let q : C(Fin 2 → ℝ, UnitAddTorus (Fin 2)) :=
    ⟨fun s i => (s i : UnitAddCircle),
      continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)⟩
  have hq : Topology.IsQuotientMap q :=
    (IsOpenQuotientMap.piMap fun _ : Fin 2 => QuotientAddGroup.isOpenQuotientMap_mk
      (N := AddSubgroup.zmultiples (1 : ℝ))).isQuotientMap
  have hfac : Function.FactorsThrough (⟨Φ, hΦc⟩ : C(Fin 2 → ℝ, ℂ)) q := by
    intro s s' h
    have h' : ∀ i, ∃ m : ℤ, (m : ℝ) = s' i - s i := by
      intro i
      have hi : (s i : UnitAddCircle) = (s' i : UnitAddCircle) := congrFun h i
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hi)
      refine ⟨m, ?_⟩
      rw [zsmul_one] at hm
      rw [hm]
      ring
    choose m hm using h'
    have : s' = s + fun i => (m i : ℝ) := funext fun i => by
      rw [Pi.add_apply, hm]
      ring
    change Φ s = Φ s'
    rw [this, hΦper]
  set F : C(UnitAddTorus (Fin 2), ℂ) := hq.lift ⟨Φ, hΦc⟩ hfac with hF
  have hFq : ∀ s : Fin 2 → ℝ, F (fun i => (s i : UnitAddCircle)) = Φ s := fun s =>
    DFunLike.congr_fun (hq.lift_comp ⟨Φ, hΦc⟩ hfac) s
  -- its coefficients
  have hco : ∀ n, UnitAddTorus.mFourierCoeff F n = (16 : ℂ)⁻¹ * coeff ψ (freq n) := by
    intro n
    set G : Plane → ℂ := fun y => Complex.exp (-((⟪freq n, y⟫ : ℝ) * Complex.I)) * ψ y with hG
    rw [UnitAddTorus.mFourierCoeff_eq_integral F n (fun _ => -(1 / 2))]
    set B := {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1)} with hB
    have hBm : MeasurableSet B := by
      have : B = univ.pi fun _ => Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
        ext x
        simp [hB, Set.mem_pi]
      rw [this]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    have h1 : ∫ x in B, UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle))
          • F (fun i => (x i : UnitAddCircle))
        = ∫ x in B, G (WithLp.toLp 2 ((4 : ℝ) • x)) := by
      refine setIntegral_congr_fun hBm fun x hx => ?_
      have hx' : ∀ i, |x i| ≤ 1 / 2 := fun i =>
        abs_le.2 ⟨(hx i).1.le, (hx i).2.trans_eq (by norm_num)⟩
      simp only [hFq, hΦ0 x hx', mFourier_coe, smul_eq_mul, hG]
      congr 2
      have : freq (-n) = -freq n := by
        ext i
        simp [freq_apply]
      rw [this, inner_neg_left, Complex.ofReal_neg, neg_mul]
    have h2 : ∫ x in B, G (WithLp.toLp 2 ((4 : ℝ) • x))
        = ∫ x, G (WithLp.toLp 2 ((4 : ℝ) • x)) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : ψ (WithLp.toLp 2 ((4 : ℝ) • x)) = 0 := by
        by_contra h
        refine hx fun i => ?_
        have h' := abs_lt.1 (hsupp _ h i)
        simp only [Pi.smul_apply, smul_eq_mul] at h'
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      simp only [hG, this, mul_zero]
    have h3 : ∫ x : Fin 2 → ℝ, G (WithLp.toLp 2 ((4 : ℝ) • x))
        = (16 : ℝ)⁻¹ • ∫ x : Fin 2 → ℝ, G (WithLp.toLp 2 x) := by
      rw [Measure.integral_comp_smul volume (fun x : Fin 2 → ℝ => G (WithLp.toLp 2 x)) 4,
        Module.finrank_fin_fun]
      norm_num
    have h4 : ∫ x : Fin 2 → ℝ, G (WithLp.toLp 2 x) = ∫ y, G y :=
      (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding G
    rw [h1, h2, h3, h4, Complex.real_smul]
    simp only [coeff, hG]
    norm_num
  have hsum' : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [funext hco]
    exact hsum.mul_left _
  set s : Fin 2 → ℝ := fun i => z i / 4 with hs
  have hz4 : WithLp.toLp 2 ((4 : ℝ) • s) = z := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, hs]
    ring
  have hFz : F (fun i => (s i : UnitAddCircle)) = ψ z := by
    rw [hFq, hΦ0 s fun i => ?_, hz4]
    rw [hs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [hz i]
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum'
    (fun i => (s i : UnitAddCircle))
  simpa only [hco, mFourier_coe, hz4, smul_eq_mul, hFz] using h

/-- One integration by parts in the direction `v`. -/
private theorem coeff_fderiv {g : Plane → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) (w v : Plane) :
    coeff (fun z => fderiv ℝ g z v) w = ((⟪w, v⟫ : ℝ) * Complex.I) * coeff g w := by
  set e : Plane → ℂ := fun z => Complex.exp (-((⟪w, z⟫ : ℝ) * Complex.I)) with he
  have hed : ∀ z, HasFDerivAt e
      (e z • -(Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ w)))) z := by
    intro z
    have h1 : HasFDerivAt (fun y : Plane => ((⟪w, y⟫ : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (innerSL ℝ w)) z :=
      (Complex.ofRealCLM.comp (innerSL ℝ w)).hasFDerivAt
    exact ((h1.mul_const Complex.I).neg).cexp
  have hev : ∀ z, fderiv ℝ e z v = -((⟪w, v⟫ : ℝ) * Complex.I) * e z := by
    intro z
    rw [(hed z).fderiv]
    simp only [smul_apply, FunLike.coe_neg, Pi.neg_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  have hec : Continuous e := by fun_prop
  have hgc : Continuous g := hg.continuous
  have hdg : Continuous fun z => fderiv ℝ g z v :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := e) (g := g)
    (v := v)
    (by
      simp only [hev, mul_assoc]
      exact ((hec.mul hgc).integrable_of_hasCompactSupport (hc.mul_left)).const_mul _)
    ((hec.mul hdg).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ v).mul_left))
    ((hec.mul hgc).integrable_of_hasCompactSupport (hc.mul_left))
    (fun z _ => (hed z).differentiableAt)
    (fun z _ => (hg.differentiable (by simp)).differentiableAt)
  change ∫ z, e z * fderiv ℝ g z v = _
  rw [h]
  simp only [hev, mul_assoc, integral_const_mul, neg_mul, integral_neg, neg_neg]
  rfl

/-- **Integration by parts `k` times**: the coefficient of the `k`-th derivative in the direction
`v` is that of the function times `(i ⟨w, v⟩)^k`. The derivative is bounded by the `k`-th
derivative of the function. -/
theorem exists_coeff_derivative {g : Plane → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) (w v : Plane) (k : ℕ) :
    ∃ h : Plane → ℂ, coeff h w = ((⟪w, v⟫ : ℝ) * Complex.I) ^ k * coeff g w ∧
      (∀ z, ‖h z‖ ≤ ‖iteratedFDeriv ℝ k g z‖ * ‖v‖ ^ k) ∧ tsupport h ⊆ tsupport g := by
  have key : ∀ k : ℕ, ∃ h : Plane → ℂ, ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧
      coeff h w = ((⟪w, v⟫ : ℝ) * Complex.I) ^ k * coeff g w ∧
      (∀ z, h z = iteratedFDeriv ℝ k g z fun _ => v) ∧ tsupport h ⊆ tsupport g := by
    intro k
    induction k with
    | zero => exact ⟨g, hg, hc, by simp, fun z => by simp, Subset.rfl⟩
    | succ k ih =>
      obtain ⟨h, h1, h2, h3, h4, h5⟩ := ih
      refine ⟨fun z => fderiv ℝ h z v, ?_, h2.fderiv_apply ℝ v, ?_, fun z => ?_,
        (tsupport_fderiv_apply_subset ℝ v).trans h5⟩
      · exact (h1.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const
      · rw [coeff_fderiv h1 h2, h3, pow_succ]
        ring
      · have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) z :=
          (hg.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k)) z
        have hh : h = fun y => iteratedFDeriv ℝ k g y fun _ => v := funext h4
        rw [iteratedFDeriv_succ_apply_left, hh]
        exact fderiv_continuousMultilinear_apply_const_apply hd _ _
  obtain ⟨h, -, -, h3, h4, h5⟩ := key k
  refine ⟨h, h3, fun z => ?_, h5⟩
  rw [h4 z]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end PlanarDrift.BgMean
