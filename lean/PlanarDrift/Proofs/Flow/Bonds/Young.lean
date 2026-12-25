module

public import PlanarDrift.Proofs.Bg.Kernels.Radial
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells
public import Mathlib.Analysis.Complex.ExponentialBounds
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Young's inequality `‖n * g‖₂ ≤ ‖n‖₁ ‖g‖₂`, and its use for the kernel of `(θ-σΔ)⁻¹` near its
singularity: a kernel which is bounded by `α + β/|z|` in a square (§7.6). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowBonds

theorem lintegral_young_sq {n g : Plane → ℝ≥0∞} (hn : Measurable n) (hg : Measurable g) :
    ∫⁻ x, (∫⁻ y, n (x - y) * g y) ^ 2 ≤ (∫⁻ z, n z) ^ 2 * ∫⁻ y, g y ^ 2 := by
  have hs : ∀ t : ℝ≥0∞, t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := fun t => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have hs2 : ∀ t : ℝ≥0∞, (t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = t := fun t => by
    rw [← ENNReal.rpow_mul]; norm_num
  have hs3 : ∀ t : ℝ≥0∞, (t ^ (1 / 2 : ℝ)) ^ 2 = t := fun t => by rw [pow_two, hs]
  have hnx : ∀ x, Measurable fun y => n (x - y) := fun x =>
    hn.comp (measurable_const.sub measurable_id)
  have hI : ∀ x, ∫⁻ y, n (x - y) = ∫⁻ z, n z := fun x => lintegral_sub_left_eq_self n x
  have h1 : ∀ x, (∫⁻ y, n (x - y) * g y) ^ 2 ≤ (∫⁻ z, n z) * ∫⁻ y, n (x - y) * g y ^ 2 := by
    intro x
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (f := fun y => n (x - y) ^ (1 / 2 : ℝ)) (g := fun y => n (x - y) ^ (1 / 2 : ℝ) * g y)
      ((hnx x).pow_const _).aemeasurable (((hnx x).pow_const _).mul hg).aemeasurable
    simp only [Pi.mul_apply, ← mul_assoc, hs, hs2, hI] at h2
    calc _ ≤ _ := pow_le_pow_left' h2 2
      _ = _ := by
        rw [mul_pow, hs3, hs3]
        congr 1
        refine lintegral_congr fun y => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hs2]
        norm_cast
  calc _ ≤ ∫⁻ x, (∫⁻ z, n z) * ∫⁻ y, n (x - y) * g y ^ 2 := lintegral_mono h1
    _ = (∫⁻ z, n z) * ∫⁻ x, ∫⁻ y, n (x - y) * g y ^ 2 := by
      refine lintegral_const_mul _ (Measurable.lintegral_prod_right' (f := fun p : Plane × Plane =>
        n (p.1 - p.2) * g p.2 ^ 2) ?_)
      exact (hn.comp measurable_sub).mul ((hg.comp measurable_snd).pow_const _)
    _ = (∫⁻ z, n z) * ∫⁻ y, ∫⁻ x, n (x - y) * g y ^ 2 := by
      rw [lintegral_lintegral_swap]
      exact ((hn.comp measurable_sub).mul ((hg.comp measurable_snd).pow_const _)).aemeasurable
    _ = _ := by
      have h3 : ∀ y, ∫⁻ x, n (x - y) * g y ^ 2 = (∫⁻ z, n z) * g y ^ 2 := fun y => by
        have hy : Measurable fun x => n (x - y) := hn.comp (measurable_id.sub_const y)
        rw [lintegral_mul_const _ hy,
          lintegral_sub_right_eq_self n y]
      simp only [h3]
      rw [lintegral_const_mul _ (hg.pow_const _), pow_two, mul_assoc]

/-- The majorant `α + β/|z|` in the square with centre `a` and side `L`. -/
@[expose] noncomputable def majorant (a : Plane) (L α β : ℝ) : Plane → ℝ≥0∞ :=
  (openSquare a L).indicator fun z => ENNReal.ofReal (α + β * ‖z‖⁻¹)

theorem measurable_majorant (a : Plane) (L α β : ℝ) : Measurable (majorant a L α β) :=
  Measurable.indicator (by fun_prop) (Norms.isOpen_openSquare a L).measurableSet

/-- The integral of the majorant, uniformly in the position of the square. -/
theorem exists_majorant_le : ∃ c : ℝ, 0 < c ∧ ∀ (a : Plane) (L α β : ℝ), 1 ≤ L → 0 ≤ α → 0 ≤ β →
    ∫⁻ z, majorant a L α β z ≤ ENNReal.ofReal (c * (α + β) * L ^ 2) := by
  have hi := Kernels.integrable_norm_rpow_mul_exp (a := 1) (c := 1) (by norm_num) one_pos
  set c₁ := ∫ x : Plane, ‖x‖ ^ (-(1 : ℝ)) * Real.exp (-(1 * ‖x‖)) with hc₁
  have hc0 : 0 ≤ c₁ := integral_nonneg fun x => by positivity
  refine ⟨1 + 3 * c₁, by positivity, fun a L α β hL hα hβ => ?_⟩
  have hp : ∀ z : Plane, majorant a L α β z ≤ (openSquare a L).indicator
      (fun _ => ENNReal.ofReal (α + β)) z +
        ENNReal.ofReal (3 * β) * ENNReal.ofReal (‖z‖ ^ (-(1 : ℝ)) * Real.exp (-(1 * ‖z‖))) := by
    intro z
    by_cases hz : z ∈ openSquare a L
    · rw [majorant, indicator_of_mem hz, indicator_of_mem hz,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_neg_one, one_mul]
      have h0 : 0 ≤ ‖z‖⁻¹ := by positivity
      rcases le_total 1 ‖z‖ with h1 | h1
      · have h2 : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        have h3 : 0 ≤ 3 * β * (‖z‖⁻¹ * Real.exp (-‖z‖)) := by positivity
        nlinarith
      · have h2 : 1 ≤ 3 * Real.exp (-‖z‖) := by
          have h4 : Real.exp (-1) ≤ Real.exp (-‖z‖) := Real.exp_le_exp.2 (by linarith)
          have h5 : 1 / 3 ≤ Real.exp (-1) := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
          linarith
        have h3 : β * ‖z‖⁻¹ * 1 ≤ β * ‖z‖⁻¹ * (3 * Real.exp (-‖z‖)) := by gcongr
        nlinarith
    · rw [majorant, indicator_of_notMem hz]; exact zero_le
  calc _ ≤ ∫⁻ z, ((openSquare a L).indicator (fun _ => ENNReal.ofReal (α + β)) z +
        ENNReal.ofReal (3 * β) * ENNReal.ofReal (‖z‖ ^ (-(1 : ℝ)) * Real.exp (-(1 * ‖z‖)))) :=
        lintegral_mono hp
    _ = ENNReal.ofReal (α + β) * ENNReal.ofReal L ^ 2 + ENNReal.ofReal (3 * β) *
        ENNReal.ofReal c₁ := by
      rw [lintegral_add_left
          (measurable_const.indicator (Norms.isOpen_openSquare a L).measurableSet),
        lintegral_indicator_const (Norms.isOpen_openSquare a L).measurableSet,
        Hoelder.volume_openSquare, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => by positivity)]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
      nlinarith [mul_nonneg hβ hc0, mul_nonneg hα hc0,
        mul_nonneg (mul_nonneg hβ hc0) (sub_nonneg.2 hL2),
        mul_nonneg (mul_nonneg hα hc0) (sub_nonneg.2 hL2)]

theorem mem_square_sub {a y y' : Plane} {l l' : ℝ} (hy : y ∈ openSquare 0 l)
    (hy' : y' ∈ openSquare 0 l') : y + a - y' ∈ openSquare a (l + l') := by
  intro i
  have h1 := hy i
  have h2 := hy' i
  simp only [PiLp.zero_apply, sub_zero] at h1 h2
  have e : (y + a - y') i - a i = y i - y' i := by simp; ring
  rw [e]
  calc |y i - y' i| ≤ |y i| + |y' i| := abs_sub _ _
    _ < _ := by linarith

/-- The convolution of a function supported in the square of side three with a kernel bounded by the
majorant, in `L²` of the square `U`. The constant is universal. -/
theorem exists_conv_le : ∃ c : ℝ, 0 < c ∧ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane → E) (u : Plane → ℝ) (a : Plane) (l α β : ℝ), 1 ≤ l → 0 ≤ α → 0 ≤ β →
    AEStronglyMeasurable u volume → (∀ x ∉ openSquare 0 3, u x = 0) →
    (∀ z ∈ openSquare a (l + 3), z ≠ 0 → ‖F z‖ ≤ α + β * ‖z‖⁻¹) →
    ∀ f : Plane → E, AEStronglyMeasurable f (volume.restrict (openSquare 0 l)) →
      (∀ᵐ y ∂volume.restrict (openSquare 0 l), f y = ∫ y', u y' • F (y + a - y')) →
      eLpNorm f 2 (volume.restrict (openSquare 0 l)) ≤
        ENNReal.ofReal (c * (α + β) * l ^ 2) * eLpNorm u 2 volume := by
  obtain ⟨c, hc, hm⟩ := exists_majorant_le
  refine ⟨16 * c, by positivity, fun E _ _ F u a l α β hl hα hβ hu hu0 hF f hf hfe => ?_⟩
  obtain ⟨g, hg, hgu⟩ : ∃ g : Plane → ℝ≥0∞, Measurable g ∧ (fun x => ‖u x‖ₑ) =ᵐ[volume] g :=
    ⟨_, hu.enorm.measurable_mk, hu.enorm.ae_eq_mk⟩
  have hU := (Norms.isOpen_openSquare 0 l).measurableSet
  have h2 : ∀ {G : Type} [NormedAddCommGroup G] (h : Plane → G) (μ : Measure Plane),
      AEStronglyMeasurable h μ → eLpNorm h 2 μ = (∫⁻ x, ‖h x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) :=
    fun h μ hh => by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hh]
      norm_num
  have h3 : ∀ y ∈ openSquare 0 l, f y = ∫ y', u y' • F (y + a - y') →
      ‖f y‖ₑ ≤ ∫⁻ y', majorant a (l + 3) α β (y + a - y') * g y' := by
    intro y hy e
    rw [e]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    have h0 : ∀ᵐ y' : Plane, y' ≠ y + a := by simp [ae_iff]
    filter_upwards [hgu, h0] with y' h4 h5
    rw [enorm_smul, ← h4, mul_comm]
    by_cases hy' : y' ∈ openSquare 0 3
    · gcongr
      have h6 := mem_square_sub (a := a) hy hy'
      rw [majorant, indicator_of_mem h6, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hF _ h6 (sub_ne_zero.2 h5.symm))
    · simp [hu0 y' hy']
  rw [h2 f _ hf, h2 u _ hu]
  have h7 : ∫⁻ y in openSquare 0 l, ‖f y‖ₑ ^ 2 ≤
      ∫⁻ x, (∫⁻ y', majorant a (l + 3) α β (x - y') * g y') ^ 2 := by
    calc _ ≤ ∫⁻ y in openSquare 0 l,
          (∫⁻ y', majorant a (l + 3) α β (y + a - y') * g y') ^ 2 := by
          refine lintegral_mono_ae ?_
          filter_upwards [hfe, ae_restrict_mem hU] with y h8 hy
          gcongr
          exact h3 y hy h8
      _ ≤ ∫⁻ y, (∫⁻ y', majorant a (l + 3) α β (y + a - y') * g y') ^ 2 :=
          setLIntegral_le_lintegral _ _
      _ = _ := lintegral_add_right_eq_self
          (fun x => (∫⁻ y', majorant a (l + 3) α β (x - y') * g y') ^ 2) a
  have h9 : ∫⁻ y, g y ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 :=
    lintegral_congr_ae (hgu.mono fun x hx => by dsimp only at hx ⊢; rw [← hx])
  calc _ ≤ ((∫⁻ z, majorant a (l + 3) α β z) ^ 2 * ∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
        gcongr
        exact h7.trans ((lintegral_young_sq (measurable_majorant _ _ _ _) hg).trans_eq (by rw [h9]))
    _ = (∫⁻ z, majorant a (l + 3) α β z) * (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num
    _ ≤ _ := by
        gcongr
        refine (hm a (l + 3) α β (by linarith) hα hβ).trans (ENNReal.ofReal_le_ofReal ?_)
        have h10 : (l + 3) ^ 2 ≤ 16 * l ^ 2 := by nlinarith
        calc _ ≤ c * (α + β) * (16 * l ^ 2) := by gcongr
          _ = _ := by ring

end PlanarDrift.FlowBonds
