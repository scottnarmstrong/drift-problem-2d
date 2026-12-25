module

public import PlanarDrift.Proofs.Density.Averages.KernelBounds
public import PlanarDrift.Proofs.Closing.Model1

/-! `Density.KernelSum`, §10.4: `r 𝐞_r(x)` and `k_r(x)` are integrals of `ηρb` against kernels
with decay; each dyadic annulus is divided into squares, in which the averages of `ηρb` are bounded
by `averageBound`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensAv

lemma latticePoint_injective : Function.Injective latticePoint := fun k k' h => by
  funext i
  have h1 := congrArg (fun v : Plane => v i) h
  simpa [latticePoint] using h1

/-- The side `s'` of the squares in the annulus with the number `k`. -/
@[expose] noncomputable def side (r : ℝ) (k : ℤ) : ℝ := min (2 ^ k) r / 2

/-- The number of squares in one direction. -/
@[expose] noncomputable def steps (r : ℝ) (k : ℤ) : ℕ := ⌈8 * 2 ^ k / side r k⌉₊

/-- The centres of the squares, without `x`. -/
@[expose] noncomputable def ringCentres (r : ℝ) (k : ℤ) : Finset Plane :=
  (box (steps r k)).image fun j => (side r k / 2) • latticePoint j

lemma side_pos {r : ℝ} (hr : 0 < r) (k : ℤ) : 0 < side r k := by
  have : (0 : ℝ) < 2 ^ k := by positivity
  exact half_pos (lt_min this hr)

lemma side_le_zpow {r : ℝ} (k : ℤ) : side r k ≤ 2 ^ k := by
  have h1 : (0 : ℝ) < 2 ^ k := by positivity
  have h2 : min ((2 : ℝ) ^ k) r ≤ 2 ^ k := min_le_left _ _
  rw [side]; linarith

lemma side_le {r : ℝ} (hr : 0 < r) (k : ℤ) : side r k ≤ r := by
  have h2 : min ((2 : ℝ) ^ k) r ≤ r := min_le_right _ _
  rw [side]; linarith

lemma card_ringCentres_le {r : ℝ} (hr : 0 < r) (k : ℤ) :
    ((ringCentres r k).card : ℝ) ≤ 1225 * (1 + 2 ^ k / r) ^ 2 := by
  have hs : (0 : ℝ) < 2 ^ k := by positivity
  have hs' := side_pos hr k
  have h1 : (2 : ℝ) ^ k / side r k ≤ 2 * (1 + 2 ^ k / r) := by
    rw [div_le_iff₀ hs', side]
    rcases le_total ((2 : ℝ) ^ k) r with h | h
    · rw [min_eq_left h]
      have : 0 ≤ (2 : ℝ) ^ k / r * 2 ^ k := by positivity
      linarith
    · rw [min_eq_right h]
      have : (2 : ℝ) ^ k / r * r = 2 ^ k := by field_simp
      linarith
  have h2 : (steps r k : ℝ) ≤ 17 * (1 + 2 ^ k / r) := by
    have h3 := (Nat.ceil_lt_add_one (a := 8 * 2 ^ k / side r k) (by positivity)).le
    have h4 : 8 * (2 : ℝ) ^ k / side r k = 8 * (2 ^ k / side r k) := by ring
    have h5 : 0 ≤ (2 : ℝ) ^ k / r := by positivity
    rw [steps]
    linarith
  have h6 : ((ringCentres r k).card : ℝ) ≤ (2 * steps r k + 1) ^ 2 := by
    have : (ringCentres r k).card ≤ (2 * steps r k + 1) ^ 2 :=
      Finset.card_image_le.trans (card_box _).le
    exact_mod_cast this
  have h5 : 0 ≤ (2 : ℝ) ^ k / r := by positivity
  calc _ ≤ _ := h6
    _ ≤ (35 * (1 + 2 ^ k / r)) ^ 2 := by gcongr; linarith
    _ = _ := by ring

/-- The bound for one kernel, §10.4. -/
theorem exists_kernel_sum (hAv : Density.AverageBound.Stmt) (C : ℝ) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (η r : ℝ) (b K : Plane → Plane) (x : Plane), 0 < η → 0 < r →
      Measurable b → (∀ x, ‖b x‖ ≤ 1) → IsDecayKernel C r K →
      ENNReal.ofReal |∫ y, ⟪K (y - x), (η * density η b r y) • b y⟫| ≤
        ENNReal.ofReal C' * ∑' k : ℤ, ENNReal.ofReal (Real.exp (-(2 ^ k / (4 * r)))) *
          ∑ ζ ∈ ringCentres r k, ENNReal.ofReal (averageBound η b (side r k) (x + ζ)) *
            (1 + avgNorm 4 (x + ζ) (3 * side r k) (density η b r)) := by
  obtain ⟨χ, hχ, hχ0, hsum⟩ : ∃ χ : Plane → ℝ, IsTest {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2} χ ∧
      (∀ x, 0 ≤ χ x) ∧ ∀ x ≠ 0, ∑ᶠ j : ℤ, χ ((2 : ℝ) ^ (-j) • x) = 1 := by
    obtain ⟨χ, h⟩ := Bg.DyadicPartition.proof
    exact ⟨χ, by tauto, by tauto, by tauto⟩
  obtain ⟨M, hM, hring⟩ := exists_ring_bound hχ
  obtain ⟨K₀, hK₀, hint⟩ := exists_abs_integral_le hAv
  refine ⟨K₀ * M * C, by positivity, fun η r b K x hη hr hb hb1 hK => ?_⟩
  obtain ⟨Cρ, -, hρ⟩ := Gauge.Density.proof (η * r)
  obtain ⟨hρc, hρb, -⟩ := hρ η r b hη.le hr le_rfl hb hb1
  set ρ := density η b r with hρd
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => GaugeLemmas.density_nonneg η b r y
  have hF : Integrable fun y => ⟪K (y - x), (η * ρ y) • b y⟫ := by
    have h1 : Integrable fun y => K (y - x) := hK.integrable.comp_sub_right x
    have hm : Measurable fun y => (η * ρ y) • b y := (hρc.measurable.const_mul η).smul hb
    refine (h1.norm.mul_const (η * Cρ)).mono' (h1.1.inner hm.aestronglyMeasurable)
      (.of_forall fun y => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    have := hρ0 y
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ η * ρ y * 1 := by gcongr; exact hb1 y
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hρb y).2 hη.le
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_tsum hχ hχ0 hsum hF x).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  set s : ℝ := 2 ^ k with hs
  have hs0 : 0 < s := by positivity
  have hs' := side_pos hr k
  have hs's : side r k ≤ s := side_le_zpow k
  have hs'r : side r k ≤ r := side_le hr k
  set E := Real.exp (-(s / (4 * r))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  obtain ⟨hHc, hHb⟩ := hring C r K k hC hr hK
  set H : Plane → Plane := fun w => χ (((2 : ℝ) ^ (k + 1))⁻¹ • w) • K w with hH
  have h1 := hint η (side r k) (M * C * s⁻¹ * E) 1 (steps r k) b (fun y => H (y - x)) x ρ hη.le hs'
    (by positivity) hb hb1 (hHc.comp (by fun_prop)) (fun i hi y => ?_) (fun y hy i => ?_)
    (fun j _ => ⟨(side r k / r) ^ 2, ⟨by positivity, ?_⟩,
      hAv.2.1 η (side r k) r b _ hη hs' hs'r hb hb1⟩)
  · have h2 : ∫ y, χ (((2 : ℝ) ^ (k + 1))⁻¹ • (y - x)) * ⟪K (y - x), (η * ρ y) • b y⟫ =
        ∫ y, ⟪H (y - x), (η * ρ y) • b y⟫ := by
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [hH, real_inner_smul_left]
    rw [h2, Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    have hpos : ∀ j ∈ box (steps r k), 0 ≤ K₀ * (M * C * s⁻¹ * E) * side r k *
        (averageBound η b (side r k) (centre x (side r k) j) *
          ((avgNorm 4 (centre x (side r k) j) (3 * side r k) ρ).toReal + |1|)) := fun j _ => by
      have := averageBound_nonneg η b (side r k) (centre x (side r k) j)
      positivity
    rw [ringCentres, Finset.sum_image fun j _ j' _ h => latticePoint_injective
      (smul_right_injective _ (half_pos hs').ne' h),
      ENNReal.ofReal_sum_of_nonneg hpos, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (N := ℝ≥0∞) fun j _ => ?_
    beta_reduce
    rw [centre_def]
    set z := x + (side r k / 2) • latticePoint j
    have h3 := averageBound_nonneg η b (side r k) z
    rw [abs_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h3]
    have h4 : K₀ * (M * C * s⁻¹ * E) * side r k ≤ K₀ * M * C * E := by
      calc _ = K₀ * M * C * E * (s⁻¹ * side r k) := by ring
        _ ≤ K₀ * M * C * E * (s⁻¹ * s) := by gcongr
        _ = _ := by rw [inv_mul_cancel₀ hs0.ne', mul_one]
    have h5 : ENNReal.ofReal ((avgNorm 4 z (3 * side r k) ρ).toReal + 1) ≤
        1 + avgNorm 4 z (3 * side r k) ρ := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_one, add_comm]
      gcongr
      exact ENNReal.ofReal_toReal_le
    rw [← mul_assoc (ENNReal.ofReal (K₀ * M * C)),
      ← ENNReal.ofReal_mul (p := K₀ * M * C) (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h4) (mul_le_mul' le_rfl h5)
  · rw [iteratedFDeriv_comp_sub]
    refine le_trans ?_ (hHb i hi (y - x))
    gcongr
  · have h2 : y - x ∈ tsupport fun w : Plane => χ (((2 : ℝ) ^ (k + 1))⁻¹ • w) := by
      refine subset_tsupport _ fun h => hy ?_
      simp only [hH, h, zero_smul]
    have h3 := (ring_facts hχ k h2).2
    have h4 := PiLp.norm_apply_le (y - x) i
    rw [Real.norm_eq_abs, PiLp.sub_apply] at h4
    have h5 : 8 * s / side r k ≤ steps r k := Nat.le_ceil _
    rw [div_le_iff₀ hs'] at h5
    linarith
  · have : side r k / r ≤ 1 := (div_le_one hr).2 hs'r
    exact pow_le_one₀ (by positivity) this

/-- (3.1), §3.1: the representations of `r 𝐞_r` and of `k_r`. -/
theorem gauge_representation {η r : ℝ} {b : Plane → Plane} (hη : 0 < η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (x : Plane) :
    (∀ i : Fin 2, (r • residual η b r x) i =
      ∫ y, ⟪(r⁻¹ * yukawa (r ^ 2)⁻¹ (y - x)) • EuclideanSpace.single i (1 : ℝ),
        (η * density η b r y) • b y⟫) ∧
    stream η b r x = -∫ y, ⟪rot (∇ (yukawa (r ^ 2)⁻¹) (y - x)), (η * density η b r y) • b y⟫ := by
  obtain ⟨C, -, hρ⟩ := Gauge.Density.proof (η * r)
  obtain ⟨hρc, hρb, -⟩ := hρ η r b hη.le hr le_rfl hb hb1
  have hρC := fun y => (hρb y).2
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  constructor
  · intro i
    rw [PiLp.smul_apply, GaugeLemmas.residual_apply Bg.YukawaBasic.proof hr hη.le hρc.measurable hρC
      hb hb1, GaugeLemmas.conv, smul_eq_mul, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have e : r * (r ^ 2)⁻¹ = r⁻¹ := by field_simp
    simp only
    rw [e, ← Kernels.yukawa_neg _ (y - x), neg_sub, GaugeLemmas.cur, real_inner_smul_left,
      real_inner_smul_right, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul]
    ring
  · rw [(GaugeLemmas.residual_facts Bg.YukawaBasic.proof Bg.YukawaConv.proof hr hη.le hρc.measurable
      hρC hb hb1).2.2 x]
    have hg : ∀ i j : Fin 2, ∇ (GaugeLemmas.conv (r ^ 2)⁻¹ (GaugeLemmas.cur η b r i)) x j =
          ∫ y, GaugeLemmas.cur η b r i y * ∇ (yukawa (r ^ 2)⁻¹) (x - y) j ∧
        Integrable fun y => GaugeLemmas.cur η b r i y * ∇ (yukawa (r ^ 2)⁻¹) (x - y) j := by
      intro i j
      have hm := (GaugeLemmas.measurable_cur hρc.measurable hb i).aestronglyMeasurable (μ := volume)
      have hB := fun w => GaugeLemmas.abs_cur_le hη.le hρC hb1 i w
      have hI : Integrable fun y => GaugeLemmas.cur η b r i y • ∇ (yukawa (r ^ 2)⁻¹) (x - y) :=
        ((Kernels.integrable_gradient_yukawa hθ).comp_sub_left x).bdd_smul (η * C) hm
          (.of_forall hB)
      have h3 := (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).integral_comp_comm hI
      refine ⟨?_, (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).integrable_comp hI⟩
      rw [GaugeLemmas.gradient_conv Bg.YukawaConv.proof hθ hm (.of_forall hB)]
      exact h3.symm
    rw [(hg 1 0).1, (hg 0 1).1, ← integral_sub (hg 1 0).2 (hg 0 1).2, ← integral_neg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    rw [← neg_sub x y, Res.gradient_yukawa_neg, real_inner_smul_right, Spaces.inner_rot]
    simp only [GaugeLemmas.cur, PiLp.neg_apply]
    ring

end DensAv

open DensAv

/-- `u.s910.kernel`, §10.4. -/
theorem Density.KernelSum.proof_of (hAv : Density.AverageBound.Stmt) : Density.KernelSum.Stmt := by
  obtain ⟨C₁, hC₁, hK₁⟩ := exists_isDecayKernel_yukawa
  obtain ⟨C₂, hC₂, hK₂⟩ := exists_isDecayKernel_rot
  obtain ⟨D₁, hD₁, h₁⟩ := exists_kernel_sum hAv C₁ hC₁
  obtain ⟨D₂, hD₂, h₂⟩ := exists_kernel_sum hAv C₂ hC₂
  refine ⟨2 * D₁ + D₂ + 1225, by positivity, fun r hr => ⟨ringCentres r, fun k => ?_,
    fun η b x hη hb hb1 => ?_⟩⟩
  · refine (card_ringCentres_le hr k).trans ?_
    gcongr
    linarith
  obtain ⟨he, hk⟩ := gauge_representation hη hr hb hb1 x
  have a := fun i => h₁ η r b _ x hη hr hb hb1 (hK₁ r hr i)
  have a' := h₂ η r b _ x hη hr hb hb1 (hK₂ r hr)
  simp only [← he] at a
  rw [← abs_neg, ← hk] at a'
  change _ ≤ _ * ∑' k : ℤ, _ * ∑ ζ ∈ ringCentres r k,
    ENNReal.ofReal (averageBound η b (side r k) (x + ζ)) *
      (1 + avgNorm 4 (x + ζ) (3 * side r k) (density η b r))
  set S := ∑' k : ℤ, ENNReal.ofReal (Real.exp (-(2 ^ k / (4 * r)))) * ∑ ζ ∈ ringCentres r k,
    ENNReal.ofReal (averageBound η b (side r k) (x + ζ)) *
      (1 + avgNorm 4 (x + ζ) (3 * side r k) (density η b r))
  have h3 : ‖r • residual η b r x‖ ≤ |(r • residual η b r x) 0| + |(r • residual η b r x) 1| := by
    have e : r • residual η b r x = EuclideanSpace.single 0 ((r • residual η b r x) 0) +
        EuclideanSpace.single 1 ((r • residual η b r x) 1) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp only [PiLp.norm_single, Real.norm_eq_abs]
  calc _ ≤ ENNReal.ofReal (|(r • residual η b r x) 0| + |(r • residual η b r x) 1| +
        |stream η b r x|) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal |(r • residual η b r x) 0| + ENNReal.ofReal |(r • residual η b r x) 1| +
        ENNReal.ofReal |stream η b r x| := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal D₁ * S + ENNReal.ofReal D₁ * S + ENNReal.ofReal D₂ * S := by
        gcongr
        exacts [a 0, a 1]
    _ = ENNReal.ofReal (2 * D₁ + D₂) * S := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), two_mul,
          ENNReal.ofReal_add (by positivity) (by positivity)]
        ring
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end PlanarDrift
