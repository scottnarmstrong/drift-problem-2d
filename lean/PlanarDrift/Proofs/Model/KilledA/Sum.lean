module

public import PlanarDrift.Proofs.Model.KilledA.Fam

/-! The sums `u = ∑ⱼ (m B 1_K)ʲ B g` as solutions in the plane of the equation with the mass
`θ + m 1_{ℝ²∖K}`, with bounds which do not depend on `m`, if the kernel has a majorant (choice 3 of
). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

open DirichletAux

variable {α β H : ℝ} {b : Plane → Plane}

/-- The inequality of Cauchy and Schwarz. -/
theorem sq_lintegral_mul_le {ι : Type*} [MeasurableSpace ι] {κ : Measure ι} {f g : ι → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂κ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂κ) * ∫⁻ x, g x ^ 2 ∂κ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq κ Real.HolderConjugate.two_two hf.aemeasurable
    hg.aemeasurable
  have h2 := pow_le_pow_left' h 2
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h2
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

theorem le_of_sq_le_sq {a c : ℝ≥0∞} (h : a ^ 2 ≤ c ^ 2) : a ≤ c :=
  le_of_not_gt fun h1 => (ENNReal.pow_lt_pow_left two_ne_zero h1).not_ge h

/-- `h * g` at a point. -/
@[expose] noncomputable def conv (h g : Plane → ℝ≥0∞) (x : Plane) : ℝ≥0∞ := ∫⁻ y, h (x - y) * g y

theorem measurable_conv {h g : Plane → ℝ≥0∞} (hh : Measurable h) (hg : Measurable g) :
    Measurable (conv h g) :=
  Measurable.lintegral_prod_right' (f := fun p : Plane × Plane => h (p.1 - p.2) * g p.2)
    ((hh.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd))

theorem conv_sq_le {h g : Plane → ℝ≥0∞} (hh : Measurable h) (hg : Measurable g) (x : Plane) :
    conv h g x ^ 2 ≤ (∫⁻ y, h y ^ 2) * ∫⁻ y, g y ^ 2 := by
  refine (sq_lintegral_mul_le (hh.comp (measurable_const.sub measurable_id)) hg).trans_eq ?_
  rw [← lintegral_sub_left_eq_self (fun y => h y ^ 2) x]
  rfl

/-- Young's inequality for `L¹ * L²`. -/
theorem lintegral_conv_sq_le {h g : Plane → ℝ≥0∞} (hh : Measurable h) (hg : Measurable g) :
    ∫⁻ x, conv h g x ^ 2 ≤ (∫⁻ y, h y) ^ 2 * ∫⁻ y, g y ^ 2 := by
  have h1 : ∀ x, conv h g x ^ 2 ≤ (∫⁻ y, h y) * ∫⁻ y, h (x - y) * g y ^ 2 := fun x => by
    have hm : Measurable fun y => h (x - y) := hh.comp (measurable_const.sub measurable_id)
    have h2 := sq_lintegral_mul_le (κ := volume.withDensity fun y => h (x - y))
      (f := fun _ => 1) (g := g) measurable_const hg
    simp only [one_mul, one_pow] at h2
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hg,
      lintegral_withDensity_eq_lintegral_mul _ hm measurable_const,
      lintegral_withDensity_eq_lintegral_mul _ hm (hg.pow_const 2)] at h2
    simp only [Pi.mul_apply, mul_one, lintegral_sub_left_eq_self] at h2
    exact h2
  have hm : Measurable fun p : Plane × Plane => h (p.1 - p.2) * g p.2 ^ 2 :=
    (hh.comp (measurable_fst.sub measurable_snd)).mul ((hg.comp measurable_snd).pow_const 2)
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul _ hm.lintegral_prod_right', lintegral_lintegral_swap hm.aemeasurable,
    sq, mul_assoc]
  refine mul_le_mul_right (le_of_eq ?_) _
  have h3 : ∀ y, ∫⁻ x, h (x - y) * g y ^ 2 = (∫⁻ x, h x) * g y ^ 2 := fun y => by
    have hm : Measurable fun x => h (x - y) := hh.comp (measurable_id.sub measurable_const)
    rw [lintegral_mul_const _ hm, lintegral_sub_right_eq_self h y]
  simp only [h3]
  exact lintegral_const_mul _ (hg.pow_const 2)

theorem IsData.lintegral_sq {g : Plane → ℝ} (hg : IsData g) :
    ∫⁻ y, ENNReal.ofReal (g y) ^ 2 = ENNReal.ofReal (∫ y, g y ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg.memLp.integrable_sq (.of_forall fun x => sq_nonneg _)]
  exact lintegral_congr fun y => by rw [ENNReal.ofReal_pow (hg.nonneg y)]

/-- The mass `θ + m 1_{ℝ²∖K}`. -/
@[expose] noncomputable def mass (θ m : ℝ) (K : Set Plane) (x : Plane) : ℝ :=
  θ + Kᶜ.indicator (fun _ => m) x

theorem measurable_mass {θ m : ℝ} {K : Set Plane} (hK : MeasurableSet K) :
    Measurable (mass θ m K) := measurable_const.add (measurable_const.indicator hK.compl)

theorem abs_mass_le {θ m : ℝ} (K : Set Plane) (hθ : 0 ≤ θ) (hm : 0 ≤ m) (x : Plane) :
    |mass θ m K x| ≤ θ + m := by
  by_cases hx : x ∈ K <;> simp [mass, hx, abs_of_nonneg, hθ, hm, add_nonneg]

/-- The solution given by the sum of the series, with uniform bounds. -/
theorem IsFam.exists_tot {k : ℝ → Plane → Plane → ℝ≥0∞} (hk : IsFam α β H b k) {θ m : ℝ}
    {K : Set Plane} (hK : MeasurableSet K) (hθ : 0 ≤ θ) (hm : 0 < m) (hH : 16 * H ^ 2 ≤ m)
    (hm1 : 2 * H ^ 2 + 2 ≤ m)
    {h : Plane → ℝ≥0∞} (hh : Measurable h) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : ∫⁻ y, h y ≤ ENNReal.ofReal C₁) (h2 : ∫⁻ y, h y ^ 2 ≤ ENNReal.ofReal (C₂ ^ 2))
    {g : Plane → ℝ} (hg : IsData g)
    (hb : ∀ᵐ x, x ∈ K → tot (k (θ + m)) (ENNReal.ofReal m) K (fun y => ENNReal.ofReal (g y)) x ≤
      conv h (fun y => ENNReal.ofReal (g y)) x) :
    ∃ u p, IsData u ∧ Continuous u ∧
      (∀ x, tot (k (θ + m)) (ENNReal.ofReal m) K (fun y => ENNReal.ofReal (g y)) x =
        ENNReal.ofReal (u x)) ∧ IsH10 univ u p ∧ Eqn univ α β b (mass θ m K) g 0 u p ∧
      (∀ᵐ x, x ∈ K → u x ≤ C₂ * √(∫ y, g y ^ 2)) ∧
      (∫ x, u x ^ 2) + ∫ x, ‖p x‖ ^ 2 ≤ (1 + (4 * H ^ 2 + 4) * C₁ ^ 2) * ∫ y, g y ^ 2 := by
  have hΛ : 0 < θ + m := by linarith
  have hHΛ : 16 * H ^ 2 ≤ θ + m := by linarith
  have hkm := hk.meas _ hΛ hHΛ
  set g' : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (g y) with hg'
  have hgm : Measurable g' := hg.meas.ennreal_ofReal
  set G := ∫ y, g y ^ 2 with hG
  have hG0 : 0 ≤ G := integral_nonneg fun x => sq_nonneg _
  set T := tot (k (θ + m)) (ENNReal.ofReal m) K g' with hT
  have hTm : Measurable T := measurable_tot hkm hK hgm
  set c := C₂ * √G with hc
  have hc0 : 0 ≤ c := by positivity
  have hTc : ∀ᵐ x, x ∈ K → T x ≤ ENNReal.ofReal c := by
    filter_upwards [hb] with x hx hxK
    refine (hx hxK).trans ?_
    refine le_of_sq_le_sq ((conv_sq_le hh hgm x).trans
      ((mul_le_mul' h2 hg.lintegral_sq.le).trans_eq ?_))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hc0, hc, mul_pow,
      Real.sq_sqrt hG0]
  have hTi : ∫⁻ x in K, T x ^ 2 ≤ ENNReal.ofReal (C₁ ^ 2 * G) := by
    calc ∫⁻ x in K, T x ^ 2 ≤ ∫⁻ x in K, conv h g' x ^ 2 := by
          refine lintegral_mono_ae ((ae_restrict_iff' hK).2 (hb.mono fun x hx hxK => ?_))
          exact pow_le_pow_left' (hx hxK) 2
      _ ≤ ∫⁻ x, conv h g' x ^ 2 := setLIntegral_le_lintegral _ _
      _ ≤ _ := lintegral_conv_sq_le hh hgm
      _ ≤ ENNReal.ofReal C₁ ^ 2 * ENNReal.ofReal G :=
          mul_le_mul' (pow_le_pow_left' h1 2) hg.lintegral_sq.le
      _ = _ := by rw [← ENNReal.ofReal_pow hC₁, ← ENNReal.ofReal_mul (by positivity)]
  -- the function on `K`
  set w : Plane → ℝ := fun x => (min (K.indicator T x) (ENNReal.ofReal c)).toReal with hw
  have hwtop : ∀ x, min (K.indicator T x) (ENNReal.ofReal c) ≠ ∞ := fun x =>
    ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have hwe : ∀ x, ENNReal.ofReal (w x) = min (K.indicator T x) (ENNReal.ofReal c) := fun x =>
    ENNReal.ofReal_toReal (hwtop x)
  have hwae : ∀ᵐ x, ENNReal.ofReal (w x) = K.indicator T x := by
    filter_upwards [hTc] with x hx
    rw [hwe, min_eq_left]
    exact indicator_apply_le' hx fun _ => zero_le
  have hwm : Measurable w := ((hTm.indicator hK).min measurable_const).ennreal_toReal
  have hw2 : ∫⁻ x, ENNReal.ofReal (w x) ^ 2 ≤ ENNReal.ofReal (C₁ ^ 2 * G) := by
    refine le_trans (le_of_eq ?_) hTi
    rw [← lintegral_indicator hK]
    refine lintegral_congr_ae (hwae.mono fun x hx => ?_)
    simp only [hx]
    by_cases hxK : x ∈ K <;> simp [hxK]
  have hw0 : ∀ x, 0 ≤ w x := fun _ => ENNReal.toReal_nonneg
  have hwd : IsData w := by
    refine ⟨hwm, hw0, ⟨c, fun x => ENNReal.toReal_le_of_le_ofReal hc0 (min_le_right _ _)⟩,
      ?_⟩
    change eLpNorm w 2 volume < ∞
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hwm.aestronglyMeasurable]
    refine lt_of_le_of_lt (le_of_eq ?_) (hw2.trans_lt ENNReal.ofReal_lt_top)
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_of_nonneg (hw0 x)]
    simp
  have hwsq : ∫ x, w x ^ 2 ≤ C₁ ^ 2 * G := by
    have := hwd.lintegral_sq ▸ hw2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  -- the equation
  have hgw : IsData fun x => g x + m * w x := by
    obtain ⟨Cg, hCg⟩ := hg.bdd
    obtain ⟨Cw, hCw⟩ := hwd.bdd
    exact ⟨hg.meas.add (hwm.const_mul m), fun x => add_nonneg (hg.nonneg x)
      (mul_nonneg hm.le (hw0 x)), ⟨Cg + m * Cw, fun x => add_le_add (hCg x)
      (mul_le_mul_of_nonneg_left (hCw x) hm.le)⟩, hg.memLp.add (hwd.memLp.const_mul m)⟩
  obtain ⟨u, p, hu, uc, ue, hu1, hu2⟩ := hk.sol _ hΛ hHΛ _ hgw
  have hTu : ∀ x, T x = ENNReal.ofReal (u x) := fun x => by
    rw [← ue, hT, tot_eq' hkm hK hgm]
    refine lintegral_congr_ae (hwae.mono fun y hy => ?_)
    simp only
    rw [← hT, ← hy, ← ENNReal.ofReal_mul hm.le, ← ENNReal.ofReal_add (hg.nonneg y)
      (mul_nonneg hm.le (hw0 y))]
  have hwu : ∀ᵐ x, w x = K.indicator u x := by
    filter_upwards [hwae] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, hTu] at hx
      rw [indicator_of_mem hxK]
      exact (ENNReal.ofReal_eq_ofReal_iff (hw0 x) (hu.nonneg x)).1 hx
    · rw [indicator_of_notMem hxK] at hx ⊢
      exact le_antisymm (ENNReal.ofReal_eq_zero.1 hx) (hw0 x)
  have L : ∀ {f : Plane → ℝ}, MemLp f 2 volume → MemLp f 2 (volume.restrict univ) :=
    fun h => by simpa using h
  have hΛa : ∀ _ : Plane, |θ + m| ≤ θ + m := fun _ => (abs_of_pos hΛ).le
  have hE : Eqn univ α β b (mass θ m K) g 0 u p := by
    refine (hu2.shift (μ' := mass θ m K) hu1.memLp hu1.gradMemLp (L hgw.memLp) hk.drift_meas
      hk.drift_le measurable_const (measurable_mass hK) hΛa (abs_mass_le K hθ hm.le)).congr ?_
    rw [Measure.restrict_univ]
    filter_upwards [hwu] with x hx
    rw [hx]
    by_cases hxK : x ∈ K <;> simp [mass, hxK]
  refine ⟨u, p, hu, uc, hTu, hu1, hE, ?_, ?_⟩
  · filter_upwards [hTc] with x hx hxK
    have := hx hxK
    rwa [hTu, ENNReal.ofReal_le_ofReal_iff hc0] at this
  · have e := hE.energy hu1 hk.prod hk.alpha_le hk.beta_le hk.drift_meas hk.drift_le
      (measurable_mass hK) (abs_mass_le K hθ hm.le) (L hg.memLp) MemLp.zero
    simp only [Measure.restrict_univ, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, add_zero] at e
    have iu := hu.memLp.integrable_sq
    have iw := hwd.memLp.integrable_sq
    have ig := hg.memLp.integrable_sq
    have i1 : Integrable fun x => g x * u x := hg.memLp.integrable_mul hu.memLp
    have i2 : Integrable fun x => mass θ m K x * u x ^ 2 := by
      refine ((memLp_mass (measurable_mass hK) (abs_mass_le K hθ hm.le)
        hu.memLp).integrable_mul hu.memLp).congr (.of_forall fun x => ?_)
      simp only [Pi.mul_apply]
      ring
    have e1 : ∫ x, g x * u x ≤ (∫ x, g x ^ 2) / 2 + (∫ x, u x ^ 2) / 2 := by
      rw [← integral_div, ← integral_div, ← integral_add (ig.div_const 2) (iu.div_const 2)]
      refine integral_mono i1 ((ig.div_const 2).add (iu.div_const 2)) fun x => ?_
      simp only
      nlinarith [sq_nonneg (g x - u x)]
    have e2 : (2 * H ^ 2 + 2) * ∫ x, u x ^ 2 ≤
        (∫ x, mass θ m K x * u x ^ 2) + (2 * H ^ 2 + 2) * ∫ x, w x ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add i2 (iw.const_mul _)]
      refine integral_mono_ae (iu.const_mul _) (i2.add (iw.const_mul _)) ?_
      filter_upwards [hwu] with x hx
      simp only [hx]
      have h3 := mul_nonneg hθ (sq_nonneg (u x))
      have h4 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (u x))
      by_cases hxK : x ∈ K
      · simp only [mass, mem_compl_iff, hxK, not_true, not_false_eq_true, indicator_of_notMem,
          indicator_of_mem]
        linarith
      · simp only [mass, mem_compl_iff, hxK, not_false_eq_true, indicator_of_notMem,
          indicator_of_mem]
        linarith
    have e3 := mul_le_mul_of_nonneg_left hwsq (by positivity : 0 ≤ 2 * H ^ 2 + 2)
    have e4 : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg fun x => sq_nonneg _
    nlinarith

end PlanarDrift.KilledAux
