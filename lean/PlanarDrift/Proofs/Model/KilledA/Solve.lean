module

public import PlanarDrift.Proofs.Model.KilledA.Limit

/-! Existence and uniqueness in `H¹₀(U)` for right sides in `L²(U)` of any sign, from the double
limit for `𝓛` and for `𝓛*` (§7.1, §8.3). Uniqueness for one operator follows from existence for
the other one by duality, so no maximum principle is needed. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

open DirichletAux

variable {α β H θ : ℝ} {b : Plane → Plane} {U : Set Plane}

/-- All that is used about the kernel `kk` in the open set `U`. -/
structure IsKilled (α β H θ : ℝ) (b : Plane → Plane) (U : Set Plane)
    (kk : Plane → Plane → ℝ≥0∞) : Prop where
  isOpen : IsOpen U
  drift_meas : Measurable b
  drift_le : ∀ x, ‖b x‖ ≤ 1
  meas : Measurable (Function.uncurry kk)
  sol : ∀ W, (W = U ∨ ∃ R : ℕ, W = Metric.ball 0 R) → ∀ g : Plane → ℝ, Measurable g →
    (∀ x, 0 ≤ g x) → MemLp g 2 volume → (∀ x ∉ W, g x = 0) →
    ∃ v p, (∀ x, ap kk (fun y => ENNReal.ofReal (g y)) x = ENNReal.ofReal (v x)) ∧
      (∀ x, 0 ≤ v x) ∧ (∀ x ∉ U, v x = 0) ∧ ContinuousOn v U ∧ IsH10 U v p ∧
      Eqn U α β b (fun _ => θ) g 0 v p

/-- Two solutions of adjoint equations. -/
theorem Eqn.duality (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {f g u v : Plane → ℝ}
    {p q : Plane → Plane} (h : Eqn U α β b (fun _ => θ) f 0 u p)
    (h' : Eqn U β α b (fun _ => θ) g 0 v q) (hu : IsH10 U u p) (hv : IsH10 U v q)
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    ∫ x in U, f x * v x = ∫ x in U, g x * u x := by
  have e := h.isH10 hu.memLp hu.gradMemLp hb hb1 measurable_const (M := |θ|) (fun _ => le_rfl)
    hf MemLp.zero hv
  have e' := h'.isH10 hv.memLp hv.gradMemLp hb hb1 measurable_const (M := |θ|) (fun _ => le_rfl)
    hg MemLp.zero hu
  simp only [Pi.zero_apply, inner_zero_left, sub_zero] at e e'
  rw [← e, ← e']
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_add_left, real_inner_smul_left]
  rw [real_inner_comm (p x) (q x)]
  ring

namespace IsKilled

variable {kk kk' : Plane → Plane → ℝ≥0∞}

private theorem nonpos (hk' : IsKilled β α H θ b U kk') {u : Plane → ℝ}
    {p : Plane → Plane} (hu : IsH10 U u p) (h : Eqn U α β b (fun _ => θ) 0 0 u p) :
    ∀ᵐ x ∂volume.restrict U, u x ≤ 0 := by
  have hUm := hk'.isOpen.measurableSet
  set u₀ := hu.memLp.aestronglyMeasurable.mk u with hu₀
  have hum : Measurable u₀ := hu.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hue : u =ᵐ[volume.restrict U] u₀ := hu.memLp.aestronglyMeasurable.ae_eq_mk
  set g : Plane → ℝ := U.indicator fun x => max (u₀ x) 0 with hg
  have hgm : Measurable g := (hum.max measurable_const).indicator hUm
  have hg0 : ∀ x, 0 ≤ g x := fun x => indicator_nonneg (fun _ _ => le_max_right _ _) x
  have hgL : MemLp g 2 volume := by
    rw [hg, memLp_indicator_iff_restrict hUm]
    exact (hu.memLp.ae_eq hue).mono (hum.max measurable_const).aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  obtain ⟨v, q, -, -, -, -, hv, hvq⟩ := hk'.sol U (.inl rfl) g hgm hg0 hgL
    fun x hx => indicator_of_notMem hx _
  have e := h.duality hk'.drift_meas hk'.drift_le hvq hu hv MemLp.zero (hgL.restrict U)
  simp only [Pi.zero_apply, zero_mul, integral_zero] at e
  have e2 : ∫ x in U, g x ^ 2 = 0 := by
    rw [e]
    refine setIntegral_congr_ae hUm ?_
    filter_upwards [(ae_restrict_iff' hUm).1 hue] with x hx hxU
    rw [hx hxU, hg, indicator_of_mem hxU]
    rcases le_total (u₀ x) 0 with h0 | h0
    · simp [h0]
    · rw [max_eq_left h0, sq]
  have e3 := ae_eq_zero_of_integral_sq (hgL.restrict U) e2.le
  filter_upwards [e3, hue, ae_restrict_mem hUm] with x h1 h2 h3
  rw [Pi.zero_apply, hg, indicator_of_mem h3] at h1
  rw [h2, ← h1]
  exact le_max_left _ _

/-- Uniqueness, by duality. -/
theorem ae_eq_zero (hk' : IsKilled β α H θ b U kk') {u : Plane → ℝ} {p : Plane → Plane}
    (hu : IsH10 U u p) (h : Eqn U α β b (fun _ => θ) 0 0 u p) : u =ᵐ[volume.restrict U] 0 := by
  have h2 : Eqn U α β b (fun _ => θ) 0 0 (-u) (-p) := by
    intro φ hφ
    have e := h φ hφ
    simp only [Pi.zero_apply, inner_zero_left, sub_zero, zero_mul, integral_zero] at e ⊢
    rw [← neg_eq_zero, ← integral_neg, ← e]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.neg_apply, inner_add_left, inner_neg_left, inner_neg_right,
      real_inner_smul_left]
    ring
  filter_upwards [nonpos hk' hu h, nonpos hk' hu.neg h2] with x h1 h2
  exact le_antisymm h1 (by simpa using h2)

theorem unique (hk' : IsKilled β α H θ b U kk') {f u u' : Plane → ℝ} {p p' : Plane → Plane}
    (hf : MemLp f 2 (volume.restrict U)) (hu : IsH10 U u p) (hu' : IsH10 U u' p')
    (h : Eqn U α β b (fun _ => θ) f 0 u p) (h' : Eqn U α β b (fun _ => θ) f 0 u' p') :
    u =ᵐ[volume.restrict U] u' := by
  have e := h.sub h' hu.toIsH1 hu'.toIsH1 hk'.drift_meas hk'.drift_le measurable_const
    (M := |θ|) (fun _ => le_rfl) hf hf MemLp.zero MemLp.zero
  rw [sub_self, sub_self] at e
  exact (hk'.ae_eq_zero (hu.sub hu') e).mono fun x hx => sub_eq_zero.1 hx

/-- The kernel is finite almost everywhere. -/
theorem ae_ne_top (hk : IsKilled α β H θ b U kk) (x : Plane) : ∀ᵐ y, kk x y ≠ ∞ := by
  have h : ∀ R : ℕ, ∀ᵐ y, y ∈ Metric.ball (0 : Plane) R → kk x y ≠ ∞ := fun R => by
    have hB : MeasurableSet (Metric.ball (0 : Plane) R) := measurableSet_ball
    obtain ⟨v, -, hv, -⟩ := hk.sol _ (.inr ⟨R, rfl⟩) ((Metric.ball (0 : Plane) R).indicator 1)
      (measurable_one.indicator hB) (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
      (memLp_indicator_const 2 hB 1 (.inr measure_ball_lt_top.ne))
      fun x hx => indicator_of_notMem hx _
    have h1 : ∫⁻ y in Metric.ball (0 : Plane) R, kk x y ≠ ∞ := by
      have h2 := hv x
      rw [← lintegral_indicator hB]
      refine ne_of_eq_of_ne ?_ (ENNReal.ofReal_ne_top (r := v x))
      rw [← h2]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Metric.ball (0 : Plane) R <;> simp [indicator, hy]
    have h2 := ae_lt_top (hk.meas.of_uncurry_left (x := x)) h1
    exact ((ae_restrict_iff' hB).1 h2).mono fun y hy hyB => (hy hyB).ne
  filter_upwards [ae_all_iff.2 h] with y hy
  obtain ⟨R, hR⟩ := exists_nat_gt ‖y‖
  exact hy R (mem_ball_zero_iff.2 hR)

/-- The kernel vanishes for `y` outside `U`, at every `x`. -/
theorem ae_eq_zero_of_notMem (hk : IsKilled α β H θ b U kk) (hk' : IsKilled β α H θ b U kk')
    (x : Plane) : ∀ᵐ y, y ∉ U → kk x y = 0 := by
  have hUm := hk.isOpen.measurableSet
  have h : ∀ R : ℕ, ∀ᵐ y, y ∈ Metric.ball (0 : Plane) R \ U → kk x y = 0 := fun R => by
    set B := Metric.ball (0 : Plane) R with hBdef
    have hB : MeasurableSet (B \ U) := measurableSet_ball.diff hUm
    obtain ⟨v, p, hv, -, hv0, hvc, hvp, heq⟩ := hk.sol B (.inr ⟨R, rfl⟩) ((B \ U).indicator 1)
      (measurable_one.indicator hB) (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
      (memLp_indicator_const 2 hB 1 (.inr
        ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne))
      fun x hx => indicator_of_notMem (fun h => hx h.1) _
    have h0 := hk'.ae_eq_zero hvp (heq.congr (f' := 0) (by
      filter_upwards [ae_restrict_mem hUm] with y hy
      exact indicator_of_notMem (fun h => h.2 hy) _))
    have h1 : EqOn v 0 U := Measure.eqOn_open_of_ae_eq h0 hk.isOpen hvc continuousOn_const
    have h2 : v x = 0 := by
      by_cases hx : x ∈ U
      · exact h1 hx
      · exact hv0 x hx
    have h3 := hv x
    have hm : Measurable fun y => kk x y * ENNReal.ofReal ((B \ U).indicator 1 y) :=
      hk.meas.of_uncurry_left.mul (measurable_one.indicator hB).ennreal_ofReal
    rw [h2, ENNReal.ofReal_zero, ap, lintegral_eq_zero_iff hm] at h3
    filter_upwards [h3] with y hy hyB
    simpa [indicator_of_mem hyB] using hy
  filter_upwards [ae_all_iff.2 h] with y hy hyU
  obtain ⟨R, hR⟩ := exists_nat_gt ‖y‖
  exact hy R ⟨mem_ball_zero_iff.2 hR, hyU⟩

/-- For nonnegative data, the integral as a Bochner integral. -/
private theorem integral_eq (hk : IsKilled α β H θ b U kk) {g : Plane → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) {x : Plane} {v : ℝ} (hv0 : 0 ≤ v)
    (h : ap kk (fun y => ENNReal.ofReal (g y)) x = ENNReal.ofReal v) :
    Integrable (fun y => (kk x y).toReal * g y) ∧ ∫ y, (kk x y).toReal * g y = v := by
  have hm : Measurable fun y => kk x y * ENNReal.ofReal (g y) :=
    hk.meas.of_uncurry_left.mul hg.ennreal_ofReal
  have hf : ∫⁻ y, kk x y * ENNReal.ofReal (g y) ≠ ∞ := by
    change ap kk _ x ≠ ∞
    rw [h]
    exact ENNReal.ofReal_ne_top
  have e : (fun y => (kk x y).toReal * g y) =
      fun y => (kk x y * ENNReal.ofReal (g y)).toReal := funext fun y => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 y)]
  rw [e]
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hf)]
  change (ap kk _ x).toReal = v
  rw [h, ENNReal.toReal_ofReal hv0]

/-- Existence and uniqueness for right sides in `L²(U)`. -/
theorem solve (hk : IsKilled α β H θ b U kk) (hk' : IsKilled β α H θ b U kk') {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) {u : Plane → ℝ}
    (hu : ∀ x, u x = ∫ y, (kk x y).toReal * f y) :
    (∀ x, Integrable fun y => (kk x y).toReal * f y) ∧ (∀ x ∉ U, u x = 0) ∧ ContinuousOn u U ∧
      ∃ p, IsH10 U u p ∧ Eqn U α β b (fun _ => θ) f 0 u p := by
  have hUm := hk.isOpen.measurableSet
  set f₀ := U.indicator (hf.aestronglyMeasurable.mk f) with hf₀
  have hfm : Measurable f₀ :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator hUm
  have hfe : ∀ᵐ x, x ∈ U → f x = f₀ x := by
    filter_upwards [(ae_restrict_iff' hUm).1 hf.aestronglyMeasurable.ae_eq_mk] with x hx hxU
    rw [hx hxU, hf₀, indicator_of_mem hxU]
  have hfL : MemLp f₀ 2 volume := by
    rw [hf₀, memLp_indicator_iff_restrict hUm]
    exact hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk
  have hf0 : ∀ x ∉ U, f₀ x = 0 := fun x hx => indicator_of_notMem hx _
  have key : ∀ s : ℝ, |s| ≤ 1 → ∃ v p, (∀ x, 0 ≤ v x) ∧
      (∀ x, Integrable (fun y => (kk x y).toReal * max (s * f₀ y) 0) ∧
        ∫ y, (kk x y).toReal * max (s * f₀ y) 0 = v x) ∧ (∀ x ∉ U, v x = 0) ∧
      ContinuousOn v U ∧ IsH10 U v p ∧
      MemLp (fun y => max (s * f₀ y) 0) 2 (volume.restrict U) ∧
      Eqn U α β b (fun _ => θ) (fun y => max (s * f₀ y) 0) 0 v p := by
    intro s hs
    have hm : Measurable fun y => max (s * f₀ y) 0 := (hfm.const_mul s).max measurable_const
    have h0 : ∀ y, 0 ≤ max (s * f₀ y) 0 := fun _ => le_max_right _ _
    have hL : MemLp (fun y => max (s * f₀ y) 0) 2 volume :=
      hfL.mono hm.aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (h0 x)]
        refine max_le ((le_abs_self _).trans ?_) (norm_nonneg _)
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hs)
    obtain ⟨v, p, hv, hv0, h1, h2, h3, h4⟩ := hk.sol U (.inl rfl) _ hm h0 hL
      fun x hx => by simp [hf0 x hx]
    exact ⟨v, p, hv0, fun x => integral_eq hk hm h0 (hv0 x) (hv x), h1, h2, h3,
      hL.restrict U, h4⟩
  obtain ⟨v, p, -, hv, hv0, hvc, hvp, hvL, hveq⟩ := key 1 (by simp)
  obtain ⟨w, q, -, hw, hw0, hwc, hwp, hwL, hweq⟩ := key (-1) (by simp)
  have hsplit : ∀ y, f₀ y = max (1 * f₀ y) 0 + (-1) * max (-1 * f₀ y) 0 := fun y => by
    rcases le_total (f₀ y) 0 with h | h
    · rw [one_mul, max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [one_mul, max_eq_left h, max_eq_right (by linarith)]
      ring
  have hae : ∀ x, (fun y => (kk x y).toReal * max (1 * f₀ y) 0 - (kk x y).toReal *
      max (-1 * f₀ y) 0) =ᵐ[volume] fun y => (kk x y).toReal * f y := fun x => by
    filter_upwards [hk.ae_eq_zero_of_notMem hk' x, hfe] with y h1 h2
    by_cases hy : y ∈ U
    · rw [h2 hy, ← mul_sub]
      congr 1
      linarith [hsplit y]
    · simp [h1 hy]
  have huv : u = v + (-1 : ℝ) • w := funext fun x => by
    rw [hu, ← integral_congr_ae (hae x), integral_sub (hv x).1 (hw x).1, (hv x).2, (hw x).2]
    simp [sub_eq_add_neg]
  refine ⟨fun x => ((hv x).1.sub (hw x).1).congr (hae x), fun x hx => ?_, ?_,
    p + (-1 : ℝ) • q, ?_, ?_⟩
  · simp [huv, hv0 x hx, hw0 x hx]
  · rw [huv]
    exact hvc.add (hwc.const_smul _)
  · rw [huv]
    exact hvp.add (hwp.const_smul _)
  · rw [huv]
    refine (hveq.comb hweq (-1) hvp.memLp hvp.gradMemLp hwp.memLp hwp.gradMemLp hvL hwL
      hk.drift_meas hk.drift_le measurable_const (M := |θ|) (fun _ => le_rfl)).congr ?_
    filter_upwards [(ae_restrict_iff' hUm).2 hfe] with x hx
    rw [hx, ← hsplit]

end IsKilled

end PlanarDrift.KilledAux
