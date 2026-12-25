module

public import PlanarDrift.Proofs.Model.KilledA.Profile
public import PlanarDrift.Proofs.Model.KilledA.Limit

/-! The bound of `Resolvent.Kernel` for the kernels at large masses, in both orders of the
variables: they concentrate on the diagonal, and for `θ > 0` the observed resolvents
have a common integrable
bound (§5.1, §7.1). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

/-- The bounds by the profile at the length `t^{-1/2}`, where `H ≤ A √t`. -/
structure HasProf (H A C c : ℝ) (k : ℝ → Plane → Plane → ℝ≥0∞) : Prop where
  c_pos : 0 < c
  nonneg : 0 ≤ C
  le : ∀ t, 0 < t → H ≤ A * √t → ∀ x y, x ≠ y →
    k (t + 16 * H ^ 2) x y ≤ ENNReal.ofReal C * prof c (√t • (x - y))
  tot_le : ∀ t, 0 < t → H ≤ A * √t → ∀ g : Plane → ℝ≥0∞, Measurable g → ∀ x,
    tot (k (t + rate H 0)) (ENNReal.ofReal (rate H 0)) univ g x ≤
      ∫⁻ y, ENNReal.ofReal C * prof c (√t • (x - y)) * g y

theorem rate_zero (H : ℝ) : rate H 0 = 16 * H ^ 2 := by simp [rate]

private theorem prof_sqrt {c t : ℝ} (ht : 0 < t) (w : Plane) {C : ℝ} :
    C * (1 + Real.posLog ((√t)⁻¹ / ‖w‖)) * Real.exp (-(c * ‖w‖ / (√t)⁻¹)) =
      C * ((1 + Real.posLog ‖√t • w‖⁻¹) * Real.exp (-(c * ‖√t • w‖))) := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  rw [norm_smul, Real.norm_of_nonneg hs.le, mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_inv,
    mul_assoc]
  ring_nf

/-- The bounds from `Resolvent.Kernel`. -/
theorem exists_hasProf (hK : Resolvent.Kernel.Stmt) (A : ℝ) : ∃ C c, ∀ (η : ℝ) (b : Plane → Plane),
    0 ≤ η → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    (∀ Λ, 0 < Λ → 16 * η ^ 2 ≤ Λ → Measurable (Function.uncurry (bornDensity η b Λ))) →
    HasProf η A C c (bornDensity η b) ∧ HasProf η A C c (fun Λ y x => bornDensity η b Λ x y) := by
  obtain ⟨C, c, hc, h⟩ := hK A
  refine ⟨|C|, c, fun η b hη hb hb1 hm => ?_⟩
  have green : ∀ t, 0 < t → η ≤ A * √t → ∀ x y, x ≠ y → greenDensity η b t x y ≤
      ENNReal.ofReal |C| * prof c (√t • (x - y)) := by
    intro t ht hA x y hxy
    have hs : 0 < √t := Real.sqrt_pos.2 ht
    have h1 := (h η (√t)⁻¹ b hη (inv_pos.2 hs) (by
      rwa [← div_eq_mul_inv, div_le_iff₀ hs]) hb hb1).2 x y hxy
    rw [inv_pow, inv_inv, Real.sq_sqrt ht.le, prof_sqrt ht] at h1
    refine h1.trans ?_
    rw [prof, ← ENNReal.ofReal_mul (abs_nonneg C)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) ?_)
    have : 0 ≤ Real.posLog ‖√t • (x - y)‖⁻¹ := Real.posLog_nonneg
    positivity
  have eqG : ∀ t, greenDensity η b t =
      kerSum (bornDensity η b (t + rate η 0)) (ENNReal.ofReal (rate η 0)) univ := fun t => by
    rw [rate_zero, ← observedDensity_eq]
    rfl
  have mB : ∀ t, 0 < t → Measurable (Function.uncurry (bornDensity η b (t + rate η 0))) :=
    fun t ht => hm _ (by have := rate_nonneg η 0; linarith) (by rw [rate_zero]; linarith)
  have born : ∀ t, 0 < t → ∀ x y, bornDensity η b (t + 16 * η ^ 2) x y ≤
      greenDensity η b t x y := by
    intro t ht x y
    rw [eqG, kerSum_eq (mB t ht), rate_zero]
    exact le_self_add
  refine ⟨⟨hc, abs_nonneg C, fun t ht hA x y hxy => (born t ht x y).trans (green t ht hA x y hxy),
    fun t ht hA g hg x => ?_⟩, ⟨hc, abs_nonneg C, fun t ht hA x y hxy => ?_,
    fun t ht hA g hg x => ?_⟩⟩
  · rw [← ap_kerSum (mB t ht) .univ hg, ← eqG]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.ae_ne volume x] with y hy
    gcongr
    exact green t ht hA x y hy.symm
  · rw [prof_sub_comm]
    exact (born t ht y x).trans (green t ht hA y x hxy.symm)
  · rw [← ap_kerSum_flip (mB t ht) .univ hg, ← eqG]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.ae_ne volume x] with y hy
    gcongr
    rw [prof_sub_comm]
    exact green t ht hA y x hy

namespace HasProf

variable {H A C c θ : ℝ} {k : ℝ → Plane → Plane → ℝ≥0∞}

theorem tendsto_sqrt (θ : ℝ) : Tendsto (fun j : ℕ => √(θ + j)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- The bound at the masses `θ + rate H j`, for large `j`. -/
theorem eventually_le (h : HasProf H A C c k) (hA : 0 < A) (hθ : 0 ≤ θ) : ∀ᶠ j : ℕ in atTop,
    0 < θ + j ∧ rate H j ≤ 2 * (θ + j) ∧ ∀ x y, x ≠ y →
      k (θ + rate H j) x y ≤ ENNReal.ofReal C * prof c (√(θ + j) • (x - y)) := by
  filter_upwards [(tendsto_sqrt θ).eventually_ge_atTop (H / A), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 * H ^ 2)] with j h1 h2 h3
  have h4 : (1 : ℝ) ≤ j := by exact_mod_cast h2
  have h5 : 0 < θ + j := by linarith
  refine ⟨h5, by unfold rate; linarith, fun x y hxy => ?_⟩
  have h6 := h.le (θ + j) h5 (by rwa [div_le_iff₀' hA] at h1) x y hxy
  rwa [show θ + (j : ℝ) + 16 * H ^ 2 = θ + rate H j by unfold rate; ring] at h6

theorem measurable_prof_smul (s c : ℝ) (x : Plane) :
    Measurable fun y : Plane => prof c (s • (x - y)) :=
  (measurable_prof c).comp (by fun_prop)

theorem isLocal (h : HasProf H A C c k) (hA : 0 < A) (hθ : 0 ≤ θ) : IsLocal H θ k := by
  set I := ∫⁻ w, prof c w with hI
  have hIt : I ≠ ∞ := (lintegral_prof_lt_top h.c_pos).ne
  refine ⟨fun x => ?_, fun x δ hδ => ?_⟩
  · have h1 : Tendsto (fun j : ℕ => ENNReal.ofReal C * (ENNReal.ofReal (√(θ + j) ^ 2)⁻¹ * I)) atTop
        (𝓝 (ENNReal.ofReal C * (0 * I))) := by
      refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const ?_ (.inr hIt))
        (.inr ENNReal.ofReal_ne_top)
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_sqrt θ)).inv_tendsto_atTop)
    rw [zero_mul, mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [h.eventually_le hA hθ] with j hj
    obtain ⟨h2, -, h3⟩ := hj
    rw [← lintegral_smul_sub_eq (Real.sqrt_pos.2 h2) (measurable_prof c) x,
      ← lintegral_const_mul _ (measurable_prof_smul _ _ _)]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.ae_ne volume x] with y hy
    exact h3 x y hy.symm
  · have h1 := ENNReal.Tendsto.const_mul (a := 2 * ENNReal.ofReal C)
      (tendsto_lintegral_prof_tail h.c_pos hδ (sj := fun j : ℕ => √(θ + j))
        ((tendsto_sqrt θ).eventually_gt_atTop 0) (tendsto_sqrt θ) x)
      (.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top))
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [h.eventually_le hA hθ] with j hj
    obtain ⟨h2, h4, h3⟩ := hj
    calc ENNReal.ofReal (rate H j) * ∫⁻ y in (Metric.ball x δ)ᶜ, k (θ + rate H j) x y
        ≤ ENNReal.ofReal (2 * (θ + j)) *
          ∫⁻ y in (Metric.ball x δ)ᶜ, ENNReal.ofReal C * prof c (√(θ + j) • (x - y)) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal h4) (lintegral_mono_ae ?_)
          filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy
          exact h3 x y hy.symm
      _ = _ := by
          rw [lintegral_const_mul _ (measurable_prof_smul _ _ _), Real.sq_sqrt h2.le,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          ring

/-- The bound of the observed resolvents for `t ≤ θ`, `t > 0`. -/
theorem tot_innerSet_le {α β : ℝ} {b : Plane → Plane} (h : HasProf H A C c k)
    (hk : IsFam α β H b k) {t : ℝ} (ht : 0 < t) (hA : H ≤ A * √t) {K : Set Plane}
    (g : Plane → ℝ≥0∞) (hg : Measurable g) (j : ℕ) (x : Plane) :
    tot (k (t + rate H j)) (ENNReal.ofReal (rate H j)) K g x ≤
      ∫⁻ y, ENNReal.ofReal C * prof c (√t • (x - y)) * g y :=
  (tot_mono_set (subset_univ K) x).trans <|
    (hk.tot_rate_anti ht.le .univ hg (Nat.zero_le j)
      (by have := rate_nonneg H 0; linarith) x).trans (h.tot_le t ht hA g hg x)

theorem isMajor {α β : ℝ} {b : Plane → Plane} (h : HasProf H A C c k) (hk : IsFam α β H b k)
    (hθ : 0 < θ) (hA : H ≤ A * √θ) (U : Set Plane) :
    ∃ h' C₁ C₂, IsMajor H θ U univ k h' C₁ C₂ 0 := by
  have hs := Real.sqrt_pos.2 hθ
  have hm : Measurable fun w : Plane => prof c (√θ • w) := (measurable_prof c).comp (by fun_prop)
  have h1 : ∫⁻ w, ENNReal.ofReal C * prof c (√θ • w) ≠ ∞ := by
    rw [lintegral_const_mul _ hm, lintegral_smul_eq hs (measurable_prof c)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_prof_lt_top h.c_pos).ne)
  have h2 : ∫⁻ w, (ENNReal.ofReal C * prof c (√θ • w)) ^ 2 ≠ ∞ := by
    simp only [mul_pow]
    rw [lintegral_const_mul _ (hm.pow_const 2),
      lintegral_smul_eq hs ((measurable_prof c).pow_const 2)]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_prof_sq_lt_top h.c_pos).ne)
  refine ⟨fun w => ENNReal.ofReal C * prof c (√θ • w), _,
    √(∫⁻ w, (ENNReal.ofReal C * prof c (√θ • w)) ^ 2).toReal, hm.const_mul _,
    ENNReal.toReal_nonneg, Real.sqrt_nonneg _, (ENNReal.ofReal_toReal h1).ge, ?_,
    fun j _ n g hg _ => .of_forall fun x _ => h.tot_innerSet_le hk hθ hA g hg j x⟩
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h2]

end HasProf

end PlanarDrift.KilledAux
