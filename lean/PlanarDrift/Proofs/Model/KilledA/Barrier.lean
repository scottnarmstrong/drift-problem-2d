module

public import PlanarDrift.Proofs.Model.KilledA.Plane
public import PlanarDrift.Proofs.Model.KilledA.Local

/-! An explicit supersolution: the observed resolvents of a set in a disk of radius `D` map the
constant one to at most `N D²`, for large rates, uniformly in the drift (§7.1). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

open DirichletAux

variable {η Λ : ℝ} {b : Plane → Plane}

/-- The equation of a function of one variable. -/
private theorem line_sol {F F₁ F₂ : ℝ → ℝ} (h1 : ∀ s, HasDerivAt F (F₁ s) s)
    (h2 : ∀ s, HasDerivAt F₁ (F₂ s) s) (hF₂ : Continuous F₂) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (a : Plane) : ContDiff ℝ 1 (fun x => F ⟪a, x⟫) ∧
    IsWeakDriftSol univ η b Λ
      (fun x => Λ * F ⟪a, x⟫ + (η * ⟪b x, a⟫ * F₁ ⟪a, x⟫ - ‖a‖ ^ 2 * F₂ ⟪a, x⟫))
      (fun x => F ⟪a, x⟫) (∇ fun x => F ⟪a, x⟫) := by
  have cF : Continuous F := continuous_iff_continuousAt.2 fun s => (h1 s).continuousAt
  have cF₁ : Continuous F₁ := continuous_iff_continuousAt.2 fun s => (h2 s).continuousAt
  have hin : ∀ x : Plane, HasFDerivAt (fun x => ⟪a, x⟫) (innerSL ℝ a) x := fun x =>
    (innerSL ℝ a).hasFDerivAt
  have ha : Continuous fun x : Plane => ⟪a, x⟫ := by fun_prop
  have d1 : ∀ x : Plane, HasFDerivAt (fun x => F ⟪a, x⟫) (F₁ ⟪a, x⟫ • innerSL ℝ a) x := fun x =>
    (h1 _).comp_hasFDerivAt x (hin x)
  have d2 : ∀ x : Plane, HasFDerivAt (fun x => F₁ ⟪a, x⟫) (F₂ ⟪a, x⟫ • innerSL ℝ a) x := fun x =>
    (h2 _).comp_hasFDerivAt x (hin x)
  have grad : (∇ fun x : Plane => F ⟪a, x⟫) = fun x => F₁ ⟪a, x⟫ • a := funext fun x => by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    convert d1 x using 1
    ext v
    simp
  refine ⟨contDiff_one_iff_hasFDerivAt.2 ⟨_, by fun_prop, d1⟩, fun φ hφ => ?_⟩
  rw [grad, Measure.restrict_univ]
  have hd : Differentiable ℝ φ := hφ.contDiff.differentiable (by simp)
  have cg : Continuous (∇ φ) := hφ.continuous_gradient
  have cs : HasCompactSupport (∇ φ) := hφ.hasCompactSupport_gradient
  have cφ : Continuous φ := hφ.contDiff.continuous
  have hf : ∀ x v, fderiv ℝ φ x v = ⟪v, ∇ φ x⟫ := fun x v => by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (𝕜 := ℝ) (f := fun x : Plane => F₁ ⟪a, x⟫) (g := φ) (v := a) (by
      simp only [(d2 _).fderiv]
      refine Continuous.integrable_of_hasCompactSupport ?_ hφ.compact.mul_left
      simp only [smul_apply]
      fun_prop) (by
      simp only [hf]
      refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
      exact (cs.comp_left (g := fun v : Plane => ⟪a, v⟫) (by simp)).mul_left) (by
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hφ.compact.mul_left)
    (fun x _ => (d2 x).differentiableAt) fun x _ => hd x
  simp only [(d2 _).fderiv, hf, smul_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq] at hparts
  have hbi : ∀ x : Plane, ⟪b x, F₁ ⟪a, x⟫ • a⟫ = F₁ ⟪a, x⟫ * ⟪b x, a⟫ := fun x =>
    inner_smul_right _ _ _
  have i1 : Integrable fun x : Plane => ⟪F₁ ⟪a, x⟫ • a, ∇ φ x⟫ := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact cs.mono fun x hx h0 => hx (by simp [h0])
  have i2 : Integrable fun x : Plane => (η * ⟪b x, F₁ ⟪a, x⟫ • a⟫ + Λ * F ⟪a, x⟫) * φ x := by
    have j1 : Integrable fun x : Plane => (‖η‖ * (‖F₁ ⟪a, x⟫‖ * ‖a‖) + ‖Λ * F ⟪a, x⟫‖) * φ x :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) hφ.compact.mul_left
    refine j1.mono ?_ (.of_forall fun x => ?_)
    · refine (((hb.inner ?_).const_mul η).add ?_).aestronglyMeasurable.mul
        cφ.aestronglyMeasurable
      · exact Continuous.measurable (by fun_prop)
      · exact Continuous.measurable (by fun_prop)
    · rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine le_trans ?_ (Real.le_norm_self _)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_smul]
      exact mul_le_of_le_one_left (by positivity) (hb1 x)
  have i3 : Integrable fun x : Plane => F₂ ⟪a, x⟫ * ‖a‖ ^ 2 * φ x :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hφ.compact.mul_left
  rw [integral_add i1 i2]
  have e1 : ∫ x : Plane, ⟪F₁ ⟪a, x⟫ • a, ∇ φ x⟫ = -∫ x : Plane, F₂ ⟪a, x⟫ * ‖a‖ ^ 2 * φ x := by
    rw [← hparts]
    simp only [real_inner_smul_left]
  rw [e1, neg_add_eq_sub, ← integral_sub i2 i3]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [hbi]
  ring

/-- The barrier in one variable. -/
private theorem line_barrier {A : ℝ} (hA : 0 ≤ A) : ∃ N S₀ : ℝ, 0 ≤ N ∧ ∃ E E₁ E₂ : ℝ → ℝ,
    (∀ s, HasDerivAt E (E₁ s) s) ∧ (∀ s, HasDerivAt E₁ (E₂ s) s) ∧ Continuous E₂ ∧
    (∀ s, 1 ≤ E s ∧ E s ≤ N) ∧ (∃ B, ∀ s, |E₁ s| ≤ B ∧ |E₂ s| ≤ B) ∧
    (∀ s, -S₀ ≤ -E₂ s - A * |E₁ s|) ∧
    ∀ s, |s| ≤ 1 → 1 ≤ -E₂ s - A * |E₁ s| := by
  set l := 2 * A + 6 with hl
  have hl0 : 0 < l := by positivity
  set e : ℝ → ℝ := fun s => Real.exp (l * Real.sin s) with he
  have ep : ∀ s, 0 < e s := fun s => Real.exp_pos _
  have e1 : ∀ s, e s ≤ Real.exp l := fun s =>
    Real.exp_le_exp.2 (mul_le_of_le_one_right hl0.le (Real.sin_le_one s))
  have e2 : ∀ s, 1 ≤ Real.exp l * e s := fun s => by
    rw [he, ← Real.exp_add]
    have := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin s) hl0.le
    exact Real.one_le_exp (by linarith only [this])
  have d1 : ∀ s, HasDerivAt e (e s * (l * Real.cos s)) s := fun s =>
    ((Real.hasDerivAt_sin s).const_mul l).exp
  have d2 : ∀ s, HasDerivAt (fun s => e s * (l * Real.cos s))
      (e s * (l * Real.cos s) * (l * Real.cos s) + e s * (l * -Real.sin s)) s := fun s =>
    (d1 s).mul ((Real.hasDerivAt_cos s).const_mul l)
  have ce : Continuous e := by fun_prop
  refine ⟨1 + Real.exp l * Real.exp l, Real.exp l * (Real.exp l * (l + A * l)), by positivity,
    fun s => 1 + Real.exp l * Real.exp l - Real.exp l * e s,
    fun s => -(Real.exp l * (e s * (l * Real.cos s))),
    fun s => -(Real.exp l * (e s * (l * Real.cos s) * (l * Real.cos s) +
      e s * (l * -Real.sin s))), fun s => ?_, fun s => ((d2 s).const_mul _).neg, by fun_prop,
    fun s => ⟨?_, ?_⟩, ⟨Real.exp l * (Real.exp l * (l * l + l)), fun s => ⟨?_, ?_⟩⟩, fun s => ?_,
    fun s hs => ?_⟩
  · simpa using ((d1 s).const_mul (Real.exp l)).const_sub (1 + Real.exp l * Real.exp l)
  · linarith only [mul_le_mul_of_nonneg_left (e1 s) (Real.exp_pos l).le]
  · linarith only [mul_nonneg (Real.exp_pos l).le (ep s).le]
  · rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos l), abs_of_pos (ep s),
      abs_of_pos hl0]
    have h1 : l * |Real.cos s| ≤ l * l + l :=
      (mul_le_of_le_one_right hl0.le (Real.abs_cos_le_one s)).trans
        (le_add_of_nonneg_left (mul_self_nonneg l))
    exact mul_le_mul_of_nonneg_left (mul_le_mul (e1 s) h1 (mul_nonneg hl0.le (abs_nonneg _))
      (Real.exp_pos l).le) (Real.exp_pos l).le
  · have h1 : e s * (l * Real.cos s) * (l * Real.cos s) + e s * (l * -Real.sin s) =
        e s * (l * l * Real.cos s ^ 2 - l * Real.sin s) := by ring
    change |-_| ≤ _
    rw [h1, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos l), abs_of_pos (ep s)]
    have h2 : |l * l * Real.cos s ^ 2 - l * Real.sin s| ≤ l * l + l := by
      have h3 := mul_nonneg (mul_self_nonneg l) (sq_nonneg (Real.cos s))
      have h4 := mul_le_of_le_one_right (mul_self_nonneg l) (Real.cos_sq_le_one s)
      have h5 := mul_le_mul_of_nonneg_left (Real.sin_le_one s) hl0.le
      have h6 := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin s) hl0.le
      exact abs_le.2 ⟨by linarith only [h3, h5, mul_self_nonneg l], by linarith only [h4, h6]⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul (e1 s) h2 (abs_nonneg _) (Real.exp_pos l).le)
      (Real.exp_pos l).le
  · have h1 : |-(Real.exp l * (e s * (l * Real.cos s)))| =
        Real.exp l * (e s * (l * |Real.cos s|)) := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos l), abs_of_pos (ep s),
        abs_of_pos hl0]
    rw [h1]
    have h2 : Real.exp l * (e s * (l + A * l)) ≤ Real.exp l * (Real.exp l * (l + A * l)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (e1 s)
        (add_nonneg hl0.le (mul_nonneg hA hl0.le))) (Real.exp_pos l).le
    have h3 : 0 ≤ Real.exp l * (e s * ((l * Real.cos s) ^ 2 + l * (1 - Real.sin s) +
        A * (l * (1 - |Real.cos s|)))) := by
      have h4 : 0 ≤ 1 - Real.sin s := sub_nonneg.2 (Real.sin_le_one s)
      have h5 : 0 ≤ 1 - |Real.cos s| := sub_nonneg.2 (Real.abs_cos_le_one s)
      exact mul_nonneg (Real.exp_pos l).le (mul_nonneg (ep s).le (add_nonneg
        (add_nonneg (sq_nonneg _) (mul_nonneg hl0.le h4)) (mul_nonneg hA (mul_nonneg hl0.le h5))))
    linarith only [h2, h3]
  · have hc : 1 / 2 ≤ Real.cos s := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := s)
      have h2 : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).2 hs
      linarith only [h1, h2]
    have h1 : |-(Real.exp l * (e s * (l * Real.cos s)))| =
        Real.exp l * (e s * (l * Real.cos s)) := by
      rw [abs_neg, abs_of_nonneg]
      have := ep s
      positivity
    rw [h1]
    have h2 : 1 ≤ (l * Real.cos s) ^ 2 - l * Real.sin s - A * (l * Real.cos s) := by
      have h3 : A + 3 ≤ l * Real.cos s := by
        linarith only [mul_le_mul_of_nonneg_left hc hl0.le, hl]
      have h4 := mul_le_mul_of_nonneg_left (show 3 ≤ l * Real.cos s - A by linarith only [h3])
        (show 0 ≤ l * Real.cos s by linarith only [h3, hA])
      have h5 := mul_le_mul_of_nonneg_left (Real.sin_le_one s) hl0.le
      linarith only [h3, h4, h5, hl, hA]
    have h3 := mul_le_mul (e2 s) h2 zero_le_one (mul_nonneg (Real.exp_pos l).le (ep s).le)
    linarith only [h3]

/-- The bound of the observed resolvents of the constant one. -/
theorem exists_barrier {A : ℝ} (hA : 0 ≤ A) : ∃ N : ℝ, 0 ≤ N ∧
    ∀ (η θ D : ℝ) (b : Plane → Plane) (z : Plane), IsBorn η b → 0 ≤ θ → 0 < D →
      η * D ≤ A → ∀ᶠ j in atTop, ∀ K, MeasurableSet K → K ⊆ Metric.ball z D → ∀ x,
        tot (bornDensity η b (θ + rate η j)) (ENNReal.ofReal (rate η j)) K 1 x ≤
          ENNReal.ofReal (N * D ^ 2) := by
  obtain ⟨N, S₀, hN, E, E₁, E₂, h1, h2, h3, h4, ⟨B, hBd⟩, h5, h6⟩ := line_barrier hA
  refine ⟨N, hN, fun η θ D b z hB hθ hD hηD => ?_⟩
  have hη := hB.eta_nonneg
  have hD2 : 0 < D ^ 2 := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((1 + S₀) / D ^ 2),
    eventually_ge_atTop 1] with j hj hj1 K hK hKb
  set m := rate η j with hm
  have hj2 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hmj : (j : ℝ) ≤ m := by rw [hm, rate]; linarith only [sq_nonneg η]
  have hm0 : 0 < m := by linarith only [hmj, hj2]
  have hΛ : 0 < θ + m := by linarith only [hθ, hm0]
  have hH : 16 * η ^ 2 ≤ θ + m := by rw [hm, rate]; linarith only [hθ, hj2]
  -- the direction of the variable
  set a : Plane := D⁻¹ • EuclideanSpace.single 0 1 with ha
  have han : ‖a‖ = D⁻¹ := by
    rw [ha, norm_smul, Real.norm_of_nonneg (by positivity)]
    simp
  set s₀ := ⟪a, z⟫ with hs₀
  have hsh : ∀ s, HasDerivAt (fun s => s - s₀) 1 s := fun s => (hasDerivAt_id s).sub_const s₀
  obtain ⟨c1, w1⟩ := line_sol (η := η) (Λ := θ + m) (b := b)
    (F := fun s => D ^ 2 * E (s - s₀)) (F₁ := fun s => D ^ 2 * E₁ (s - s₀))
    (F₂ := fun s => D ^ 2 * E₂ (s - s₀))
    (fun s => by simpa using ((h1 _).comp s (hsh s)).const_mul (D ^ 2))
    (fun s => by simpa using ((h2 _).comp s (hsh s)).const_mul (D ^ 2)) (by fun_prop)
    hB.drift_meas hB.drift_le a
  set ψ : Plane → ℝ := fun x => D ^ 2 * E (⟪a, x⟫ - s₀) with hψ
  set S : Plane → ℝ := fun x => η * ⟪b x, a⟫ * (D ^ 2 * E₁ (⟪a, x⟫ - s₀)) -
    ‖a‖ ^ 2 * (D ^ 2 * E₂ (⟪a, x⟫ - s₀)) with hS
  have hSle : ∀ x, -E₂ (⟪a, x⟫ - s₀) - A * |E₁ (⟪a, x⟫ - s₀)| ≤ S x := fun x => by
    have i1 : |⟪b x, a⟫| ≤ D⁻¹ := (abs_real_inner_le_norm _ _).trans (by
      rw [han]
      exact mul_le_of_le_one_left (by positivity) (hB.drift_le x))
    have i2 : |η * ⟪b x, a⟫ * (D ^ 2 * E₁ (⟪a, x⟫ - s₀))| ≤ A * |E₁ (⟪a, x⟫ - s₀)| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hη, abs_of_pos hD2, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc η * |⟪b x, a⟫| * D ^ 2 ≤ η * D⁻¹ * D ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i1 hη) hD2.le
        _ = η * D := by field_simp
        _ ≤ A := hηD
    have i3 : ‖a‖ ^ 2 * (D ^ 2 * E₂ (⟪a, x⟫ - s₀)) = E₂ (⟪a, x⟫ - s₀) := by
      rw [han]; field_simp
    simp only [hS, i3]
    linarith only [neg_abs_le (η * ⟪b x, a⟫ * (D ^ 2 * E₁ (⟪a, x⟫ - s₀))), i2]
  have hψ1 : ∀ x, D ^ 2 ≤ ψ x := fun x => le_mul_of_one_le_right hD2.le (h4 _).1
  have hψN : ∀ x, ψ x ≤ N * D ^ 2 := fun x => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h4 _).2 hD2.le
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => hD2.le.trans (hψ1 x)
  have hψm : Measurable ψ := c1.continuous.measurable
  set G : Plane → ℝ := fun x => 1 + m * K.indicator ψ x with hG
  have hGm : Measurable G := measurable_const.add ((hψm.indicator hK).const_mul m)
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    have := indicator_nonneg (s := K) (fun x _ => hψ0 x) x
    exact add_nonneg zero_le_one (mul_nonneg hm0.le this)
  have hGle : ∀ x, G x ≤ (θ + m) * ψ x + S x := fun x => by
    by_cases hx : x ∈ K
    · have i1 : |⟪a, x⟫ - s₀| ≤ 1 := by
        rw [hs₀, ← inner_sub_right]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [han, inv_mul_le_iff₀ hD, mul_one, ← dist_eq_norm]
        exact (Metric.mem_ball.1 (hKb hx)).le
      have i2 := (h6 _ i1).trans (hSle x)
      have i3 := mul_nonneg hθ (hψ0 x)
      rw [hG]
      simp only [indicator_of_mem hx]
      linarith only [i2, i3]
    · have i1 := (h5 _).trans (hSle x)
      rw [div_le_iff₀ hD2] at hj
      have i2 : j * D ^ 2 ≤ m * ψ x := mul_le_mul hmj (hψ1 x) hD2.le hm0.le
      have i3 := mul_nonneg hθ (hψ0 x)
      rw [hG]
      simp only [indicator_of_notMem hx]
      linarith only [i1, hj, i2, i3]
  -- the solution with the right side `G`
  have hkm := hB.meas _ hΛ hH
  have cE₁ : Continuous E₁ := continuous_iff_continuousAt.2 fun s => (h2 s).continuousAt
  have hSm : Measurable S := by
    refine (((hB.drift_meas.inner measurable_const).const_mul η).mul ?_).sub ?_
    · exact Continuous.measurable (by fun_prop)
    · exact Continuous.measurable (by fun_prop)
  set R : Plane → ℝ := fun x => (θ + m) * ψ x + S x with hR
  have hRm : Measurable R := (hψm.const_mul _).add hSm
  have hR0 : ∀ x, 0 ≤ R x := fun x => (hG0 x).trans (hGle x)
  have hRb : ∀ x, |R x| ≤ (θ + m) * (N * D ^ 2) +
      (η * ‖a‖ * (D ^ 2 * B) + ‖a‖ ^ 2 * (D ^ 2 * B)) := fun x => by
    have i1 : |⟪b x, a⟫| ≤ ‖a‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hB.drift_le x))
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBd 0).1
    refine (abs_add_le ((θ + m) * ψ x) (S x)).trans (add_le_add ?_ ((abs_sub
      (η * ⟪b x, a⟫ * (D ^ 2 * E₁ (⟪a, x⟫ - s₀)))
      (‖a‖ ^ 2 * (D ^ 2 * E₂ (⟪a, x⟫ - s₀)))).trans (add_le_add ?_ ?_)))
    · rw [abs_of_nonneg (mul_nonneg hΛ.le (hψ0 x))]
      exact mul_le_mul_of_nonneg_left (hψN x) hΛ.le
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hη, abs_of_pos hD2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left i1 hη)
        (mul_le_mul_of_nonneg_left (hBd _).1 hD2.le) (mul_nonneg hD2.le (abs_nonneg _))
        (mul_nonneg hη (norm_nonneg _))
    · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hD2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBd _).2 hD2.le) (sq_nonneg _)
  obtain ⟨u, hu1, ⟨M, hM⟩, hu2, hu3⟩ := hB.sol _ hΛ hH R _ hRm hRb
  have huψ : u = ψ := by
    refine Continuous.ae_eq_iff_eq volume hu1.continuous c1.continuous |>.1 ?_
    refine bounded_unique hη hB.drift_meas hB.drift_le hΛ hH (Res.isH1Loc_of_contDiff hu1)
      (Res.isH1Loc_of_contDiff c1) hu2 w1 (M := max M (N * D ^ 2))
      (.of_forall fun x => (hM x).trans (le_max_left _ _)) (.of_forall fun x => ?_)
    rw [abs_of_nonneg (hψ0 x)]
    exact (hψN x).trans (le_max_right _ _)
  intro x
  refine (tot_le (v := fun x => ENNReal.ofReal (ψ x)) hkm hK measurable_one (fun x => ?_)
    x).trans (ENNReal.ofReal_le_ofReal (hψN x))
  have i1 : Measurable (K.indicator fun x => ENNReal.ofReal (ψ x)) :=
    hψm.ennreal_ofReal.indicator hK
  rw [← ap_const_mul hkm i1, ← ap_add hkm measurable_one]
  have i2 := (IsBorn.ap_eq hR0 (IsBorn.born_ne_top x) (hu3 x)).1
  rw [huψ] at i2
  change _ ≤ ENNReal.ofReal (ψ x)
  rw [← i2]
  refine ap_mono (fun y => ?_) x
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hGle y))
  have i3 := indicator_nonneg (s := K) (fun x _ => hψ0 x) y
  rw [hG, ENNReal.ofReal_add zero_le_one (mul_nonneg hm0.le i3), ENNReal.ofReal_one,
    ENNReal.ofReal_mul hm0.le]
  by_cases hy : y ∈ K <;> simp [hy]

end PlanarDrift.KilledAux
