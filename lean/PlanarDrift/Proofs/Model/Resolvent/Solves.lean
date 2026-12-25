module

public import PlanarDrift.Proofs.Model.Resolvent.SolvesBdd

/-! Target `Resolvent.Solves` (§1.4, §7.8): `P_r f` solves the equation, for functions of
small exponential growth. From bounded functions by truncation: the error at the distance `n` is
`e^{-cn/r}` with a weight whose rate is larger. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace Res

variable {η r C c A : ℝ} {b : Plane → Plane}

/-- The truncation of a function at the distance `n` from `z`. -/
@[expose] noncomputable def trunc (f : Plane → ℝ) (z : Plane) (n : ℕ) : Plane → ℝ :=
  (Metric.closedBall z n).indicator f

theorem trunc_abs_le (f : Plane → ℝ) (z : Plane) (n : ℕ) (x : Plane) : |trunc f z n x| ≤ |f x| := by
  by_cases hx : x ∈ Metric.closedBall z n <;> simp [trunc, hx]

theorem isBdd_trunc {f : Plane → ℝ} {B κ : ℝ} (hf : Measurable f) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (z : Plane) (hfB : ∀ x, |f x| ≤ B * Real.exp (κ * ‖x - z‖)) (n : ℕ) :
    IsBdd (B * Real.exp (κ * n)) (trunc f z n) := by
  refine ⟨hf.indicator Metric.isClosed_closedBall.measurableSet, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall z n
  · rw [trunc, indicator_of_mem hx]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact (hfB x).trans (by gcongr)
  · rw [trunc, indicator_of_notMem hx, abs_zero]
    positivity

theorem abs_sub_trunc_le {f : Plane → ℝ} {B κ : ℝ} (hκ : 0 ≤ κ) (hB : 0 ≤ B) (z : Plane)
    (hfB : ∀ x, |f x| ≤ B * Real.exp (κ * ‖x - z‖)) {n m : ℕ} (hnm : n ≤ m) (x : Plane) :
    |f x - trunc f z n x| ≤ B * Real.exp (-(κ * n)) * Real.exp (2 * κ * ‖x - z‖) ∧
    |trunc f z m x - trunc f z n x| ≤
      B * Real.exp (-(κ * n)) * Real.exp (2 * κ * ‖x - z‖) := by
  have h0 : 0 ≤ B * Real.exp (-(κ * n)) * Real.exp (2 * κ * ‖x - z‖) := by positivity
  by_cases hx : x ∈ Metric.closedBall z n
  · have hx' : x ∈ Metric.closedBall z m :=
      Metric.closedBall_subset_closedBall (by exact_mod_cast hnm) hx
    simp only [trunc, indicator_of_mem hx, indicator_of_mem hx', sub_self, abs_zero]
    exact ⟨h0, h0⟩
  · have h1 : |f x| ≤ B * Real.exp (-(κ * n)) * Real.exp (2 * κ * ‖x - z‖) := by
      refine (hfB x).trans ?_
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      nlinarith
    rw [show trunc f z n x = 0 from indicator_of_notMem hx _, sub_zero, sub_zero]
    exact ⟨h1, (trunc_abs_le f z m x).trans h1⟩

theorem resolventMean_sub (hr : 0 < r) (hD : IsData η (r ^ 2)⁻¹ b) {f g : Plane → ℝ} {x : Plane}
    (hf : Integrable f (resolventLaw η b r x)) (hg : Integrable g (resolventLaw η b r x)) :
    resolventMean η b r (fun y => f y - g y) x =
      resolventMean η b r f x - resolventMean η b r g x := by
  have := isProbabilityMeasure_resolventLaw hr hD x
  exact integral_sub hf hg

/-- The statement for measurable functions with a bound everywhere. -/
theorem solves_of_measurable (hr : 0 < r) (hD : IsData η (r ^ 2)⁻¹ b) (h : IsRate η r b C (2 * c))
    (hc : 0 < c) (hA : η * r ≤ A) {f : Plane → ℝ} {B : ℝ} (hf : Measurable f) (hB : 0 ≤ B)
    (z : Plane) (hfB : ∀ x, |f x| ≤ B * Real.exp (c * ‖x - z‖ / r)) :
    ContDiff ℝ 1 (resolventMean η b r f) ∧
    (∀ x, ‖∇ (resolventMean η b r f) x‖ ≤
      4 * (1 + 16 * A ^ 2 * C) / r * B * Real.exp (c * ‖x - z‖ / r)) ∧
    IsWeakDriftSol univ η b (r ^ 2)⁻¹ (fun x => (r ^ 2)⁻¹ * f x) (resolventMean η b r f)
      (∇ (resolventMean η b r f)) := by
  have hC := h.C_nonneg
  have hη := hD.eta_nonneg
  have h1 : IsRate η r b C c := h.mono hr hc (by linarith)
  set κ := c / r with hκ
  have hκ0 : 0 < κ := by positivity
  have e1 : ∀ x : Plane, c * ‖x - z‖ / r = κ * ‖x - z‖ := fun x => by rw [hκ]; ring
  have e2 : ∀ x : Plane, 2 * κ * ‖x - z‖ = 2 * c * ‖x - z‖ / r := fun x => by rw [hκ]; ring
  simp only [e1] at hfB ⊢
  set K := 4 * (1 + 16 * A ^ 2 * C) / r with hK
  have hK0 : 0 ≤ K := by positivity
  set F : ℕ → Plane → ℝ := trunc f z with hF
  have hFb : ∀ n : ℕ, IsBdd (B * Real.exp (κ * n)) (F n) := isBdd_trunc hf hκ0.le hB z hfB
  have hFle : ∀ n x, |F n x| ≤ B * Real.exp (κ * ‖x - z‖) := fun n x =>
    (trunc_abs_le f z n x).trans (hfB x)
  set u := resolventMean η b r f with hu
  set U : ℕ → Plane → ℝ := fun n => resolventMean η b r (F n) with hU
  have hUg : ∀ n, U n = greenOp η b (r ^ 2)⁻¹ fun y => (r ^ 2)⁻¹ * F n y := fun n =>
    resolventMean_eq_greenOp _
  have hUf : ∀ n, ContDiff ℝ 1 (U n) ∧ IsWeakDriftSol univ η b (r ^ 2)⁻¹
      (fun x => (r ^ 2)⁻¹ * F n x) (U n) (∇ (U n)) := fun n => by
    have := greenOp_facts hD ((hFb n).const_mul (r ^ 2)⁻¹)
    rw [← hUg] at this
    exact ⟨this.1, this.2.2⟩
  have hif : ∀ x, Integrable f (resolventLaw η b r x) := fun x =>
    (abs_resolventMean_le hr h1 hf hB z (by simpa only [e1] using hfB) x).1
  have hiF : ∀ n x, Integrable (F n) (resolventLaw η b r x) := fun n x =>
    (abs_resolventMean_le hr h1 (hFb n).meas hB z (by simpa only [e1] using hFle n) x).1
  set ε : ℕ → ℝ := fun n => B * Real.exp (-(κ * n)) with hε
  have hε0 : ∀ n, 0 ≤ ε n := fun n => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => -(κ * n)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hκ0)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul B
  -- the functions converge
  have hUu : ∀ n x, |u x - U n x| ≤ C * ε n * Real.exp (2 * κ * ‖x - z‖) := fun n x => by
    have := (abs_resolventMean_le hr h (hf.sub (hFb n).meas) (hε0 n) z (fun x => by
      rw [← e2]; exact (abs_sub_trunc_le hκ0.le hB z hfB le_rfl x).1) x).2
    rw [← e2] at this
    rw [hu, hU, ← resolventMean_sub hr hD (hif x) (hiF n x)]
    exact this
  -- the gradients form a Cauchy sequence
  have hcau : ∀ n m, n ≤ m → ∀ x, ‖∇ (U m) x - ∇ (U n) x‖ ≤
      K * ε n * Real.exp (2 * κ * ‖x - z‖) := fun n m hnm x => by
    have h2 := norm_gradient_le hr hD h hA ((hFb m).sub (hFb n)) (hε0 n) z (fun x => by
      rw [← e2]; exact (abs_sub_trunc_le hκ0.le hB z hfB hnm x).2) x
    rw [← e2] at h2
    have h3 : resolventMean η b r (fun x => F m x - F n x) = U m - U n := funext fun x =>
      resolventMean_sub hr hD (hiF m x) (hiF n x)
    have h4 : ∇ (U m - U n) x = ∇ (U m) x - ∇ (U n) x := by
      rw [gradient, fderiv_sub ((hUf m).1.differentiable one_ne_zero x)
        ((hUf n).1.differentiable one_ne_zero x), map_sub]
      rfl
    rwa [h3, h4] at h2
  have hlim : ∀ x, ∃ p, Tendsto (fun n => ∇ (U n) x) atTop (𝓝 p) := fun x => by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0'
      (fun n => K * ε n * Real.exp (2 * κ * ‖x - z‖)) (fun n m hnm => ?_) ?_)
    · rw [dist_comm, dist_eq_norm]
      exact hcau n m hnm x
    · simpa using (hεt.const_mul K).mul_const (Real.exp (2 * κ * ‖x - z‖))
  choose p hp using hlim
  have hpn : ∀ n x, ‖p x - ∇ (U n) x‖ ≤ K * ε n * Real.exp (2 * κ * ‖x - z‖) := fun n x => by
    refine le_of_tendsto ((hp x).sub_const _).norm ?_
    filter_upwards [eventually_ge_atTop n] with m hm using hcau n m hm x
  have hgc : ∀ n, Continuous (∇ (U n)) := fun n =>
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      ((hUf n).1.continuous_fderiv one_ne_zero)
  have hloc : TendstoLocallyUniformly (fun n => ∇ (U n)) p atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro δ hδ x
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    have ht : Tendsto (fun n => K * ε n * Real.exp (2 * κ * (‖x - z‖ + 1))) atTop (𝓝 0) := by
      simpa using (hεt.const_mul K).mul_const (Real.exp (2 * κ * (‖x - z‖ + 1)))
    filter_upwards [ht.eventually_lt_const hδ] with n hn y hy
    rw [dist_eq_norm]
    refine ((hpn n y).trans ?_).trans_lt hn
    have hy1 : ‖y - z‖ ≤ ‖x - z‖ + 1 := by
      have h5 : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using hy
      linarith [norm_sub_le_norm_sub_add_norm_sub y x z]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy1
      (mul_nonneg zero_le_two hκ0.le))) (mul_nonneg hK0 (hε0 n))
  have hpc : Continuous p := hloc.continuous (Frequently.of_forall hgc)
  have hder : ∀ x, HasFDerivAt u (InnerProductSpace.toDual ℝ Plane (p x)) x := fun x => by
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (l := atTop) (f := U)
      (f' := fun n => fderiv ℝ (U n)) (g' := fun x => InnerProductSpace.toDual ℝ Plane (p x))
      isOpen_univ ?_ (fun n x _ => ((hUf n).1.differentiable one_ne_zero x).hasFDerivAt)
      (fun x _ => ?_) (mem_univ x)
    · rw [tendstoLocallyUniformlyOn_univ, Metric.tendstoLocallyUniformly_iff]
      rw [Metric.tendstoLocallyUniformly_iff] at hloc
      intro δ hδ x
      obtain ⟨t, ht, h2⟩ := hloc δ hδ x
      refine ⟨t, ht, h2.mono fun n hn y hy => ?_⟩
      have h3 := hn y hy
      rw [← (InnerProductSpace.toDual ℝ Plane).dist_map, gradient,
        LinearIsometryEquiv.apply_symm_apply] at h3
      exact h3
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
        (by simpa using (hεt.const_mul C).mul_const (Real.exp (2 * κ * ‖x - z‖)))
      rw [norm_sub_rev]
      exact hUu n x
  have hgu : ∇ u = p := funext fun x => by
    rw [gradient, (hder x).fderiv, LinearIsometryEquiv.symm_apply_apply]
  have huC : ContDiff ℝ 1 u := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hder x).differentiableAt, ?_⟩
    rw [show fderiv ℝ u = fun x => InnerProductSpace.toDual ℝ Plane (p x) from
      funext fun x => (hder x).fderiv]
    exact (InnerProductSpace.toDual ℝ Plane).continuous.comp hpc
  have hUp : ∀ n x, ‖∇ (U n) x‖ ≤ K * B * Real.exp (κ * ‖x - z‖) := fun n x => by
    have := norm_gradient_le hr hD h1 hA (hFb n) hB z (by simpa only [e1] using hFle n) x
    rwa [e1] at this
  have hUb : ∀ n x, |U n x| ≤ C * B * Real.exp (κ * ‖x - z‖) := fun n x => by
    have := (abs_resolventMean_le hr h1 (hFb n).meas hB z (by simpa only [e1] using hFle n) x).2
    rwa [e1] at this
  rw [hgu]
  refine ⟨huC, fun x => le_of_tendsto (hp x).norm (.of_forall fun n => hUp n x), ?_⟩
  -- the equation in the limit
  intro φ hφ
  rw [setIntegral_univ, setIntegral_univ]
  have hr2 : 0 ≤ (r ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg r)
  have hUu' : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (u x)) := fun x => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using (hεt.const_mul C).mul_const (Real.exp (2 * κ * ‖x - z‖)))
    rw [norm_sub_rev]
    exact hUu n x
  have hFf : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := fun x => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using hεt.mul_const (Real.exp (2 * κ * ‖x - z‖)))
    rw [norm_sub_rev]
    exact (abs_sub_trunc_le hκ0.le hB z hfB le_rfl x).1
  have hφ' := hφ.continuous
  have hφg := hφ.continuous_gradient
  have ib : ∀ {g : Plane → ℝ}, Continuous g → HasCompactSupport g → ∀ a : ℝ,
      Integrable fun x => a * Real.exp (κ * ‖x - z‖) * |g x| := fun {g} hg hgs a => by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hgs.comp_left (g := fun t : ℝ => |t|) abs_zero).mul_left
  have ib' : ∀ a : ℝ, Integrable fun x => a * Real.exp (κ * ‖x - z‖) * ‖∇ φ x‖ := fun a => by
    simpa only [abs_norm] using ib hφg.norm hφ.hasCompactSupport_gradient.norm a
  have L : Tendsto (fun n => ∫ x, (⟪∇ (U n) x, ∇ φ x⟫ +
      (η * ⟪b x, ∇ (U n) x⟫ + (r ^ 2)⁻¹ * U n x) * φ x)) atTop
      (𝓝 (∫ x, (⟪p x, ∇ φ x⟫ + (η * ⟪b x, p x⟫ + (r ^ 2)⁻¹ * u x) * φ x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => K * B * Real.exp (κ * ‖x - z‖) * ‖∇ φ x‖ +
        (η * (K * B) + (r ^ 2)⁻¹ * (C * B)) * Real.exp (κ * ‖x - z‖) * |φ x|) (fun n => ?_)
      ((ib' _).add (ib hφ' hφ.compact _)) (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · have h2 := (hUf n).1.continuous
      exact ((((hgc n).inner hφg).measurable).add ((((hD.meas.inner (hgc n).measurable).const_mul
        η).add (h2.measurable.const_mul _)).mul hφ'.measurable)).aestronglyMeasurable
    · have h2 := hUp n x
      have h3 := hUb n x
      set E := Real.exp (κ * ‖x - z‖)
      have h4 : |⟪b x, ∇ (U n) x⟫| ≤ K * B * E := (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hD.norm_le x)).trans h2)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      · rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hη, abs_of_nonneg hr2]
        calc _ ≤ η * (K * B * E) + (r ^ 2)⁻¹ * (C * B * E) :=
              add_le_add (mul_le_mul_of_nonneg_left h4 hη) (mul_le_mul_of_nonneg_left h3 hr2)
          _ = _ := by ring
    · exact ((hp x).inner tendsto_const_nhds).add
        (((((tendsto_const_nhds (x := b x)).inner (hp x)).const_mul η).add
          ((hUu' x).const_mul _)).mul_const _)
  have M : Tendsto (fun n => ∫ x, (r ^ 2)⁻¹ * F n x * φ x) atTop
      (𝓝 (∫ x, (r ^ 2)⁻¹ * f x * φ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (r ^ 2)⁻¹ * B * Real.exp (κ * ‖x - z‖) * |φ x|) (fun n => ?_)
      (ib hφ' hφ.compact _) (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · exact (((hFb n).meas.const_mul _).mul hφ'.measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hr2, mul_assoc (r ^ 2)⁻¹ B]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hFle n x) hr2) (abs_nonneg _)
    · exact ((hFf x).const_mul _).mul_const _
  refine tendsto_nhds_unique L (M.congr fun n => ?_)
  have := (hUf n).2 φ hφ
  rw [setIntegral_univ, setIntegral_univ] at this
  exact this.symm

/-- A measurable representative for which a bound holds everywhere. -/
theorem exists_measurable_rep {f w : Plane → ℝ} (hf : AEStronglyMeasurable f volume)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hfw : ∀ᵐ x, |f x| ≤ w x) :
    ∃ g : Plane → ℝ, Measurable g ∧ (∀ x, |g x| ≤ w x) ∧ f =ᵐ[volume] g := by
  have hgm := hf.stronglyMeasurable_mk.measurable
  set S := {x | |hf.mk f x| ≤ w x} with hS
  have hSm : MeasurableSet S := measurableSet_le (continuous_abs.measurable.comp hgm) hw
  refine ⟨S.indicator (hf.mk f), hgm.indicator hSm, fun x => ?_, ?_⟩
  · by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hx
    · rw [indicator_of_notMem hx, abs_zero]; exact hw0 x
  · filter_upwards [hf.ae_eq_mk, hfw] with x h2 h3
    rw [indicator_of_mem (show x ∈ S by rw [hS, mem_ofPred_eq, ← h2]; exact h3), h2]

theorem resolventLaw_ac (η r : ℝ) (b : Plane → Plane) (x : Plane) :
    resolventLaw η b r x ≪ volume := (withDensity_absolutelyContinuous _ _).smul_left _

theorem resolventMean_congr {f g : Plane → ℝ} (h : f =ᵐ[volume] g) (η r : ℝ)
    (b : Plane → Plane) : resolventMean η b r f = resolventMean η b r g :=
  funext fun x => integral_congr_ae ((resolventLaw_ac η r b x).ae_eq h)

end Res

/-- `u.model.res.one`, `u.model.res.all`: `P_r f` solves the resolvent equation, §1.4. -/
theorem Resolvent.Solves.proof : Resolvent.Solves.Stmt := by
  intro A
  obtain ⟨C₁, c₁, hc₁, h1⟩ := Resolvent.Law.proof A
  obtain ⟨c₀, hc₀, -, h0⟩ := Res.exists_grad_weight
  set c := min c₀ c₁ / 2 with hc
  have hc0 : 0 < c := by positivity
  have h2c : 2 * c = min c₀ c₁ := by rw [hc]; ring
  set C := max C₁ 0 with hC
  refine ⟨max C (4 * (1 + 16 * A ^ 2 * C)), c, hc0, fun η r b hη hr hA hb hb1 f z B hf hfB => ?_⟩
  have hD := Res.IsData.of_length hη hr hb hb1
  have hR : Res.IsRate η r b C (2 * c) := by
    refine ⟨le_max_right _ _, by positivity, fun x => ?_, fun Λ κ hΛ hκ hκc =>
      h0 Λ κ hΛ hκ (hκc.trans ?_)⟩
    · refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_)
        (((h1 η r b hη hr hA hb hb1).2 x).2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      gcongr
      rw [h2c]; exact min_le_right _ _
    · gcongr
      rw [h2c]; exact min_le_left _ _
  have hR1 : Res.IsRate η r b C c := hR.mono hr hc0 (by linarith)
  have hB : 0 ≤ B := by
    obtain ⟨x, hx⟩ := hfB.exists
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx) (Real.exp_pos _)
  obtain ⟨g, hgm', hgB, hfg⟩ := Res.exists_measurable_rep hf
    (w := fun x => B * Real.exp (c * ‖x - z‖ / r)) (by fun_prop) (fun x => by positivity) hfB
  have hmean := Res.resolventMean_congr hfg η r b
  have hK := Res.abs_resolventMean_le hr hR1 hgm' hB z hgB
  obtain ⟨k1, k2, k3⟩ := Res.solves_of_measurable hr hD hR hc0 hA hgm' hB z hgB
  rw [hmean]
  refine ⟨fun x => (hK x).1.congr ((Res.resolventLaw_ac η r b x).ae_eq hfg.symm), k1, fun x =>
    ⟨(hK x).2.trans ?_, (k2 x).trans ?_⟩, fun φ hφ => (k3 φ hφ).trans ?_⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _
  · refine setIntegral_congr_ae MeasurableSet.univ (hfg.mono fun x hx _ => ?_)
    simp only [hx]

end PlanarDrift
