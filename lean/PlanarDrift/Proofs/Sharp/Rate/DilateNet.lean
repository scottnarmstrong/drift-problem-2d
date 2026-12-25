module

public import PlanarDrift.Proofs.Bg.Kernels.ExpDecay
public import PlanarDrift.Proofs.Bg.Spaces.Skew
public import PlanarDrift.Proofs.Excess.Theorems.Rescale
public import PlanarDrift.Proofs.Sharp.Rate.Bounds

/-! Target `Sharp.DilateNet`, §13.3: the upper bound in (13.8) for all real `R`, from the
powers of two and finitely many dilated test functions.

With `R = θ r` and `s = θ / θᵢ`, the integral of `(u^θ - x₁) Δφ(·/θᵢ)` is pulled back to `V`, where
`Δφ` is compared with `s² Δφ(s ·)`; so one neighbourhood of `s = 1` serves all `θᵢ`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

namespace DilateNet

open Kernels MainSteps

variable {U V W : Set Plane} {φ : Plane → ℝ}

/-! ### The Laplacian of a test function -/

theorem isTest_laplacian (hφ : IsTest U φ) : IsTest U (Δ φ) := by
  have h (i : Fin 2) : IsTest U (pd i (pd i φ)) := (hφ.fderiv_apply _).fderiv_apply _
  have e : Δ φ = pd 0 (pd 0 φ) + pd 1 (pd 1 φ) := funext (laplacian_eq_lap hφ.contDiff)
  rw [e]
  exact (h 0).add (h 1)

theorem laplacian_dilate (h : ContDiff ℝ (⊤ : ℕ∞) φ) (c : ℝ) (x : Plane) :
    Δ (fun y => φ (c • y)) x = c ^ 2 * Δ φ (c • x) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun y : Plane => c • y := by fun_prop
  have e1 {ψ : Plane → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin 2) (x : Plane) :
      pd i (fun y => ψ (c • y)) x = c * pd i ψ (c • x) := by
    have h1 : HasFDerivAt (fun y : Plane => c • y) (c • ContinuousLinearMap.id ℝ Plane) x :=
      (hasFDerivAt_id x).const_smul c
    have h2 := ((h.differentiable (by simp) (c • x)).hasFDerivAt.comp x h1).fderiv
    unfold pd
    rw [show (fun y => ψ (c • y)) = ψ ∘ fun y => c • y from rfl, h2]
    simp
  have e2 (i : Fin 2) : pd i (pd i fun y => φ (c • y)) x = c ^ 2 * pd i (pd i φ) (c • x) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun y => pd i φ (c • y) := (contDiff_pd h i).comp hc
    rw [funext (e1 h i), pd_const_mul h1, e1 (contDiff_pd h i)]
    ring
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun y => φ (c • y) := h.comp hc
  rw [laplacian_eq_lap h2, laplacian_eq_lap h]
  simp only [lap, e2]
  ring

/-- A dilated test function. -/
theorem isTest_dilate {c : ℝ} (hc : c ≠ 0) (hφ : IsTest U φ) :
    IsTest ((c • ·) ⁻¹' U) fun x => φ (c • x) := by
  simpa only [zero_add] using Spaces.isTest_comp_affine (z := 0) hφ hc

/-! ### The equation -/

theorem mono_sol {β : Plane → Plane} {u : Plane → ℝ} {p : Plane → Plane} (hW : IsOpen W)
    (hWV : W ⊆ V) (h : IsHomogeneousSol V β u p) : IsHomogeneousSol W β u p where
  isH1 := h.isH1.mono hW hWV
  eqn ψ hψ := by
    have key : ∀ f : Plane → ℝ, (∀ x ∉ W, f x = 0) → ∫ x in W, f x = ∫ x in V, f x :=
      fun f hf => by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf,
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf x fun h => hx (hWV h)]
    rw [key _ fun x hx => by rw [hψ.gradient_eq_zero_of_notMem hx, inner_zero_right],
      key _ fun x hx => by rw [hψ.eq_zero_of_notMem hx, mul_zero]]
    exact h.eqn ψ (hψ.mono hWV)

theorem const_mul_sol {β : Plane → Plane} {u : Plane → ℝ} {p : Plane → Plane} (c : ℝ)
    (h : IsHomogeneousSol V β u p) : IsHomogeneousSol V β (fun x => c * u x) (c • p) where
  isH1 := h.isH1.const_smul c
  eqn ψ hψ := by
    have h1 := h.eqn ψ hψ
    simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, mul_assoc,
      integral_const_mul]
    rw [← mul_add, h1, mul_zero]

/-- The function `u^θ(y) = θ u(y/θ)` solves the equation at the length `r`, `R = θ r`. -/
theorem exists_dilate_sol {η θ r : ℝ} {b : Plane → Plane} {u : Plane → ℝ} {p : Plane → Plane}
    (hθ : 0 < θ) (h : IsHomogeneousSol V (fun x => (η * (θ * r)) • b ((θ * r) • x)) u p) :
    ∃ q, IsHomogeneousSol ((θ⁻¹ • ·) ⁻¹' V) (fun x => (η * r) • b (r • x))
      (fun y => θ * u (θ⁻¹ • y)) q := by
  have h0 : IsH10 V (fun x => u x - u x) (∇ (0 : Plane → ℝ)) := by
    simp only [sub_self]
    exact (IsTest.zero (U := V)).isH10
  have h1 : SolvesDirichlet V 1 (fun x => (η * (θ * r)) • b ((θ * r) • x)) 0 u u :=
    ⟨p, _, h.isH1, h0, fun ψ hψ => by simpa using h.eqn ψ hψ⟩
  have h2 := solvesDirichlet_dilation (inv_pos.2 hθ) h1
  simp only [Pi.zero_apply, mul_zero] at h2
  obtain ⟨q, hq⟩ := isHomogeneousSol_of_solves h2
  have e : (fun x : Plane => θ⁻¹ • (η * (θ * r)) • b ((θ * r) • θ⁻¹ • x)) =
      fun x => (η * r) • b (r • x) := by
    funext x
    rw [smul_smul, smul_smul, show θ⁻¹ * (η * (θ * r)) = η * r by field_simp,
      show θ * r * θ⁻¹ = r by field_simp]
  rw [e] at hq
  exact ⟨_, const_mul_sol θ hq⟩

/-! ### The rate -/

/-- The rates at `r` and `R` are close for `R / 2 ≤ r ≤ R` and large `R`. -/
theorem eventually_rate {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ R : ℝ in atTop, ∀ r : ℝ, R / 2 ≤ r → r ≤ R →
    rateSize r ≤ (1 + κ) * rateSize R ∧ rateSize R ≤ 2 * rateSize r := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
    (Real.log 2 + max (Real.log 2 / κ) (Real.exp 1)), eventually_gt_atTop 0] with R hR hR0 r h1 h2
  have hr0 : 0 < r := (half_pos hR0).trans_le h1
  have a1 : Real.log R - Real.log 2 ≤ Real.log r := by
    rw [← Real.log_div hR0.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) h1
  have a2 : Real.log r ≤ Real.log R := Real.log_le_log hr0 h2
  have a3 : Real.log 2 / κ ≤ Real.log r := by
    linarith only [hR, a1, le_max_left (Real.log 2 / κ) (Real.exp 1)]
  have a4 : Real.exp 1 ≤ Real.log r := by
    linarith only [hR, a1, le_max_right (Real.log 2 / κ) (Real.exp 1)]
  have a5 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have a6 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]
  rw [div_le_iff₀ hκ] at a3
  unfold rateSize
  set l := Real.log r
  set L := Real.log R
  have hl : 0 < l := by linarith only [a4, a5]
  have hL : 0 < L := hl.trans_le a2
  have b1 : 1 ≤ Real.log l := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) a4
  have b2 : Real.log l ≤ Real.log L := Real.log_le_log hl a2
  have b3 : Real.log L ≤ 2 * Real.log l := by
    have : Real.log L ≤ Real.log (2 * l) := Real.log_le_log hL (by linarith only [a1, a4, a5, a6])
    rw [Real.log_mul two_ne_zero hl.ne'] at this
    linarith only [this, b1, a6]
  have b4 : 0 ≤ Real.log l := zero_le_one.trans b1
  have b5 : 0 ≤ Real.log L := b4.trans b2
  constructor
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (div_nonneg b5 hL.le), div_le_iff₀ hl]
    have c1 : L ≤ (1 + κ) * l := by linarith only [a1, a3]
    have c2 : (0 : ℝ) ≤ Real.log L / L := div_nonneg b5 hL.le
    calc Real.log l ≤ Real.log L / L * L := by rwa [div_mul_cancel₀ _ hL.ne']
      _ ≤ Real.log L / L * ((1 + κ) ^ 2 * l) := by
        refine mul_le_mul_of_nonneg_left (c1.trans ?_) c2
        exact mul_le_mul_of_nonneg_right
          (le_self_pow₀ (le_add_of_nonneg_right hκ.le) two_ne_zero) hl.le
      _ = _ := by ring
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (div_nonneg b4 hl.le)]
    calc Real.log L / L ≤ 2 * Real.log l / l := by gcongr
      _ ≤ 2 ^ 2 * (Real.log l / l) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg b4 hl.le)

/-! ### The dilations near one -/

/-- One neighbourhood of `s = 1` for the comparison of `Δφ` with `s² Δφ(s ·)`. -/
theorem exists_delta (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hφ : IsTest V φ)
    {L : Set Plane} (hL : IsCompact L) (hLV : L ⊆ V) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s - 1| < δ → (∀ x ∈ L, s⁻¹ • x ∈ V) ∧
      (∀ x ∈ V, |Δ φ x - s ^ 2 * Δ φ (s • x)| ≤ κ) ∧ 0 < s ∧ s⁻¹ ≤ 1 + κ := by
  have hc : Continuous (Δ φ) := (isTest_laplacian hφ).continuous
  have hi : ContinuousAt (fun s : ℝ => s⁻¹) 1 := continuousAt_inv₀ one_ne_zero
  have h1 : ∀ᶠ s : ℝ in 𝓝 1, ∀ x ∈ L, s⁻¹ • x ∈ V := by
    refine hL.eventually_forall_of_forall_eventually fun x hx => ?_
    have hf : ContinuousAt (fun z : ℝ × Plane => z.1⁻¹ • z.2) (1, x) :=
      (ContinuousAt.comp (f := Prod.fst) (x := ((1 : ℝ), x)) hi continuousAt_fst).smul
        continuousAt_snd
    exact hf.eventually_mem (hV.mem_nhds (by simpa using hLV hx))
  have h2 : ∀ᶠ s : ℝ in 𝓝 1, ∀ x ∈ closure V, |Δ φ x - s ^ 2 * Δ φ (s • x)| < κ := by
    refine hVb.isCompact_closure.eventually_forall_of_forall_eventually fun x _ => ?_
    have hf : Continuous fun z : ℝ × Plane => |Δ φ z.2 - z.1 ^ 2 * Δ φ (z.1 • z.2)| := by
      fun_prop
    exact hf.continuousAt.eventually_lt_const (by simpa using hκ)
  have h3 : ∀ᶠ s : ℝ in 𝓝 1, 0 < s ∧ s⁻¹ < 1 + κ :=
    (lt_mem_nhds one_pos).and (hi.eventually_lt_const (by simpa using hκ))
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := H (by rwa [Real.dist_eq])
  exact ⟨c1, fun x hx => (c2 x (subset_closure hx)).le, c3, c4.le⟩

/-- A point of the net of mesh `1 / m`. -/
theorem exists_net {m : ℕ} (hm : 0 < m) {θ : ℝ} (hθ : θ ∈ Icc (1 : ℝ) 2) :
    ∃ i : Fin (m + 1), |θ / (1 + (i : ℝ) / m) - 1| ≤ 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : 0 ≤ (θ - 1) * m := mul_nonneg (by linarith [hθ.1]) hm'.le
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one ((θ - 1) * m)
  have h3 : ⌊(θ - 1) * m⌋₊ < m + 1 := by
    refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
    exact mul_le_of_le_one_left hm'.le (by linarith only [hθ.2])
  refine ⟨⟨_, h3⟩, ?_⟩
  simp only
  set k : ℝ := (⌊(θ - 1) * m⌋₊ : ℝ)
  have hk : 0 ≤ k / m := by positivity
  have e1 : k / m ≤ θ - 1 := by rwa [div_le_iff₀ hm']
  have e2 : θ - 1 ≤ k / m + 1 / m := by rw [← add_div, le_div_iff₀ hm']; exact h2.le
  have hd : 1 ≤ 1 + k / m := le_add_of_nonneg_right hk
  have h4 : 0 ≤ θ - (1 + k / m) := by linarith only [e1]
  rw [div_sub_one (one_pos.trans_le hd).ne', abs_of_nonneg (div_nonneg h4 (zero_le_one.trans hd))]
  exact (div_le_self h4 hd).trans (by linarith only [e2])

/-! ### Integrals -/

/-- The inequality of Hölder on a set of finite measure. -/
theorem abs_integral_le {μ : Measure Plane} [IsFiniteMeasure μ] {g e : Plane → ℝ} {κ G : ℝ}
    (hκ : 0 ≤ κ) (hG : 0 ≤ G) (hg : MemLp g 2 μ) (hgG : eLpNorm g 2 μ ≤ ENNReal.ofReal G)
    (he : ∀ᵐ x ∂μ, |e x| ≤ κ) :
    |∫ x, g x * e x ∂μ| ≤ κ * (G * (μ univ ^ (1 / 2 : ℝ)).toReal) := by
  have hg1 : Integrable g μ := hg.integrable one_le_two
  have hfin : μ univ ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)
  have h1 : ∫ x, ‖g x‖ ∂μ ≤ G * (μ univ ^ (1 / 2 : ℝ)).toReal := by
    rw [integral_norm_eq_lintegral_enorm hg1.1, ← eLpNorm_one_eq_lintegral_enorm hg1.1]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hg.aestronglyMeasurable).trans ?_
    rw [ENNReal.ofReal_mul hG, ENNReal.ofReal_toReal hfin]
    norm_num
    gcongr
  calc |∫ x, g x * e x ∂μ| ≤ ∫ x, κ * ‖g x‖ ∂μ := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hg1.norm.const_mul κ) (he.mono fun x hx => ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h1 hκ

/-- The norm in `L²` of `φ(·/θ)`. -/
theorem sqrt_integral_dilate {θ : ℝ} (hθ : 0 < θ) (φ : Plane → ℝ) :
    √(∫ x, φ (θ⁻¹ • x) ^ 2) = θ * √(∫ x, φ x ^ 2) := by
  have h := Measure.integral_comp_smul (volume : Measure Plane) (fun x => φ x ^ 2) θ⁻¹
  rw [h, finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hθ.le]

/-- The integral at the length `R` through that at the length `r`, up to the error `Δφ - s²Δφ(s·)`
with `s = θ / t`. -/
theorem integral_eq {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) (hφ : IsTest V φ)
    (hWV : W ⊆ (θ⁻¹ • ·) ⁻¹' V)
    (hφt : IsTest W fun x => φ (t⁻¹ • x)) {u : Plane → ℝ}
    (hg : MemLp (fun x => u x - x 0) 2 (volume.restrict V)) :
    ∫ x in V, (u x - x 0) * Δ φ x =
      θ⁻¹ * (∫ y in W, (θ * u (θ⁻¹ • y) - y 0) * Δ (fun x => φ (t⁻¹ • x)) y) +
      ∫ x in V, (u x - x 0) * (Δ φ x - (θ / t) ^ 2 * Δ φ ((θ / t) • x)) := by
  have hψ := isTest_laplacian hφt
  have h1 : ∫ y in W, (θ * u (θ⁻¹ • y) - y 0) * Δ (fun x => φ (t⁻¹ • x)) y =
      ∫ y in (θ⁻¹ • ·) ⁻¹' V, (θ * u (θ⁻¹ • y) - y 0) * Δ (fun x => φ (t⁻¹ • x)) y := by
    have hz : ∀ y ∉ W, (θ * u (θ⁻¹ • y) - y 0) * Δ (fun x => φ (t⁻¹ • x)) y = 0 := fun y hy => by
      rw [hψ.eq_zero_of_notMem hy, mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hz x fun h => hx (hWV h)]
  have h2 : θ⁻¹ * (∫ y in W, (θ * u (θ⁻¹ • y) - y 0) * Δ (fun x => φ (t⁻¹ • x)) y) =
      ∫ x in V, (u x - x 0) * ((θ / t) ^ 2 * Δ φ ((θ / t) • x)) := by
    rw [h1, ← setIntegral_dilation (U := V) (inv_pos.2 hθ), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [laplacian_dilate hφ.contDiff, PiLp.smul_apply, smul_eq_mul, smul_smul]
    rw [show θ / t * θ⁻¹ = t⁻¹ by field_simp]
    field_simp
  have hs : MemLp (fun x : Plane => (θ / t) ^ 2 * Δ φ ((θ / t) • x)) 2 (volume.restrict V) := by
    have h3 := isTest_dilate (div_pos hθ ht).ne' (isTest_laplacian hφ)
    exact (h3.memLp 2 _).const_mul _
  have i1 : Integrable (fun x => (u x - x 0) * ((θ / t) ^ 2 * Δ φ ((θ / t) • x)))
      (volume.restrict V) := hg.integrable_mul hs
  have i2 : Integrable (fun x => (u x - x 0) * Δ φ x) (volume.restrict V) :=
    hg.integrable_mul ((isTest_laplacian hφ).memLp 2 _)
  rw [h2, ← sub_eq_iff_eq_add', ← integral_sub i2 i1]
  exact integral_congr_ae (.of_forall fun x => by ring)

end DilateNet

open DilateNet MainSteps

/-- §13.3, (13.8) for all real `R`. -/
theorem Sharp.DilateNet.proof : Sharp.DilateNet.Stmt := by
  intro V φ M ε hV hVb hφ hε
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hφ.compact hV hφ.support
  set A : ℝ := √(8 * Real.pi) * √(∫ x, φ x ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  set B : ℝ := max M 0 * (volume.restrict V univ ^ (1 / 2 : ℝ)).toReal with hB
  have hB0 : 0 ≤ B := by positivity
  set κ : ℝ := min 1 (ε / (3 * A + 2 + B)) with hκd
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκε : κ * (3 * A + 2 + B) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨δ, hδ, H⟩ := exists_delta hV hVb hφ hL hLV hκ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hm0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  let t : Fin (m + 1 + 1) → ℝ := fun i => 1 + (i : ℝ) / ((m + 1 : ℕ) : ℝ)
  have ht1 (i) : 1 ≤ t i := le_add_of_nonneg_right (by positivity)
  have ht0 (i) : 0 < t i := one_pos.trans_le (ht1 i)
  have ht2 (i) : t i ≤ 2 := by
    have : (i : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hm0]; exact_mod_cast Nat.lt_succ_iff.1 i.2
    simp only [t]; linarith
  have hφL : IsTest (interior L) φ := ⟨hφ.contDiff, hφ.compact, hKL⟩
  have hW (i) : IsTest (((t i)⁻¹ • ·) ⁻¹' interior L) fun x => φ ((t i)⁻¹ • x) :=
    isTest_dilate (inv_ne_zero (ht0 i).ne') hφL
  have hWo (i) : IsOpen (((t i)⁻¹ • · : Plane → Plane) ⁻¹' interior L) :=
    isOpen_interior.preimage (continuous_const_smul _)
  refine ⟨m + 1 + 1, t, fun i => ((t i)⁻¹ • ·) ⁻¹' interior L, 8 * max M 0,
    fun i => ⟨⟨ht1 i, ht2 i⟩, hWo i, ?_, hW i⟩, fun η b hU => ?_⟩
  · beta_reduce
    rw [preimage_smul₀ (inv_ne_zero (ht0 i).ne')]
    exact (hL.isBounded.subset interior_subset).smul₀ _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => hU i κ hκ)
  filter_upwards [eventually_rate hκ, eventually_ge_atTop ((2 : ℝ) ^ N), eventually_ge_atTop 1]
    with R hrate hRN hR1 u p hu hun
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hR1 one_lt_two
  have hNn : N ≤ n := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ one_lt_two).1 (hRN.trans_lt hn2))
  have hr : (0 : ℝ) < 2 ^ n := by positivity
  rw [pow_succ] at hn2
  obtain ⟨r1, r2⟩ := hrate (2 ^ n) (by linarith) hn1
  obtain ⟨θ, hθd⟩ : ∃ θ, θ = R / 2 ^ n := ⟨_, rfl⟩
  have hθR : R = θ * 2 ^ n := by rw [hθd, div_mul_cancel₀ _ hr.ne']
  have hθ1 : 1 ≤ θ := by rw [hθd, one_le_div hr]; exact hn1
  have hθ2 : θ ≤ 2 := by rw [hθd, div_le_iff₀ hr]; linarith
  have hθ : 0 < θ := by linarith
  obtain ⟨i, hi⟩ := exists_net (Nat.succ_pos m) ⟨hθ1, hθ2⟩
  obtain ⟨s1, s2, s3, s4⟩ := H (θ / t i) (hi.trans_lt (by simpa using hm))
  have hWV : ((t i)⁻¹ • · : Plane → Plane) ⁻¹' interior L ⊆ (θ⁻¹ • ·) ⁻¹' V := fun y hy => by
    have := s1 _ (interior_subset hy)
    rwa [smul_smul, inv_div, show t i / θ * (t i)⁻¹ = θ⁻¹ by
      have := (ht0 i).ne'; field_simp] at this
  have ρ0 := rateSize_nonneg R
  have ρ1 := rateSize_nonneg (2 ^ n)
  have hMρ : 0 ≤ max M 0 * rateSize R := mul_nonneg (le_max_right _ _) ρ0
  have hun' : eLpNorm (fun x => u x - x 0) 2 (volume.restrict V) ≤
      ENNReal.ofReal (max M 0 * rateSize R) :=
    hun.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) ρ0))
  have hg : MemLp (fun x => u x - x 0) 2 (volume.restrict V) :=
    hu.isH1.memLp.sub (isH1_coord_zero hV hVb).memLp
  rw [hθR] at hu
  obtain ⟨q, hq⟩ := exists_dilate_sol hθ hu
  have hv : eLpNorm (fun y => θ * u (θ⁻¹ • y) - y 0) 2
      (volume.restrict (((t i)⁻¹ • ·) ⁻¹' interior L)) ≤
      ENNReal.ofReal (8 * max M 0 * rateSize (2 ^ n)) := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hWV le_rfl)).trans ?_
    have e1 : (fun y : Plane => θ * u (θ⁻¹ • y) - y 0) =
        θ • fun y => u (θ⁻¹ • y) - (θ⁻¹ • y) 0 := by
      funext y
      simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
    have e2 := eLpNorm_dilation (U := V) (inv_pos.2 hθ) fun x : Plane => u x - x 0
    have e3 : eLpNorm (fun y : Plane => u (θ⁻¹ • y) - (θ⁻¹ • y) 0) 2
        (volume.restrict ((θ⁻¹ • ·) ⁻¹' V)) =
        ENNReal.ofReal θ * eLpNorm (fun x => u x - x 0) 2 (volume.restrict V) := by
      rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul hθ.le, mul_inv_cancel₀ hθ.ne', ENNReal.ofReal_one,
        one_mul]
    rw [e1, eLpNorm_const_smul, e3, Real.enorm_eq_ofReal hθ.le]
    calc _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal θ * ENNReal.ofReal (max M 0 * rateSize R)) := by
          gcongr
      _ = ENNReal.ofReal (θ * (θ * (max M 0 * rateSize R))) := by
          rw [ENNReal.ofReal_mul hθ.le, ENNReal.ofReal_mul hθ.le]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc θ * (θ * (max M 0 * rateSize R))
              ≤ 2 * (2 * (max M 0 * (2 * rateSize (2 ^ n)))) :=
                mul_le_mul hθ2 (mul_le_mul hθ2 (mul_le_mul_of_nonneg_left r2 (le_max_right _ _))
                  hMρ zero_le_two) (mul_nonneg hθ.le hMρ) zero_le_two
            _ = _ := by ring
  have hmain := hN n hNn i _ q (mono_sol (hWo i) hWV hq) hv
  rw [sqrt_integral_dilate (ht0 i)] at hmain
  have : IsFiniteMeasure (volume.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  have herr := abs_integral_le hκ.le hMρ hg hun'
    ((ae_restrict_iff' hV.measurableSet).2 (.of_forall s2))
  rw [integral_eq hθ (ht0 i) hφ hWV (hW i) hg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (inv_pos.2 hθ)]
  have f0 : 0 ≤ (1 + κ) * A + κ :=
    add_nonneg (mul_nonneg (add_pos one_pos hκ).le hA0) hκ.le
  have f1 : θ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hθ1
  rw [inv_div] at s4
  have f2 : θ⁻¹ * (√(8 * Real.pi) * (t i * √(∫ x, φ x ^ 2)) + κ) ≤ (1 + κ) * A + κ := by
    calc _ = t i / θ * A + θ⁻¹ * κ := by rw [hA]; ring
      _ ≤ (1 + κ) * A + 1 * κ :=
        add_le_add (mul_le_mul_of_nonneg_right s4 hA0) (mul_le_mul_of_nonneg_right f1 hκ.le)
      _ = _ := by ring
  have f3 : κ * κ ≤ κ := mul_le_of_le_one_left hκ.le hκ1
  have f4 : ((1 + κ) * A + κ) * (1 + κ) + κ * B ≤ A + ε := by
    linarith only [hκε, f3, mul_le_mul_of_nonneg_right f3 hA0]
  calc _ ≤ θ⁻¹ * ((√(8 * Real.pi) * (t i * √(∫ x, φ x ^ 2)) + κ) * rateSize (2 ^ n)) +
        κ * (max M 0 * rateSize R * (volume.restrict V univ ^ (1 / 2 : ℝ)).toReal) :=
        add_le_add (mul_le_mul_of_nonneg_left hmain (inv_pos.2 hθ).le) herr
    _ ≤ ((1 + κ) * A + κ) * ((1 + κ) * rateSize R) + κ * B * rateSize R := by
        rw [← mul_assoc]
        refine add_le_add (mul_le_mul f2 r1 ρ1 f0) (le_of_eq ?_)
        rw [hB]; ring
    _ = (((1 + κ) * A + κ) * (1 + κ) + κ * B) * rateSize R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right f4 ρ0

end PlanarDrift
