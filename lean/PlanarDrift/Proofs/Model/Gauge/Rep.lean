module

public import PlanarDrift.Proofs.Model.Gauge.Kernel
import Mathlib.Analysis.Real.Pi.Bounds

/-! The density as a convolution (§5.1, §6.1). With `m = 16η²`, `Λ = r⁻² + m` and the kernel
`Y` of `(Λ-Δ)⁻¹` one has at every point
`ρ(y) = ∫ (r⁻² + mρ(z)) Y(z-y) dz - ∫ ρ(w) η b(w)·∇Y(w-y) dw`,
and `ρ ≥ (3(1+16η²r²))⁻¹`. Proof: the second series gives `G = B + m G B` with the kernel `B` of
the first series, at every pair of points; integrate over the first variable, and use the recursion
of the terms of `B`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.GaugeLemmas

/-- The base mass of the kernel of the density at the length `r`. -/
@[expose] noncomputable def baseMass (η r : ℝ) : ℝ := (r ^ 2)⁻¹ + 16 * η ^ 2

/-- The kernel of `η b·∇(Λ-Δ)⁻¹`. -/
@[expose] noncomputable def gradKer (η : ℝ) (b : Plane → Plane) (Λ : ℝ) (w y : Plane) : ℝ :=
  η * ⟪b w, ∇ (yukawa Λ) (w - y)⟫

/-- The sum of the first series. -/
private noncomputable def bornSum (η : ℝ) (b : Plane → Plane) (Λ : ℝ) (x y : Plane) : ℝ :=
  ∑' n, bornTerm η b Λ n x y

theorem baseMass_pos {η r : ℝ} (hr : 0 < r) : 0 < baseMass η r := by unfold baseMass; positivity

theorem le_baseMass (η r : ℝ) : 16 * η ^ 2 ≤ baseMass η r := by
  unfold baseMass; linarith [show (0 : ℝ) ≤ (r ^ 2)⁻¹ by positivity]

private theorem q_lt : Real.pi / 8 < 0.4 := by linarith [Real.pi_lt_d2]

private theorem q_summable : Summable fun n : ℕ => (Real.pi / 8) ^ n :=
  summable_geometric_of_lt_one (by positivity) (by linarith [q_lt])

/-- The sum of a series of functions with summable norms in `L¹` is integrable. -/
theorem integrable_tsum_of_summable {F : ℕ → Plane → ℝ} (hF : ∀ n, Integrable (F n))
    (hm : AEStronglyMeasurable (fun x => ∑' n, F n x) volume)
    (hs : Summable fun n => ∫ x, ‖F n x‖) : Integrable fun x => ∑' n, F n x := by
  refine ⟨hm, ?_⟩
  calc ∫⁻ x, ‖∑' n, F n x‖ₑ ≤ ∫⁻ x, ∑' n, ‖F n x‖ₑ :=
        lintegral_mono fun x => enorm_tsum_le_tsum_enorm
    _ = ∑' n, ENNReal.ofReal (∫ x, ‖F n x‖) := by
        rw [lintegral_tsum fun n => (hF n).1.enorm]
        exact tsum_congr fun n => (ofReal_integral_norm_eq_lintegral_enorm (hF n)).symm
    _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun x => norm_nonneg _) hs]
        exact ENNReal.ofReal_lt_top

section Born

variable {η Λ : ℝ} {b : Plane → Plane}

private theorem measurable_bornSum (h : Resolvent.Born.Stmt) (hη : 0 ≤ η) (hΛ : 0 < Λ)
    (hΛη : 16 * η ^ 2 ≤ Λ) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    Measurable (Function.uncurry (bornSum η b Λ)) := by
  obtain ⟨hm, -, -, hs⟩ := h η Λ b hη hΛ hΛη hb hb1
  refine measurable_of_tendsto_metrizable (f := fun n q => ∑ i ∈ Finset.range n,
    Function.uncurry (bornTerm η b Λ i) q) (fun n => ?_) ?_
  · exact Finset.measurable_fun_sum _ fun i _ => hm i
  · exact tendsto_pi_nhds.2 fun q => (hs q.1 q.2).1.hasSum.tendsto_sum_nat

private theorem hasSum_left (h : Resolvent.Born.Stmt) (hη : 0 ≤ η) (hΛ : 0 < Λ)
    (hΛη : 16 * η ^ 2 ≤ Λ) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {g : Plane → ℝ} {H : ℝ}
    (hg : Measurable g) (hH : ∀ x, |g x| ≤ H) (y : Plane) :
    (∀ n, Integrable (fun z => g z * bornTerm η b Λ n z y) ∧
      ∫ z, |g z * bornTerm η b Λ n z y| ≤ H * (Λ⁻¹ * (Real.pi / 8) ^ n)) ∧
    Integrable (fun z => g z * bornSum η b Λ z y) ∧
    HasSum (fun n => ∫ z, g z * bornTerm η b Λ n z y) (∫ z, g z * bornSum η b Λ z y) := by
  obtain ⟨-, -, hi, hs⟩ := h η Λ b hη hΛ hΛη hb hb1
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have h1 (n : ℕ) : Integrable (fun z => g z * bornTerm η b Λ n z y) ∧
      ∫ z, |g z * bornTerm η b Λ n z y| ≤ H * (Λ⁻¹ * (Real.pi / 8) ^ n) := by
    have hint : Integrable fun z => g z * bornTerm η b Λ n z y :=
      (hi n y).1.bdd_mul hg.aestronglyMeasurable (.of_forall hH)
    refine ⟨hint, ?_⟩
    calc _ ≤ ∫ z, H * |bornTerm η b Λ n z y| := by
          refine integral_mono hint.abs ((hi n y).1.abs.const_mul H) fun z => ?_
          simp only [abs_mul]
          exact mul_le_mul_of_nonneg_right (hH z) (abs_nonneg _)
      _ ≤ _ := by rw [integral_const_mul]; gcongr; exact (hi n y).2
  have hsum : Summable fun n : ℕ => H * (Λ⁻¹ * (Real.pi / 8) ^ n) :=
    (q_summable.mul_left _).mul_left _
  have h2 : Summable fun n => ∫ z, ‖g z * bornTerm η b Λ n z y‖ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun z => norm_nonneg _)
      (fun n => (h1 n).2) hsum
  have e : (fun z => ∑' n, g z * bornTerm η b Λ n z y) = fun z => g z * bornSum η b Λ z y :=
    funext fun z => tsum_mul_left
  have h3 := hasSum_integral_of_summable_integral_norm (fun n => (h1 n).1) h2
  rw [e] at h3
  refine ⟨h1, ?_, h3⟩
  rw [← e]
  refine integrable_tsum_of_summable (fun n => (h1 n).1) ?_ h2
  rw [e]
  exact (hg.mul (measurable_bornSum h hη hΛ hΛη hb hb1).of_uncurry_right).aestronglyMeasurable

end Born

section Density

variable {η r : ℝ} {b : Plane → Plane}

private theorem measurable_bornDensity (h : Resolvent.Born.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    Measurable (Function.uncurry (bornDensity η b (baseMass η r))) :=
  (measurable_bornSum h hη (baseMass_pos hr) (le_baseMass η r) hb hb1).ennreal_ofReal

private theorem measurable_observedTerm (h : Resolvent.Born.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (k : ℕ) :
    Measurable (Function.uncurry (observedTerm η b (r ^ 2)⁻¹ (16 * η ^ 2) univ k)) := by
  have hB := measurable_bornDensity h hη hr hb hb1
  induction k with
  | zero => exact hB
  | succ k ih =>
    have h1 : Measurable fun q : (Plane × Plane) × Plane =>
        observedTerm η b (r ^ 2)⁻¹ (16 * η ^ 2) univ k q.1.1 q.2 *
          bornDensity η b (baseMass η r) q.2 q.1.2 :=
      (ih.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hB.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (h1.lintegral_prod_right' (ν := volume.restrict univ)).const_mul _

/-- `G = B + m G B` for the kernels, at every pair of points. -/
theorem greenDensity_eq (h : Resolvent.Born.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (x y : Plane) :
    greenDensity η b (r ^ 2)⁻¹ x y = bornDensity η b (baseMass η r) x y +
      ENNReal.ofReal (16 * η ^ 2) *
        ∫⁻ z, greenDensity η b (r ^ 2)⁻¹ x z * bornDensity η b (baseMass η r) z y := by
  have hB := measurable_bornDensity h hη hr hb hb1
  have e : ∫⁻ z, greenDensity η b (r ^ 2)⁻¹ x z * bornDensity η b (baseMass η r) z y =
      ∑' k, ∫⁻ z in univ, observedTerm η b (r ^ 2)⁻¹ (16 * η ^ 2) univ k x z *
        bornDensity η b (baseMass η r) z y := by
    have hm (k : ℕ) : AEMeasurable fun z => observedTerm η b (r ^ 2)⁻¹ (16 * η ^ 2) univ k x z *
        bornDensity η b (baseMass η r) z y :=
      ((measurable_observedTerm h hη hr hb hb1 k).of_uncurry_left.mul
        hB.of_uncurry_right).aemeasurable
    rw [Measure.restrict_univ, ← lintegral_tsum hm]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.tsum_mul_right]
    rfl
  rw [e, ← ENNReal.tsum_mul_left]
  exact tsum_eq_zero_add' ENNReal.summable

private theorem density_eq_sum (h : Resolvent.Born.Stmt) (hK : Resolvent.Kernel.Stmt) (hη : 0 ≤ η)
    (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (y : Plane) :
    density η b r y = ∫ z, ((r ^ 2)⁻¹ + 16 * η ^ 2 * density η b r z) *
      bornSum η b (baseMass η r) z y := by
  have hB := measurable_bornDensity h hη hr hb hb1
  have hS := h η (baseMass η r) b hη (baseMass_pos hr) (le_baseMass η r) hb hb1
  obtain ⟨C, hC, hρ⟩ := exists_density_le hK (η * r)
  obtain ⟨hρm, hρC⟩ := hρ η r b hη hr le_rfl hb hb1
  obtain ⟨-, -, hLm⟩ : True ∧ True ∧ Measurable (Function.uncurry (lawKer η b r)) := by
    obtain ⟨C, c, -, -, hK⟩ := exists_lawKer_weight hK (η * r)
    exact ⟨trivial, trivial, (hK η r b hη hr le_rfl hb hb1).1⟩
  have hn : ∀ᵐ z, 0 ≤ ((r ^ 2)⁻¹ + 16 * η ^ 2 * density η b r z) *
      bornSum η b (baseMass η r) z y := by
    filter_upwards [Measure.ae_ne volume y] with z hz
    exact mul_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity)
      (density_nonneg η b r z))) ((hS.2.2.2 z y).2 hz)
  have hi := (hasSum_left h hη (baseMass_pos hr) (le_baseMass η r) hb hb1
    (g := fun z => (r ^ 2)⁻¹ + 16 * η ^ 2 * density η b r z)
    (H := (r ^ 2)⁻¹ + 16 * η ^ 2 * C) ((hρm.const_mul _).const_add _) (fun z => by
      have := density_nonneg η b r z
      rw [abs_of_nonneg (by positivity)]
      have := hρC z
      gcongr) y).2.1
  have key : ENNReal.ofReal (density η b r y) = ENNReal.ofReal (∫ z,
      ((r ^ 2)⁻¹ + 16 * η ^ 2 * density η b r z) * bornSum η b (baseMass η r) z y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hn, ← lintegral_lawKer hK hη hr hb hb1]
    have e1 (x : Plane) : lawKer η b r x y =
        ENNReal.ofReal (r ^ 2)⁻¹ * bornDensity η b (baseMass η r) x y +
        ENNReal.ofReal (16 * η ^ 2) *
          ∫⁻ z, lawKer η b r x z * bornDensity η b (baseMass η r) z y := by
      rw [lawKer, greenDensity_eq h hη hr hb hb1, mul_add, mul_left_comm,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [lawKer, mul_assoc]
    have m1 : Measurable fun q : Plane × Plane =>
        lawKer η b r q.1 q.2 * bornDensity η b (baseMass η r) q.2 y :=
      hLm.mul (hB.of_uncurry_right.comp measurable_snd)
    simp only [e1]
    rw [lintegral_add_left (hB.of_uncurry_right.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_lintegral_swap m1.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (hB.of_uncurry_right.const_mul _)]
    refine lintegral_congr fun z => ?_
    rw [lintegral_mul_const _ hLm.of_uncurry_right, lintegral_lawKer hK hη hr hb hb1,
      ENNReal.ofReal_mul (add_nonneg (by positivity)
        (mul_nonneg (by positivity) (density_nonneg η b r z))),
      ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (density_nonneg η b r z)),
      ENNReal.ofReal_mul (p := 16 * η ^ 2) (by positivity), add_mul, mul_assoc]
    rfl
  exact (ENNReal.ofReal_eq_ofReal_iff (density_nonneg η b r y)
    (integral_nonneg_of_ae hn)).1 key

/-- The lower bound of the density. -/
theorem le_density (h : Resolvent.Born.Stmt) (hK : Resolvent.Kernel.Stmt) (hY : Bg.YukawaBasic.Stmt)
    (hη : 0 ≤ η) (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (y : Plane) :
    (3 * (1 + 16 * (η * r) ^ 2))⁻¹ ≤ density η b r y := by
  have hΛ : 0 < baseMass η r := baseMass_pos hr
  have hS := h η (baseMass η r) b hη hΛ (le_baseMass η r) hb hb1
  obtain ⟨C, hC, hρ⟩ := exists_density_le hK (η * r)
  obtain ⟨hρm, hρC⟩ := hρ η r b hη hr le_rfl hb hb1
  have hi := (hasSum_left h hη hΛ (le_baseMass η r) hb hb1
    (g := fun z => (r ^ 2)⁻¹ + 16 * η ^ 2 * density η b r z)
    (H := (r ^ 2)⁻¹ + 16 * η ^ 2 * C) ((hρm.const_mul _).const_add _) (fun z => by
      have := density_nonneg η b r z
      rw [abs_of_nonneg (by positivity)]
      have := hρC z
      gcongr) y).2.1
  obtain ⟨h1, h2, h3⟩ := hasSum_left h hη hΛ (le_baseMass η r) hb hb1
    (g := fun _ => (r ^ 2)⁻¹) (H := (r ^ 2)⁻¹) measurable_const
    (fun z => (abs_of_nonneg (by positivity)).le) y
  have e1 : ∫ z, (r ^ 2)⁻¹ * bornSum η b (baseMass η r) z y ≤ density η b r y := by
    rw [density_eq_sum h hK hη hr hb hb1]
    refine integral_mono_ae h2 hi ?_
    filter_upwards [Measure.ae_ne volume y] with z hz
    refine mul_le_mul_of_nonneg_right ?_ ((hS.2.2.2 z y).2 hz)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (density_nonneg η b r z))
  have e0 : ∫ z, (r ^ 2)⁻¹ * bornTerm η b (baseMass η r) 0 z y =
      (r ^ 2)⁻¹ * (baseMass η r)⁻¹ := by
    rw [integral_const_mul]
    congr 1
    rw [← (hY _ hΛ).2.2.2.1]
    exact integral_sub_right_eq_self (yukawa (baseMass η r)) y
  have e2 := h3.summable.hasSum.unique h3
  rw [h3.summable.tsum_eq_zero_add, e0] at e2
  have hq0 : 0 < Real.pi / 8 := by positivity
  have hq := q_lt
  have e3 : |∑' n, ∫ z, (r ^ 2)⁻¹ * bornTerm η b (baseMass η r) (n + 1) z y| ≤
      (r ^ 2)⁻¹ * (baseMass η r)⁻¹ * (2 / 3) := by
    have g1 : HasSum (fun n : ℕ => (r ^ 2)⁻¹ * (baseMass η r)⁻¹ * (Real.pi / 8) *
        (Real.pi / 8) ^ n) ((r ^ 2)⁻¹ * (baseMass η r)⁻¹ * (Real.pi / 8) * (1 - Real.pi / 8)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0.le (by linarith)).mul_left _
    rw [← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded g1 fun n => ?_).trans ?_
    · refine (norm_integral_le_integral_norm _).trans ((h1 (n + 1)).2.trans_eq ?_)
      rw [pow_succ]; ring
    · rw [mul_assoc _ (Real.pi / 8)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith
  have e4 := (abs_le.1 e3).1
  have e5 : (3 * (1 + 16 * (η * r) ^ 2))⁻¹ = (r ^ 2)⁻¹ * (baseMass η r)⁻¹ * (1 / 3) := by
    rw [baseMass]; field_simp
  rw [e5]
  linarith

theorem abs_gradKer_le (hη : 0 ≤ η) (hb1 : ∀ x, ‖b x‖ ≤ 1) (Λ : ℝ) (w y : Plane) :
    |gradKer η b Λ w y| ≤ η * ‖∇ (yukawa Λ) (w - y)‖ := by
  rw [gradKer, abs_mul, abs_of_nonneg hη]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) hη
  exact mul_le_of_le_one_left (norm_nonneg _) (hb1 w)

theorem integrable_gradKer (hY : Bg.YukawaBasic.Stmt) (hη : 0 ≤ η) {Λ : ℝ} (hΛ : 0 < Λ)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (y : Plane) :
    Integrable fun w => gradKer η b Λ w y := by
  have h1 : Integrable fun w => ∇ (yukawa Λ) (w - y) := (hY Λ hΛ).2.2.2.2.1.comp_sub_right y
  refine (h1.norm.const_mul η).mono' ?_ (.of_forall fun w => abs_gradKer_le hη hb1 Λ w y)
  exact (hb.aestronglyMeasurable.inner h1.1).const_mul η

/-- The density as a convolution, at every point. -/
theorem density_eq (h : Resolvent.Born.Stmt) (hK : Resolvent.Kernel.Stmt) (hY : Bg.YukawaBasic.Stmt)
    (hη : 0 ≤ η) (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (y : Plane) :
    density η b r y =
      (∫ z, ((r ^ 2)⁻¹ + 16 * η ^ 2 * density η b r z) * yukawa (baseMass η r) (z - y)) -
        ∫ w, density η b r w * gradKer η b (baseMass η r) w y := by
  set Λ := baseMass η r with hΛd
  have hΛ : 0 < Λ := baseMass_pos hr
  have hm := (h η Λ b hη hΛ (le_baseMass η r) hb hb1).1
  obtain ⟨C, hC, hρ⟩ := exists_density_le hK (η * r)
  obtain ⟨hρm, hρC⟩ := hρ η r b hη hr le_rfl hb hb1
  set g := fun z => (r ^ 2)⁻¹ + 16 * η ^ 2 * density η b r z with hg
  have hgm : Measurable g := (hρm.const_mul _).const_add _
  set H := (r ^ 2)⁻¹ + 16 * η ^ 2 * C with hH
  have hgH (z : Plane) : |g z| ≤ H := by
    have := density_nonneg η b r z
    rw [abs_of_nonneg (by positivity)]
    have := hρC z
    simp only [hg, hH]
    gcongr
  have hL (y : Plane) := hasSum_left h hη hΛ (le_baseMass η r) hb hb1 hgm hgH y
  have hsum (y : Plane) : HasSum (fun n => ∫ z, g z * bornTerm η b Λ n z y)
      (density η b r y) := by
    rw [density_eq_sum h hK hη hr hb hb1]
    exact (hL y).2.2
  have hk := integrable_gradKer hY hη hΛ hb hb1 y
  have hstep (n : ℕ) : ∫ z, g z * bornTerm η b Λ (n + 1) z y =
      -∫ w, (∫ z, g z * bornTerm η b Λ n z w) * gradKer η b Λ w y := by
    set F : Plane × Plane → ℝ := fun q => g q.1 * bornTerm η b Λ n q.1 q.2 *
      gradKer η b Λ q.2 y with hF
    have hFm : AEStronglyMeasurable F (volume.prod volume) :=
      ((hgm.comp measurable_fst).mul (hm n)).aestronglyMeasurable.mul hk.1.comp_snd
    have hFi : Integrable F (volume.prod volume) := by
      rw [integrable_prod_iff' hFm]
      refine ⟨.of_forall fun w => ((hL w).1 n).1.mul_const (gradKer η b Λ w y), ?_⟩
      refine (hk.abs.const_mul (H * (Λ⁻¹ * (Real.pi / 8) ^ n))).mono'
        hFm.norm.prod_swap.integral_prod_right' (.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
      simp only [hF, norm_mul, Real.norm_eq_abs]
      rw [integral_mul_const]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simpa only [abs_mul] using ((hL w).1 n).2
    have e1 : ∫ z, g z * bornTerm η b Λ (n + 1) z y = -∫ z, ∫ w, F (z, w) := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [bornTerm, hF, mul_neg, mul_assoc, integral_const_mul]
      rfl
    rw [e1, integral_integral_swap (f := fun z w => F (z, w)) hFi]
    simp only [hF, integral_mul_const]
  have habs (n : ℕ) (w : Plane) : |∫ z, g z * bornTerm η b Λ n z w| ≤
      H * (Λ⁻¹ * (Real.pi / 8) ^ n) := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans ((hL w).1 n).2
  have hint (n : ℕ) : Integrable
      fun w => (∫ z, g z * bornTerm η b Λ n z w) * gradKer η b Λ w y := by
    refine hk.bdd_mul (c := H * (Λ⁻¹ * (Real.pi / 8) ^ n)) ?_ (.of_forall fun w => ?_)
    · exact ((hgm.comp measurable_fst).mul (hm n)).stronglyMeasurable.integral_prod_left'
        |>.aestronglyMeasurable
    · exact habs n w
  have hs2 : Summable fun n =>
      ∫ w, ‖(∫ z, g z * bornTerm η b Λ n z w) * gradKer η b Λ w y‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun w => norm_nonneg _) (fun n => ?_)
      (((q_summable.mul_left Λ⁻¹).mul_left H).mul_right (∫ w, |gradKer η b Λ w y|))
    rw [← integral_const_mul]
    refine integral_mono (hint n).norm (hk.abs.const_mul _) fun w => ?_
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (habs n w) (abs_nonneg _)
  have h1 := hasSum_integral_of_summable_integral_norm hint hs2
  have e2 (w : Plane) : ∑' n, (∫ z, g z * bornTerm η b Λ n z w) * gradKer η b Λ w y =
      density η b r w * gradKer η b Λ w y := by
    rw [tsum_mul_right, (hsum w).tsum_eq]
  simp only [e2] at h1
  have h2 := h1.neg
  simp only [← hstep] at h2
  have h3 := (hasSum_nat_add_iff' (f := fun n => ∫ z, g z * bornTerm η b Λ n z y) 1).2 (hsum y)
  have h4 := h3.unique h2
  rw [Finset.sum_range_one] at h4
  have h5 : ∫ z, g z * bornTerm η b Λ 0 z y = ∫ z, g z * yukawa Λ (z - y) := rfl
  change _ = (∫ z, g z * yukawa Λ (z - y)) - _
  rw [← h5]
  linarith

end Density

end PlanarDrift.GaugeLemmas
