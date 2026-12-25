module

public import PlanarDrift.Proofs.Residual.Tests.Slices
public import PlanarDrift.Proofs.Residual.AssemblyScales
import PlanarDrift.Proofs.Bg.Basic.Vector
public import PlanarDrift.Proofs.Closing.Model1
public import PlanarDrift.Proofs.Closing.Residual1

/-! `Residual.TestsField`, Lemma 11.2 (i), §11.1: the residual at a point is the
sum over the slices of the pairings with the kernels, each pairing is at most the seminorm at its
scale, and the kernel of an increment has the additional factor `|x-y|/t`. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace PlanarDrift.ResidualTests

open Kernels

/-- The equation of §11.1 in units of `r`, for one drift: all fields are measurable and bounded. -/
theorem rescaled_equation {η r σ : ℝ} (hη : 0 < η) (hr : 0 < r) (b : Drift) :
    ∃ (H u : Plane → Plane) (q : Plane → ℝ) (B : ℝ),
      u = rescale 0 r (r • residual η b r) ∧ rhsPair η b r σ 0 r = pairing H q ∧ Measurable H ∧
      Measurable q ∧ Continuous u ∧ (∀ x, ‖H x‖ ≤ B ∧ |q x| ≤ B ∧ ‖u x‖ ≤ B) ∧
      ∀ φ : Plane → Plane, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∫ y, ⟪u y, resolventOp σ φ y⟫ = pairing H q φ := by
  obtain ⟨C, hC, h1⟩ := Gauge.Density.proof (η * r)
  obtain ⟨C', h2⟩ := Gauge.Residual.proof (η * r)
  obtain ⟨c1, b1, -⟩ := h1 η r b hη.le hr le_rfl b.measurable_coe b.norm_value_le
  obtain ⟨c2, b2, -⟩ := h2 η r b hη.le hr le_rfl b.measurable_coe b.norm_value_le
  have ca : Continuous fun x : Plane => (0 : Plane) + r • x := by fun_prop
  have hρ (y : Plane) : |density η b r y| ≤ C := by
    rw [abs_of_nonneg ((inv_nonneg.2 (by linarith)).trans (b1 y).1)]
    exact (b1 y).2
  refine ⟨rescale 0 r fun y => (r * η * density η b r y) • b y, rescale 0 r (r • residual η b r),
    rescale 0 r fun y => (σ - 1) * density η b r y,
    max (r * η * C) (max (|σ - 1| * C) (r * (C' * η))), rfl, rfl,
    ((c1.measurable.const_mul (r * η)).smul b.measurable_coe).comp ca.measurable,
    (c1.measurable.const_mul (σ - 1)).comp ca.measurable,
    (c2.continuous.const_smul r).comp ca, fun x => ⟨?_, ?_, ?_⟩, fun φ hφ hc => ?_⟩
  · refine le_trans ?_ (le_max_left _ _)
    rw [rescale, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (b.norm_value_le _)).trans (by gcongr; exact hρ _)
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    rw [rescale, abs_mul]
    gcongr
    exact hρ _
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    rw [rescale, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le]
    gcongr
    exact (b2 _).1
  · exact (Residual.Flux.proof η r σ b 0 φ hη hr (hφ.of_le (WithTop.coe_le_coe.2 le_top)) hc).1

/-- The bound `C` of `Residual.SliceBound`. -/
@[expose] def IsSliceConst (C : ℝ) : Prop :=
  ∀ (H : Plane → Plane) (q : Plane → ℝ) (B : ℝ), Measurable H → Measurable q →
    (∀ x, ‖H x‖ ≤ B ∧ |q x| ≤ B) → ∀ (t A : ℝ), 0 < t → t ≤ 1 → SeminormLE (pairing H q) t A →
    ∀ (x : Plane) (K : Plane → Plane), ContDiff ℝ (⊤ : ℕ∞) K →
      (∀ i ≤ 10, ∀ y, t ^ i * ‖iteratedFDeriv ℝ i K y‖ ≤ Real.exp (-(‖y - x‖ / (4 * t)))) →
      |pairing H q K| ≤ C * A * Real.exp (‖x‖ / 8)

/-- `Residual.SliceBound` with a factor, at the scale `t = 2⁻ʲ`. -/
theorem slice_bound_mul {C : ℝ} (hC : IsSliceConst C) {H : Plane → Plane} {q : Plane → ℝ} {B : ℝ}
    (hH : Measurable H) (hq : Measurable q) (hB : ∀ x, ‖H x‖ ≤ B ∧ |q x| ≤ B) {j : ℕ} {A M : ℝ}
    (hA : SeminormLE (pairing H q) ((1 / 2 : ℝ) ^ j) A) (hM : 0 < M) (x : Plane)
    {K : Plane → Plane} (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    (h : ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i K y‖ ≤
      M * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j / 4 * ‖y - x‖))) :
    |pairing H q K| ≤ C * M * A * Real.exp (‖x‖ / 8) := by
  have h1 := hC H q B hH hq hB _ A (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hA x (fun y => M⁻¹ • K y) (hK.const_smul M⁻¹)
    fun i hi y => by
      rw [iteratedFDeriv_const_smul_apply' (hK.of_le (by exact_mod_cast le_top)).contDiffAt,
        norm_smul, Real.norm_of_nonneg (inv_pos.2 hM).le, mul_left_comm, inv_mul_le_iff₀ hM]
      have e1 : ((1 / 2 : ℝ) ^ j) ^ i * ((2 : ℝ) ^ j) ^ i = 1 := by
        rw [← mul_pow, ← mul_pow]; norm_num
      have e2 : ‖y - x‖ / (4 * (1 / 2 : ℝ) ^ j) = 2 ^ j / 4 * ‖y - x‖ := by
        rw [one_div, inv_pow]; field_simp
      rw [e2]
      calc _ ≤ ((1 / 2 : ℝ) ^ j) ^ i *
            (M * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j / 4 * ‖y - x‖))) := by
            gcongr; exact h i hi y
        _ = (((1 / 2 : ℝ) ^ j) ^ i * ((2 : ℝ) ^ j) ^ i) *
            (M * Real.exp (-(2 ^ j / 4 * ‖y - x‖))) := by ring
        _ = _ := by rw [e1, one_mul]
  rw [pairing_const_smul H q (hK.of_le (by exact_mod_cast le_top)), abs_mul,
    abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM] at h1
  exact h1.trans_eq (by ring)

/-- The integrand of the pairing with a kernel at the scale `2⁻ʲ` is integrable. -/
theorem integrable_pint_kernel {H : Plane → Plane} {q : Plane → ℝ} {B : ℝ}
    (hH : Measurable H) (hq : Measurable q) (hB : ∀ x, ‖H x‖ ≤ B ∧ |q x| ≤ B) {j : ℕ} {M : ℝ}
    (x : Plane) {K : Plane → Plane} (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    (h : ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i K y‖ ≤
      M * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j / 4 * ‖y - x‖))) : Integrable (pint H q K) := by
  refine (integrable_pint hH hq hB (hK.of_le (by exact_mod_cast le_top))
    (by positivity : (0 : ℝ) < 2 ^ j / 4) x (M := M + 2 * (M * 2 ^ j)) fun y => ?_).1
  have b0 := h 0 (by norm_num) y
  have b1 := h 1 (by norm_num) y
  rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at b0
  rw [norm_iteratedFDeriv_one, pow_one] at b1
  linarith

theorem pairing_sub {H : Plane → Plane} {q : Plane → ℝ} {φ ψ : Plane → Plane}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) (h1 : Integrable (pint H q φ))
    (h2 : Integrable (pint H q ψ)) :
    pairing H q (fun y => φ y - ψ y) = pairing H q φ - pairing H q ψ := by
  simp only [pairing_eq]
  rw [← integral_sub h1 h2]
  congr 1; funext y
  have : fderiv ℝ (fun y => φ y - ψ y) y = fderiv ℝ φ y - fderiv ℝ ψ y :=
    fderiv_fun_sub (hφ.differentiable one_ne_zero y) (hψ.differentiable one_ne_zero y)
  simp only [pint, divergence, this, inner_sub_right]
  simp
  ring

section Kernel

variable {G : Plane → Plane} {j : ℕ} {C : ℝ}

theorem kernel_bound (hG : ∀ i ≤ 11, ∀ x : Plane, ‖iteratedFDeriv ℝ i G x‖ ≤
      C * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j * ‖x‖ / 4))) (x : Plane) {i : ℕ} (hi : i ≤ 11)
    (y : Plane) : ‖iteratedFDeriv ℝ i (fun y => G (x - y)) y‖ ≤
      C * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j / 4 * ‖y - x‖)) := by
  have e := (LinearIsometryEquiv.neg ℝ (E := Plane)).norm_iteratedFDeriv_comp_right
    (fun z => G (x + z)) y i
  rw [iteratedFDeriv_comp_add_left] at e
  have e1 : ((fun z => G (x + z)) ∘ (LinearIsometryEquiv.neg ℝ (E := Plane))) =
      fun y => G (x - y) := by
    funext y; simp [sub_eq_add_neg]
  rw [e1] at e
  refine e.trans_le ((hG i hi _).trans_eq ?_)
  rw [LinearIsometryEquiv.coe_neg, ← sub_eq_add_neg, norm_sub_rev]
  congr 3; ring

theorem kernel_increment (hG0 : ContDiff ℝ (⊤ : ℕ∞) G)
    (hG : ∀ i ≤ 11, ∀ x : Plane, ‖iteratedFDeriv ℝ i G x‖ ≤
      C * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j * ‖x‖ / 4))) (hC : 0 < C) {x x' : Plane}
    (hx : ‖x - x'‖ * 2 ^ j ≤ 1) {i : ℕ} (hi : i ≤ 10) (y : Plane) :
    ‖iteratedFDeriv ℝ i (fun y => G (x - y) - G (x' - y)) y‖ ≤
      C * Real.exp (1 / 4) * (‖x - x'‖ * 2 ^ j) * ((2 : ℝ) ^ j) ^ i *
        Real.exp (-(2 ^ j / 4 * ‖y - x‖)) := by
  have hGi : ContDiff ℝ i G := hG0.of_le (by exact_mod_cast le_top)
  have e := (LinearIsometryEquiv.neg ℝ (E := Plane)).norm_iteratedFDeriv_comp_right
    (fun z => G (x + z) - G (x' + z)) y i
  have e1 : ((fun z => G (x + z) - G (x' + z)) ∘ (LinearIsometryEquiv.neg ℝ (E := Plane))) =
      fun y => G (x - y) - G (x' - y) := by
    funext y; simp [sub_eq_add_neg]
  have e2 := fun_iteratedFDeriv_sub_apply (𝕜 := ℝ) (x := -y)
    (hGi.comp (contDiff_const.add contDiff_id : ContDiff ℝ i fun z : Plane => x + z)).contDiffAt
    (hGi.comp (contDiff_const.add contDiff_id : ContDiff ℝ i fun z : Plane => x' + z)).contDiffAt
  have e3 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := G) i x (-y)
  have e4 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := G) i x' (-y)
  rw [e1] at e
  refine e.trans_le ?_
  refine (congrArg norm (e2.trans (congrArg₂ (· - ·) e3 e4))).trans_le ?_
  have hd : ∀ w ∈ segment ℝ (x' + -y) (x + -y), ‖fderiv ℝ (iteratedFDeriv ℝ i G) w‖ ≤
      C * ((2 : ℝ) ^ j) ^ (i + 1) * (Real.exp (1 / 4) * Real.exp (-(2 ^ j / 4 * ‖y - x‖))) := by
    intro w hw
    rw [norm_fderiv_iteratedFDeriv]
    refine (hG (i + 1) (by omega) w).trans ?_
    rw [← Real.exp_add]
    gcongr
    have h1 : ‖(x + -y) - w‖ ≤ ‖x - x'‖ := by
      have h0 : w ∈ segment ℝ (x + -y) (x' + -y) := by rw [segment_symm]; exact hw
      have h2 := norm_sub_le_of_mem_segment h0
      rw [norm_sub_rev]
      refine h2.trans_eq ?_
      rw [norm_sub_rev]; congr 1; abel
    have h3 : ‖y - x‖ ≤ ‖w‖ + ‖x - x'‖ := by
      have h2 := norm_add_le w ((x + -y) - w)
      rw [add_sub_cancel, ← sub_eq_add_neg, norm_sub_rev x y] at h2
      rw [← sub_eq_add_neg] at h1
      linarith
    have h4 : 2 ^ j * ‖y - x‖ ≤ 2 ^ j * (‖w‖ + ‖x - x'‖) := by gcongr
    linarith
  refine ((convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le (fun w _ =>
    (hG0.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top i)) w) hd
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans_eq ?_
  rw [show x + -y - (x' + -y) = x - x' by abel, pow_succ]
  ring

end Kernel

end PlanarDrift.ResidualTests

namespace PlanarDrift

open ResidualTests Kernels

theorem Residual.TestsField.proof : Residual.TestsField.Stmt := by
  obtain ⟨C₁, hC₁, hS⟩ := Residual.Slices.proof
  obtain ⟨C₂, hC₂, hB⟩ := Residual.SliceBound.proof
  have hB' : IsSliceConst C₂ := hB
  set E := C₂ * (C₁ * Real.exp (1 / 4)) * Real.exp (1 / 8) with hE
  have hE0 : 0 < E := by positivity
  have hexp : (1 : ℝ) ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
  refine ⟨4 * E, by positivity, fun η r σ b A hη hr hσ hA hAs x x' hx hx' => ?_⟩
  obtain ⟨H, u, q, B, hu, hL, mH, mq, cu, hb, hw⟩ := rescaled_equation (σ := σ) hη hr b
  obtain ⟨G, hG, hG2⟩ := hS σ hσ
  have hb' : ∀ x, ‖H x‖ ≤ B ∧ |q x| ≤ B := fun x => ⟨(hb x).1, (hb x).2.1⟩
  rw [hL] at hA
  rw [← hu]
  have hA0 : ∀ j, 0 ≤ A j := fun j => SeminormLE.nonneg (hA j)
  have cK : ∀ j l x, ContDiff ℝ (⊤ : ℕ∞) fun y => G j l (x - y) := fun j l x =>
    (hG j l).1.comp (contDiff_const.sub contDiff_id)
  have one : ∀ j l (x : Plane), ‖x‖ ≤ 1 → |pairing H q fun y => G j l (x - y)| ≤ E * A j := by
    intro j l x hx
    refine (slice_bound_mul hB' mH mq hb' (hA j) hC₁ x (cK j l x) fun i hi y =>
      kernel_bound (hG j l).2 x (by omega) y).trans ?_
    have h1 : Real.exp (‖x‖ / 8) ≤ Real.exp (1 / 8) := Real.exp_le_exp.2 (by linarith)
    calc _ ≤ C₂ * (C₁ * 1) * A j * Real.exp (1 / 8) := by
          have := hA0 j
          rw [mul_one]; gcongr
      _ ≤ C₂ * (C₁ * Real.exp (1 / 4)) * A j * Real.exp (1 / 8) := by
          have := hA0 j
          gcongr
      _ = _ := by rw [hE]; ring
  have hmin : ∀ j, 0 ≤ min 1 (‖x - x'‖ * 2 ^ j) := fun j => by positivity
  have two : ∀ j l, |(pairing H q fun y => G j l (x - y)) - pairing H q fun y => G j l (x' - y)| ≤
      2 * E * (min 1 (‖x - x'‖ * 2 ^ j) * A j) := by
    intro j l
    rcases le_or_gt (‖x - x'‖ * 2 ^ j) 1 with h1 | h1
    · rw [min_eq_right h1]
      rcases eq_or_ne x x' with rfl | hne
      · simp
      have h0 : 0 < ‖x - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have i1 (x : Plane) := integrable_pint_kernel mH mq hb' x (cK j l x) fun i hi y =>
        kernel_bound (hG j l).2 x (by omega) y
      rw [← pairing_sub ((cK j l x).of_le (by exact_mod_cast le_top))
        ((cK j l x').of_le (by exact_mod_cast le_top)) (i1 x) (i1 x')]
      refine (slice_bound_mul hB' mH mq hb' (hA j)
        (M := C₁ * Real.exp (1 / 4) * (‖x - x'‖ * 2 ^ j)) (by positivity) x
        ((cK j l x).sub (cK j l x')) fun i hi y =>
          kernel_increment (hG j l).1 (hG j l).2 hC₁ h1 hi y).trans ?_
      have h2 : Real.exp (‖x‖ / 8) ≤ Real.exp (1 / 8) := Real.exp_le_exp.2 (by linarith)
      have h3 := hA0 j
      calc _ ≤ C₂ * (C₁ * Real.exp (1 / 4) * (‖x - x'‖ * 2 ^ j)) * A j * Real.exp (1 / 8) := by
            gcongr
        _ = 1 * E * (‖x - x'‖ * 2 ^ j * A j) := by rw [hE]; ring
        _ ≤ _ := by gcongr; norm_num
    · rw [min_eq_left h1.le]
      refine (abs_sub _ _).trans ?_
      linarith [one j l x hx, one j l x' hx']
  have s2 : Summable fun j => min 1 (‖x - x'‖ * 2 ^ j) * A j :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hmin j) (hA0 j))
      (fun j => mul_le_of_le_one_left (hA0 j) (min_le_left _ _)) hAs
  have hp := hG2 H u q B mH mq cu hb hw
  constructor
  · have h1 : ∀ l, |u x l| ≤ E * ∑' j, A j := fun l => by
      rw [← (hp x l).tsum_eq, ← tsum_mul_left]
      exact tsum_of_norm_bounded (f := fun j => pairing H q fun y => G j l (x - y))
        (hAs.mul_left E).hasSum fun j => one j l x hx
    refine (Basic.norm_le_two_mul h1).trans ?_
    have : 0 ≤ ∑' j, A j := tsum_nonneg hA0
    nlinarith
  · have h1 : ∀ l, |(u x - u x') l| ≤ 2 * E * ∑' j, min 1 (‖x - x'‖ * 2 ^ j) * A j := fun l => by
      rw [PiLp.sub_apply, ← ((hp x l).sub (hp x' l)).tsum_eq, ← tsum_mul_left]
      exact tsum_of_norm_bounded (f := fun j => (pairing H q fun y => G j l (x - y)) -
        pairing H q fun y => G j l (x' - y)) (s2.mul_left (2 * E)).hasSum fun j => two j l
    exact (Basic.norm_le_two_mul h1).trans_eq (by ring)

end PlanarDrift
