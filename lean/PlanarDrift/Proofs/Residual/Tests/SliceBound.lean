module

public import PlanarDrift.Proofs.Bg.Elementary.LatticePartition
public import PlanarDrift.Proofs.Bg.Kernels.ExpDecay
public import PlanarDrift.Proofs.Bg.Lattice.Sum
public import PlanarDrift.Proofs.Residual.Basic
public import PlanarDrift.Statements.Residual.Tests
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! `Residual.SliceBound`, (11.5), §11.1. A partition of unity at the scale `t` writes
the kernel as a sum over `z ∈ ℤ²` of multiples `C e^{-|z|/8}` of test functions of `𝒯_t(x + tz/2)`;
the series converges in `L¹` with the first derivatives. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace PlanarDrift

namespace ResidualTests

/-! ### The pairing -/

/-- The integrand of `pairing`. -/
@[expose] noncomputable def pint (H : Plane → Plane) (q : Plane → ℝ) (φ : Plane → Plane)
    (y : Plane) : ℝ := ⟪H y, φ y⟫ + q y * divergence φ y

theorem pairing_eq (H : Plane → Plane) (q : Plane → ℝ) (φ : Plane → Plane) :
    pairing H q φ = ∫ y, pint H q φ y := rfl

theorem abs_divergence_le (φ : Plane → Plane) (y : Plane) :
    |divergence φ y| ≤ 2 * ‖fderiv ℝ φ y‖ := by
  have h (i : Fin 2) : |fderiv ℝ φ y (EuclideanSpace.single i 1) i| ≤ ‖fderiv ℝ φ y‖ := by
    refine (PiLp.norm_apply_le (fderiv ℝ φ y (EuclideanSpace.single i 1)) i).trans ?_
    simpa using (fderiv ℝ φ y).le_opNorm (EuclideanSpace.single i 1)
  exact (abs_add_le _ _).trans (by linarith [h 0, h 1])

theorem abs_pint_le {H : Plane → Plane} {q : Plane → ℝ} {B : ℝ} (h : ∀ x, ‖H x‖ ≤ B ∧ |q x| ≤ B)
    (φ : Plane → Plane) (y : Plane) :
    |pint H q φ y| ≤ B * (‖φ y‖ + 2 * ‖fderiv ℝ φ y‖) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h y).2
  have h1 : |⟪H y, φ y⟫| ≤ B * ‖φ y‖ :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact (h y).1)
  have h2 : |q y * divergence φ y| ≤ B * (2 * ‖fderiv ℝ φ y‖) := by
    rw [abs_mul]
    exact mul_le_mul (h y).2 (abs_divergence_le φ y) (abs_nonneg _) hB
  exact (abs_add_le _ _).trans (by linarith)

theorem measurable_pint {H : Plane → Plane} {q : Plane → ℝ} (hH : Measurable H) (hq : Measurable q)
    {φ : Plane → Plane} (h : ContDiff ℝ 1 φ) : Measurable (pint H q φ) :=
  (Measurable.inner hH h.continuous.measurable).add
    (hq.mul (Comparison.continuous_divergence h).measurable)

theorem divergence_const_smul {φ : Plane → Plane} (h : ContDiff ℝ 1 φ) (c : ℝ) (y : Plane) :
    divergence (fun y => c • φ y) y = c * divergence φ y := by
  have : fderiv ℝ (fun y => c • φ y) y = c • fderiv ℝ φ y :=
    fderiv_fun_const_smul (h.differentiable one_ne_zero y) c
  simp only [divergence, this]
  simp
  ring

theorem pairing_const_smul (H : Plane → Plane) (q : Plane → ℝ) {φ : Plane → Plane}
    (h : ContDiff ℝ 1 φ) (c : ℝ) : pairing H q (fun y => c • φ y) = c * pairing H q φ := by
  rw [pairing_eq, pairing_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [pint, divergence_const_smul h, inner_smul_right]
  ring

theorem divergence_congr {φ ψ : Plane → Plane} {y : Plane} (h : φ =ᶠ[𝓝 y] ψ) :
    divergence φ y = divergence ψ y := by
  simp only [divergence, h.fderiv_eq]

theorem divergence_sum {ι : Type*} (s : Finset ι) {φ : ι → Plane → Plane}
    (h : ∀ i, ContDiff ℝ 1 (φ i)) (y : Plane) :
    divergence (fun y => ∑ i ∈ s, φ i y) y = ∑ i ∈ s, divergence (φ i) y := by
  have : fderiv ℝ (fun y => ∑ i ∈ s, φ i y) y = ∑ i ∈ s, fderiv ℝ (φ i) y :=
    fderiv_fun_sum fun i _ => (h i).differentiable one_ne_zero y
  simp only [divergence, this, Finset.sum_add_distrib]
  simp

theorem pint_sum {ι : Type*} (H : Plane → Plane) (q : Plane → ℝ) (s : Finset ι)
    {φ : ι → Plane → Plane} (h : ∀ i, ContDiff ℝ 1 (φ i)) (y : Plane) :
    pint H q (fun y => ∑ i ∈ s, φ i y) y = ∑ i ∈ s, pint H q (φ i) y := by
  simp only [pint, divergence_sum s h, inner_sum, Finset.mul_sum, Finset.sum_add_distrib]

/-! ### The partition of unity at the scale `t` -/

/-- The kernel near `x + tz/2`. -/
private noncomputable def piece (ω : Plane → ℝ) (t : ℝ) (x : Plane) (K : Plane → Plane)
    (z : Fin 2 → ℤ) (y : Plane) : Plane := ω ((2 / t) • (y - x) - latticePoint z) • K y

private theorem norm_lt_two {w : Plane} (h : w ∈ openSquare 0 2) : ‖w‖ < 2 := by
  have h0 := h 0
  have h1 := h 1
  simp only [PiLp.zero_apply, sub_zero, div_self (two_ne_zero' ℝ)] at h0 h1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' two_pos]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)]

private theorem contDiff_piece {ω : Plane → ℝ} (hω : ContDiff ℝ (⊤ : ℕ∞) ω) (t : ℝ) (x : Plane)
    {K : Plane → Plane} (hK : ContDiff ℝ (⊤ : ℕ∞) K) (z : Fin 2 → ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (piece ω t x K z) :=
  (hω.comp (((contDiff_id.sub contDiff_const).const_smul _).sub contDiff_const)).smul hK

private theorem tsupport_piece {ω : Plane → ℝ} (hω : tsupport ω ⊆ openSquare 0 2) (t : ℝ)
    (x : Plane) (K : Plane → Plane) (z : Fin 2 → ℤ) {y : Plane}
    (hy : y ∈ tsupport (piece ω t x K z)) : ‖(2 / t) • (y - x) - latticePoint z‖ < 2 := by
  refine norm_lt_two (hω ?_)
  have hc : Continuous fun y : Plane => (2 / t) • (y - x) - latticePoint z := by fun_prop
  refine (closure_minimal (fun y hy => ?_) ((isClosed_tsupport ω).preimage hc)) hy
  refine subset_tsupport ω fun h => hy ?_
  simp only [piece, h, zero_smul]

private theorem norm_iteratedFDeriv_piece {ω : Plane → ℝ} (hω : ContDiff ℝ (⊤ : ℕ∞) ω)
    (hωs : tsupport ω ⊆ openSquare 0 2) {M : ℝ} (hM : ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i ω y‖ ≤ M)
    {t : ℝ} (ht : 0 < t) (x : Plane) {K : Plane → Plane} (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    (hb : ∀ i ≤ 10, ∀ y, t ^ i * ‖iteratedFDeriv ℝ i K y‖ ≤ Real.exp (-(‖y - x‖ / (4 * t))))
    (z : Fin 2 → ℤ) {j : ℕ} (hj : j ≤ 10) (y : Plane) :
    t ^ j * ‖iteratedFDeriv ℝ j (piece ω t x K z) y‖ ≤
      2 ^ 20 * M * Real.exp (1 / 4) * Real.exp (-(1 / 8 * ‖latticePoint z‖)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num) 0)
  by_cases hy : y ∈ tsupport (piece ω t x K z)
  swap
  · have : iteratedFDeriv ℝ j (piece ω t x K z) y = 0 := by
      by_contra h
      exact hy (support_iteratedFDeriv_subset (𝕜 := ℝ) j h)
    rw [this, norm_zero, mul_zero]
    positivity
  have hs := tsupport_piece hωs t x K z hy
  set g : Plane → ℝ := fun y => ω ((2 / t) • (y - x) - latticePoint z) with hg
  have hgc : ContDiff ℝ (⊤ : ℕ∞) g :=
    hω.comp (((contDiff_id.sub contDiff_const).const_smul _).sub contDiff_const)
  have hgi : ∀ i ≤ 10, t ^ i * ‖iteratedFDeriv ℝ i g y‖ ≤ 2 ^ 10 * M := by
    intro i hi
    have e : g = fun y => (fun w => ω (w - ((2 / t) • x + latticePoint z))) ((2 / t) • y) := by
      funext y; simp only [hg]; congr 1; module
    have h1 : ContDiff ℝ i fun w => ω (w - ((2 / t) • x + latticePoint z)) :=
      (hω.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)
    rw [e, congrFun (iteratedFDeriv_comp_const_smul (2 / t) h1) y, iteratedFDeriv_comp_sub,
      norm_smul, norm_pow, Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_pow,
      mul_div_cancel₀ _ ht.ne']
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hi) (hM i hi _) (norm_nonneg _) (by norm_num)
  have h1 := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) hgc hK y (n := j)
    (by exact_mod_cast le_top)
  have h2 : Real.exp (-(‖y - x‖ / (4 * t))) ≤
      Real.exp (1 / 4) * Real.exp (-(1 / 8 * ‖latticePoint z‖)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := norm_sub_norm_le (latticePoint z) ((2 / t) • (y - x))
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (by positivity)] at h3
    have h4 : ‖y - x‖ / (4 * t) = 1 / 8 * (2 / t * ‖y - x‖) := by field_simp; ring
    rw [h4]
    linarith
  calc _ ≤ t ^ j * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i g y‖ *
        ‖iteratedFDeriv ℝ (j - i) K y‖ := by gcongr; exact h1
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((t ^ i * ‖iteratedFDeriv ℝ i g y‖) *
        (t ^ (j - i) * ‖iteratedFDeriv ℝ (j - i) K y‖)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← pow_mul_pow_sub t (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
        ring
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((2 ^ 10 * M) *
        (Real.exp (1 / 4) * Real.exp (-(1 / 8 * ‖latticePoint z‖)))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have a1 := hgi i (hij.trans hj)
        have a2 := (hb (j - i) (by omega) y).trans h2
        gcongr
    _ = 2 ^ j * ((2 ^ 10 * M) *
        (Real.exp (1 / 4) * Real.exp (-(1 / 8 * ‖latticePoint z‖)))) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j
    _ ≤ 2 ^ 10 * ((2 ^ 10 * M) *
        (Real.exp (1 / 4) * Real.exp (-(1 / 8 * ‖latticePoint z‖)))) := by
        gcongr
        norm_num
    _ = _ := by ring

/-- Near each point only finitely many pieces do not vanish, and their sum is the kernel. -/
private theorem exists_finite {ω : Plane → ℝ} (hωs : tsupport ω ⊆ openSquare 0 2)
    (hsum : ∀ x, ∑ᶠ k : Fin 2 → ℤ, ω (x - latticePoint k) = 1) (t : ℝ) (x : Plane)
    (K : Plane → Plane) (y : Plane) : ∃ F : Finset (Fin 2 → ℤ),
      K =ᶠ[𝓝 y] (fun y => ∑ z ∈ F, piece ω t x K z y) ∧
      ∀ z ∉ F, piece ω t x K z =ᶠ[𝓝 y] 0 := by
  set c := (2 / t) • (y - x) with hc
  refine ⟨Fintype.piFinset fun i => Finset.Icc ⌊c i - 3⌋ ⌈c i + 3⌉, ?_⟩
  have key : ∀ᶠ y' in 𝓝 y, ∀ z ∉ Fintype.piFinset fun i => Finset.Icc ⌊c i - 3⌋ ⌈c i + 3⌉,
      ω ((2 / t) • (y' - x) - latticePoint z) = 0 := by
    have hcont : Continuous fun y' : Plane => (2 / t) • (y' - x) := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (ball_mem_nhds c one_pos)] with y' hy' z hz
    by_contra h
    refine hz (Fintype.mem_piFinset.2 fun i => ?_)
    have h1 := hωs (subset_tsupport ω h) i
    simp only [PiLp.sub_apply, PiLp.zero_apply, sub_zero, latticePoint] at h1
    have h2 : |((2 / t) • (y' - x)) i - c i| < 1 := by
      have h3 : ‖(2 / t) • (y' - x) - c‖ < 1 := by simpa [dist_eq_norm] using hy'
      exact (by simpa using PiLp.norm_apply_le ((2 / t) • (y' - x) - c) i : _ ≤ _).trans_lt h3
    rw [abs_lt] at h1 h2
    rw [Finset.mem_Icc]
    constructor
    · have h4 := Int.floor_le (c i - 3)
      have : ((⌊c i - 3⌋ : ℤ) : ℝ) ≤ z i := by linarith [h1.2, h2.1]
      exact_mod_cast this
    · have h4 := Int.le_ceil (c i + 3)
      have : (z i : ℝ) ≤ (⌈c i + 3⌉ : ℤ) := by linarith [h1.1, h2.2]
      exact_mod_cast this
  constructor
  · filter_upwards [key] with y' hy'
    simp only [piece]
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset, hsum, one_smul]
    intro z hz
    by_contra h
    exact hz (hy' z h)
  · intro z hz
    filter_upwards [key] with y' hy'
    simp only [piece, hy' z hz, zero_smul, Pi.zero_apply]

end ResidualTests

open ResidualTests Kernels

theorem Residual.SliceBound.proof : Residual.SliceBound.Stmt := by
  obtain ⟨ω, hω, -, hsum, -⟩ := Bg.LatticePartition.proof
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i ω y‖ ≤ M := by
    choose m hm using (bddSmooth_of_compact hω.contDiff hω.compact).bound
    have h0 : ∀ i, 0 ≤ m i := fun i => (norm_nonneg _).trans (hm i 0)
    refine ⟨∑ i ∈ Finset.range 11, m i + 1, by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range 11) => h0 i
      linarith, fun i hi y => (hm i y).trans ?_⟩
    have := Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_range.2 (by omega : i < 11))
    linarith
  set C₁ := 2 ^ 20 * M * Real.exp (1 / 4) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have s16 := LatticeBg.summable_exp (κ := 1 / 16) (by norm_num)
  have s8 := LatticeBg.summable_exp (κ := 1 / 8) (by norm_num)
  set S := ∑' z : Fin 2 → ℤ, Real.exp (-(1 / 16 * ‖latticePoint z‖)) with hS
  have hS0 : 0 < S := s16.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  refine ⟨C₁ * S, by positivity, fun H q B hH hq hB t A ht ht1 hA x K hK hb => ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).2
  set φ := piece ω t x K with hφ
  have hφc : ∀ z, ContDiff ℝ (⊤ : ℕ∞) (φ z) := contDiff_piece hω.contDiff t x hK
  have hφ1 : ∀ z, ContDiff ℝ 1 (φ z) := fun z => (hφc z).of_le (by exact_mod_cast le_top)
  set c : (Fin 2 → ℤ) → ℝ := fun z => C₁ * Real.exp (-(1 / 8 * ‖latticePoint z‖)) with hc
  have hc0 : ∀ z, 0 < c z := fun z => by positivity
  have hφb : ∀ z, ∀ j ≤ 10, ∀ y, t ^ j * ‖iteratedFDeriv ℝ j (φ z) y‖ ≤ c z := fun z j hj y =>
    norm_iteratedFDeriv_piece hω.contDiff hω.support hM ht x hK hb z hj y
  have hsupp : ∀ z, tsupport (φ z) ⊆ ball (x + (t / 2) • latticePoint z) t := fun z y hy => by
    have h1 := tsupport_piece hω.support t x K z hy
    have h2 : y - (x + (t / 2) • latticePoint z) =
        (t / 2) • ((2 / t) • (y - x) - latticePoint z) := by
      rw [smul_sub, smul_smul, show t / 2 * (2 / t) = 1 by field_simp, one_smul]; module
    rw [mem_ball, dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  -- one piece
  have hA0 : 0 ≤ A := by
    have h1 := hA 0 0 ⟨contDiff_const, by simp [tsupport_zero], fun j _ y => by simp⟩
    simp only [norm_zero, zero_div, Real.exp_zero, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have one : ∀ z, |pairing H q (φ z)| ≤
      C₁ * A * Real.exp (‖x‖ / 8) * Real.exp (-(1 / 16 * ‖latticePoint z‖)) := by
    intro z
    have ht' : IsTestAt t (x + (t / 2) • latticePoint z) fun y => (c z)⁻¹ • φ z y := by
      refine ⟨(hφc z).const_smul (c z)⁻¹, Subset.trans (closure_mono (t := Function.support (φ z))
        fun y hy h => hy ?_) (hsupp z), fun j hj y => ?_⟩
      · simp only [h, smul_zero]
      · rw [iteratedFDeriv_const_smul_apply' ((hφc z).of_le (by exact_mod_cast le_top)).contDiffAt,
          norm_smul, Real.norm_of_nonneg (inv_pos.2 (hc0 z)).le, mul_left_comm]
        rw [inv_mul_le_iff₀ (hc0 z), mul_one]
        exact hφb z j hj y
    have h1 := hA _ _ ht'
    rw [pairing_const_smul H q (hφ1 z), abs_mul, abs_of_pos (inv_pos.2 (hc0 z)),
      inv_mul_le_iff₀ (hc0 z)] at h1
    refine h1.trans ?_
    have h2 : Real.exp (‖x + (t / 2) • latticePoint z‖ / 8) ≤
        Real.exp (‖x‖ / 8) * Real.exp (1 / 16 * ‖latticePoint z‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 := norm_add_le x ((t / 2) • latticePoint z)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h3
      nlinarith [norm_nonneg (latticePoint z)]
    have h4 : Real.exp (-(1 / 8 * ‖latticePoint z‖)) * Real.exp (1 / 16 * ‖latticePoint z‖) =
        Real.exp (-(1 / 16 * ‖latticePoint z‖)) := by rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ c z * (A * (Real.exp (‖x‖ / 8) * Real.exp (1 / 16 * ‖latticePoint z‖))) := by
          have := (hc0 z).le
          gcongr
      _ = C₁ * A * Real.exp (‖x‖ / 8) * (Real.exp (-(1 / 8 * ‖latticePoint z‖)) *
          Real.exp (1 / 16 * ‖latticePoint z‖)) := by rw [hc]; ring
      _ = _ := by rw [h4]
  -- the integrands
  have hpb : ∀ z y, ‖pint H q (φ z) y‖ ≤
      (ball (x + (t / 2) • latticePoint z) t).indicator (fun _ => B * (1 + 2 / t) * c z) y := by
    intro z y
    by_cases hy : y ∈ tsupport (φ z)
    · rw [indicator_of_mem (hsupp z hy)]
      refine (abs_pint_le hB _ y).trans ?_
      have h0 := hφb z 0 (by norm_num) y
      have h1 := hφb z 1 (by norm_num) y
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      rw [pow_one, norm_iteratedFDeriv_one, ← le_div_iff₀' ht] at h1
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hB0
      calc _ ≤ c z + 2 * (c z / t) := by gcongr
        _ = _ := by ring
    · have h0 : pint H q (φ z) y = 0 := by
        have h1 : φ z =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hy
        simp only [pint, divergence_congr h1, h1.eq_of_nhds]
        simp [divergence]
      rw [h0, norm_zero]
      exact indicator_nonneg (fun _ _ => by have := (hc0 z).le; positivity) y
  have hind : ∀ z, Integrable ((ball (x + (t / 2) • latticePoint z) t).indicator
      fun _ : Plane => B * (1 + 2 / t) * c z) := fun z =>
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  have hint : ∀ z, Integrable (pint H q (φ z)) := fun z =>
    (hind z).mono' (measurable_pint hH hq (hφ1 z)).aestronglyMeasurable (.of_forall (hpb z))
  have hsm : Summable fun z => ∫ y, ‖pint H q (φ z) y‖ := by
    refine Summable.of_nonneg_of_le (fun z => integral_nonneg fun y => norm_nonneg _)
      (fun z => (integral_mono (hint z).norm (hind z) (hpb z)).trans_eq ?_)
      (s8.mul_left (volume.real (ball (0 : Plane) t) * (B * (1 + 2 / t) * C₁)))
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, measureReal_def,
      Measure.addHaar_ball_center, ← measureReal_def]
    simp only [hc]
    ring
  have key := hasSum_integral_of_summable_integral_norm hint hsm
  have e : ∀ y, ∑' z, pint H q (φ z) y = pint H q K y := by
    intro y
    obtain ⟨F, h1, h2⟩ := exists_finite hω.support hsum t x K y
    rw [tsum_eq_sum (s := F) fun z hz => ?_, ← pint_sum H q F hφ1]
    · simp only [pint, divergence_congr h1, h1.eq_of_nhds, hφ]
    · have h3 : φ z =ᶠ[𝓝 y] fun _ => 0 := h2 z hz
      simp only [pint, divergence_congr h3, h3.eq_of_nhds]
      simp [divergence]
  rw [funext e] at key
  change HasSum (fun z => pairing H q (φ z)) (pairing H q K) at key
  have hsn := (s16.mul_left (C₁ * A * Real.exp (‖x‖ / 8)))
  rw [← key.tsum_eq]
  refine (tsum_of_norm_bounded (f := fun z => pairing H q (φ z)) hsn.hasSum one).trans_eq ?_
  rw [tsum_mul_left]
  ring

end PlanarDrift
