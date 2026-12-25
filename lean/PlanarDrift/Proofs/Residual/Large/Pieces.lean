module

public import PlanarDrift.Proofs.Residual.Comparison.Field

/-! The pieces `φ_z = ω_z φ(h ·)` of Step 5 of Lemma 11.10, §11.5, for `Residual.Large`: they
are test functions at the scale one with the centre `z`, and at the scale `h` with the centre `h z`.
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace Gradient

namespace PlanarDrift.ResLarge

/-- The piece of `φ(h ·)` near `z`. -/
@[expose] noncomputable def piece (ω : Plane → ℝ) (h : ℝ) (z : Fin 2 → ℤ) (φ : Plane → Plane)
    (y : Plane) : Plane :=
  ω (y - latticePoint z) • φ (h • y)

lemma exists_profile_deriv {ω : Plane → ℝ} (hω : ContDiff ℝ (⊤ : ℕ∞) ω)
    (hc : HasCompactSupport ω) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i ω y‖ ≤ M := by
  have h : ∀ i : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ i ω y‖ ≤ C := fun i =>
    (hω.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  choose C hC using h
  have hC0 : ∀ i, 0 ≤ C i := fun i => (norm_nonneg _).trans (hC i 0)
  refine ⟨1 + ∑ i ∈ Finset.range 11, C i, le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => hC0 i), fun i hi y => (hC i y).trans ?_⟩
  have := Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  linarith

lemma norm_lt_two_of_mem {u : Plane} (hu : u ∈ openSquare 0 2) : ‖u‖ < 2 := by
  have h0 := hu 0
  have h1 := hu 1
  simp only [PiLp.zero_apply, sub_zero] at h0 h1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' (by norm_num)]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (u 0), abs_nonneg (u 1)]

lemma contDiff_piece {ω : Plane → ℝ} (hω : ContDiff ℝ (⊤ : ℕ∞) ω) (h : ℝ) (z : Fin 2 → ℤ)
    {φ : Plane → Plane} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ (⊤ : ℕ∞) (piece ω h z φ) :=
  (hω.comp (contDiff_id.sub contDiff_const)).smul (hφ.comp (contDiff_id.const_smul h))

lemma norm_lt_of_piece_ne_zero {ω : Plane → ℝ} (hωs : tsupport ω ⊆ openSquare 0 2)
    {z : Fin 2 → ℤ} {y : Plane} (h : ω (y - latticePoint z) ≠ 0) : ‖y - latticePoint z‖ < 2 :=
  norm_lt_two_of_mem (hωs (subset_tsupport ω h))

/-- The normalized pieces are test functions at the scales between `2` and `8`. -/
lemma isTestAt_piece {ω : Plane → ℝ} (hω : ContDiff ℝ (⊤ : ℕ∞) ω)
    (hωs : tsupport ω ⊆ openSquare 0 2) {M : ℝ} (hM : 1 ≤ M)
    (hMb : ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i ω y‖ ≤ M) {h t : ℝ} (hh : 0 < h) (hht : h ≤ t)
    {x : Plane} {φ : Plane → Plane} (hφ : IsTestAt t x φ) (z : Fin 2 → ℤ) {l : ℝ}
    (hl : 2 ≤ l) (hl2 : l ≤ 8) :
    IsTestAt l (latticePoint z) fun y => (16 ^ 10 * M)⁻¹ • piece ω h z φ y := by
  have hC0 : (0 : ℝ) < 16 ^ 10 * M := by positivity
  have ht : 0 < t := hh.trans_le hht
  have hcut := contDiff_piece hω h z hφ.contDiff
  refine ⟨hcut.const_smul _, ?_, fun j hj y => ?_⟩
  · have hc : Continuous fun y : Plane => y - latticePoint z := by fun_prop
    have h1 : tsupport (fun y => (16 ^ 10 * M)⁻¹ • piece ω h z φ y) ⊆
        (fun y => y - latticePoint z) ⁻¹' tsupport ω := by
      refine closure_minimal (fun y hy => subset_tsupport ω fun h0 => hy ?_)
        ((isClosed_tsupport ω).preimage hc)
      simp [piece, h0]
    intro y hy
    rw [mem_ball_iff_norm]
    exact (norm_lt_two_of_mem (hωs (h1 hy))).trans_le hl
  · have hj' : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    have hφi : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun w => φ (h • w)) y‖ ≤ 1 := fun i hi => by
      have h1 := hφ.bound i (hi.trans hj) (h • y)
      rw [congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) h
        (hφ.contDiff.of_le (WithTop.coe_le_coe.2 le_top))) y, norm_smul, norm_pow,
        Real.norm_of_nonneg hh.le]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hht i) (norm_nonneg _)).trans h1
    have hmain : ‖iteratedFDeriv ℝ j (piece ω h z φ) y‖ ≤ 2 ^ j * M := by
      have h1 := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞))
        (f := fun w => ω (w - latticePoint z)) (g := fun w => φ (h • w))
        (hω.comp (contDiff_id.sub contDiff_const)) (hφ.contDiff.comp (contDiff_id.const_smul h)) y
        (n := j) hj'
      refine h1.trans ?_
      have e : (2 : ℝ) ^ j * M = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M := by
        rw [← Finset.sum_mul]
        exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * M) (Nat.sum_range_choose j).symm
      rw [e]
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [mul_assoc, iteratedFDeriv_comp_sub]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (mul_le_mul (hMb i (hij.trans hj) _) (hφi (j - i) (Nat.sub_le _ _)) (norm_nonneg _)
        (by linarith)).trans_eq (mul_one M)
    have e0 : iteratedFDeriv ℝ j (fun y => (16 ^ 10 * M)⁻¹ • piece ω h z φ y) y =
        (16 ^ 10 * M)⁻¹ • iteratedFDeriv ℝ j (piece ω h z φ) y := by
      change iteratedFDeriv ℝ j ((16 ^ 10 * M)⁻¹ • piece ω h z φ) y = _
      exact iteratedFDeriv_const_smul_apply (hcut.of_le hj').contDiffAt
    rw [e0, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hC0.le)]
    have h7 : l ^ j * (2 ^ j * M) ≤ 16 ^ 10 * M := by
      rw [← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      exact (pow_le_pow_left₀ (by linarith) (by linarith : l * 2 ≤ 16) j).trans
        (pow_le_pow_right₀ (by norm_num) hj)
    calc l ^ j * ((16 ^ 10 * M)⁻¹ * ‖iteratedFDeriv ℝ j (piece ω h z φ) y‖)
        = (16 ^ 10 * M)⁻¹ * (l ^ j * ‖iteratedFDeriv ℝ j (piece ω h z φ) y‖) := by ring
      _ ≤ (16 ^ 10 * M)⁻¹ * (16 ^ 10 * M) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hC0.le)
          exact (mul_le_mul_of_nonneg_left hmain (by positivity)).trans h7
      _ = 1 := inv_mul_cancel₀ hC0.ne'

/-- A test function in larger units. -/
lemma isTestAt_unscale {l h : ℝ} (hh : 0 < h) {z : Plane} {χ : Plane → Plane}
    (hχ : IsTestAt l z χ) : IsTestAt (l * h) (h • z) fun w => χ (h⁻¹ • w) := by
  refine ⟨hχ.contDiff.comp (contDiff_id.const_smul h⁻¹), fun w hw => ?_, fun j hj w => ?_⟩
  · have hc : Continuous fun w : Plane => h⁻¹ • w := by fun_prop
    have h1 : tsupport (fun w => χ (h⁻¹ • w)) ⊆ (fun w => h⁻¹ • w) ⁻¹' tsupport χ :=
      closure_minimal (fun u hu => subset_tsupport χ hu) ((isClosed_tsupport χ).preimage hc)
    have h2 := hχ.support (h1 hw)
    rw [mem_ball_iff_norm] at h2 ⊢
    have e : w - h • z = h • (h⁻¹ • w - z) := by rw [smul_sub, smul_inv_smul₀ hh.ne']
    rw [e, norm_smul, Real.norm_of_nonneg hh.le, mul_comm]
    exact mul_lt_mul_of_pos_right h2 hh
  · have h3 := hχ.bound j hj (h⁻¹ • w)
    rw [congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) h⁻¹
      (hχ.contDiff.of_le (WithTop.coe_le_coe.2 le_top))) w, norm_smul, norm_pow,
      Real.norm_of_nonneg (inv_nonneg.2 hh.le), ← mul_assoc, ← mul_pow, mul_assoc l,
      mul_inv_cancel₀ hh.ne', mul_one]
    exact h3

lemma resolventOp_const_smul {φ : Plane → Plane} (h : ContDiff ℝ 2 φ) (σ c : ℝ) (x : Plane) :
    resolventOp σ (fun y => c • φ y) x = c • resolventOp σ φ x := by
  have hd := h.differentiable (by norm_num)
  have e1 : divergence (fun y => c • φ y) = fun y => c • divergence φ y := by
    funext y
    simp only [divergence, fderiv_fun_const_smul (hd y) c, smul_apply, PiLp.smul_apply,
      smul_eq_mul, mul_add]
  have e2 : curl (fun y => c • φ y) = fun y => c • curl φ y := by
    funext y
    simp only [curl, fderiv_fun_const_smul (hd y) c, smul_apply, PiLp.smul_apply,
      smul_eq_mul, mul_sub]
  have g1 : ∇ (fun y => c • divergence φ y) x = c • ∇ (divergence φ) x := by
    rw [gradient, gradient, fderiv_fun_const_smul
      ((Comparison.contDiff_divergence h).differentiable one_ne_zero x) c, map_smul]
  have g2 : ∇ (fun y => c • curl φ y) x = c • ∇ (curl φ) x := by
    rw [gradient, gradient, fderiv_fun_const_smul
      ((Comparison.contDiff_curl h).differentiable one_ne_zero x) c, map_smul]
  rw [Comparison.resolventOp_eq (h.const_smul c), Comparison.resolventOp_eq h, e1, e2, g1, g2,
    Spaces.rot_smul]
  module

/-- `𝓑` commutes with translations. -/
lemma resolventOp_translate {φ : Plane → Plane} (h : ContDiff ℝ 2 φ) (σ : ℝ) (w y : Plane) :
    resolventOp σ (fun u => φ (w + u)) y = resolventOp σ φ (w + y) := by
  have e1 : divergence (fun u => φ (w + u)) = fun u => divergence φ (w + u) := by
    funext u; simp only [divergence, fderiv_comp_add_left]
  have e2 : curl (fun u => φ (w + u)) = fun u => curl φ (w + u) := by
    funext u; simp only [curl, fderiv_comp_add_left]
  have h' : ContDiff ℝ 2 fun u => φ (w + u) := h.comp (contDiff_const.add contDiff_id)
  rw [Comparison.resolventOp_eq h', Comparison.resolventOp_eq h, e1, e2]
  simp only [gradient, fderiv_comp_add_left]

end PlanarDrift.ResLarge
