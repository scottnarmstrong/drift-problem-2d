module

public import PlanarDrift.Statements.Bg.Eigenvalue
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! The target `Bg.CompactNorm` (used at §13.3): the norm of a compact, symmetric and nonnegative
operator of a real Hilbert space which is not zero is an eigenvalue. Take a maximizing sequence
`xₙ` for `‖T xₙ‖`; then `T (T xₙ) - ‖T‖² xₙ → 0`, and compactness gives a limit `z ≠ 0` with
`T (T z) = ‖T‖² z`. Nonnegativity excludes the eigenvalue `-‖T‖`. -/

public section

open Filter Topology Metric
open scoped RealInnerProductSpace

namespace PlanarDrift

namespace CompactNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E →L[ℝ] E}

/-- The defect of `T² x = ‖T‖² x` is small if `‖T x‖` is nearly `‖T‖` and `‖x‖ ≤ 1`. -/
lemma norm_sq_defect_le (hs : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) {x : E} (hx : ‖x‖ ≤ 1) :
    ‖T (T x) - ‖T‖ ^ 2 • x‖ ^ 2 ≤ ‖T‖ ^ 2 * (‖T‖ ^ 2 - ‖T x‖ ^ 2) := by
  have h1 : ⟪T (T x), x⟫ = ‖T x‖ ^ 2 := by rw [hs, real_inner_self_eq_norm_sq]
  have h2 : ‖T (T x)‖ ^ 2 ≤ (‖T‖ * ‖T x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  have h3 : (‖T‖ ^ 2 * ‖x‖) ^ 2 ≤ (‖T‖ ^ 2) ^ 2 := by
    refine pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (norm_nonneg _)) ?_ 2
    exact mul_le_of_le_one_right (sq_nonneg _) hx
  rw [norm_sub_sq_real, real_inner_smul_right, h1, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [h2, h3]

/-- A limit of a maximizing sequence: an eigenvector of `T²` with the eigenvalue `‖T‖²`. -/
lemma exists_sq_eigenvector (hc : IsCompactOperator T)
    (hs : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (h0 : T ≠ 0) :
    ∃ z, z ≠ 0 ∧ T (T z) = ‖T‖ ^ 2 • z := by
  have hT : 0 < ‖T‖ := norm_pos_iff.2 h0
  have hex : ∀ n : ℕ, ∃ x : E, ‖x‖ < 1 ∧ ‖T‖ - 1 / (n + 1) < ‖T x‖ := fun n =>
    T.exists_lt_apply_of_lt_opNorm (sub_lt_self _ Nat.one_div_pos_of_nat)
  choose x hx1 hx2 using hex
  have hlim : Tendsto (fun n => ‖T (x n)‖) atTop (𝓝 ‖T‖) := by
    have hl : Tendsto (fun n : ℕ => ‖T‖ - 1 / (n + 1 : ℝ)) atTop (𝓝 ‖T‖) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => (hx2 n).le) fun n => ?_
    exact (T.le_opNorm _).trans (mul_le_of_le_one_right hT.le (hx1 n).le)
  have hdef : Tendsto (fun n => T (T (x n)) - ‖T‖ ^ 2 • x n) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ‖T‖ ^ 2 * (‖T‖ ^ 2 - ‖T (x n)‖ ^ 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := ‖T‖ ^ 2) (f := atTop (α := ℕ))).mul
        ((tendsto_const_nhds (x := ‖T‖ ^ 2)).sub (hlim.pow 2))
      rwa [sub_self, mul_zero] at h1
    have h' : Tendsto (fun n => ‖T (T (x n)) - ‖T‖ ^ 2 • x n‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n => sq_nonneg _) (fun n => norm_sq_defect_le hs (hx1 n).le) h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using h'.sqrt
  have hcpt := hc.isCompact_closure_image_closedBall (f := (T : E →ₗ[ℝ] E)) 1
  have hmem : ∀ n, T (x n) ∈ closure ((T : E →ₗ[ℝ] E) '' closedBall 0 1) := fun n =>
    subset_closure ⟨x n, mem_closedBall_zero_iff.2 (hx1 n).le, rfl⟩
  obtain ⟨y, -, k, hk, hy⟩ := hcpt.tendsto_subseq hmem
  set z : E := (‖T‖ ^ 2)⁻¹ • T y with hz
  have hTT : Tendsto (fun n => T (T (x (k n)))) atTop (𝓝 (T y)) :=
    (T.continuous.tendsto y).comp hy
  have hxz : Tendsto (fun n => x (k n)) atTop (𝓝 z) := by
    have h := (hTT.sub (hdef.comp hk.tendsto_atTop)).const_smul (‖T‖ ^ 2)⁻¹
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, sub_sub_cancel]
    rw [inv_smul_smul₀ (pow_ne_zero 2 hT.ne')]
  have hTz : ‖T z‖ = ‖T‖ :=
    tendsto_nhds_unique ((T.continuous.tendsto z).comp hxz).norm (hlim.comp hk.tendsto_atTop)
  refine ⟨z, fun h => ?_, ?_⟩
  · rw [h, map_zero, norm_zero] at hTz
    exact hT.ne hTz
  · have h1 : Tendsto (fun n => T (T (x (k n)))) atTop (𝓝 (T (T z))) :=
      (T.continuous.tendsto _).comp ((T.continuous.tendsto z).comp hxz)
    rw [tendsto_nhds_unique h1 hTT, hz, smul_inv_smul₀ (pow_ne_zero 2 hT.ne')]

end CompactNorm

/-- The norm of a compact, symmetric and nonnegative operator is an eigenvalue. -/
theorem Bg.CompactNorm.proof : Bg.CompactNorm.Stmt := by
  intro E _ _ _ T hc hs hpos h0
  have hT : 0 < ‖T‖ := norm_pos_iff.2 h0
  obtain ⟨z, hz, hTz⟩ := CompactNorm.exists_sq_eigenvector hc hs h0
  by_cases hv : T z + ‖T‖ • z = 0
  · have h := hpos z
    rw [eq_neg_of_add_eq_zero_left hv, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h
    have : 0 < ‖T‖ * ‖z‖ ^ 2 := mul_pos hT (pow_pos (norm_pos_iff.2 hz) 2)
    linarith
  · refine ⟨_, hv, ?_⟩
    rw [map_add, map_smul, hTz, smul_add, smul_smul, ← sq, add_comm]

end PlanarDrift
