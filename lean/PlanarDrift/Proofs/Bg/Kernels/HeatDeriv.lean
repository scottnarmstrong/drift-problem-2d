module

public import PlanarDrift.Statements.Bg.Kernels
public import PlanarDrift.Proofs.Bg.Kernels.HeatBasic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! `Bg.HeatDeriv` (§11.1): all derivatives of the heat kernel, by the formula for the composition
with the exponential and scaling. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Kernels

/-- The bilinear form of the derivative of `-|y|²/4`. -/
private noncomputable def quadL : Plane →L[ℝ] Plane →L[ℝ] ℝ := (-(1 / 2 : ℝ)) • innerSL ℝ

private theorem quadL_apply (y v : Plane) : quadL y v = -(1 / 2) * ⟪y, v⟫ := by
  simp [quadL]
  rfl

private theorem norm_quadL_apply_le (y : Plane) : ‖quadL y‖ ≤ 1 / 2 * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [quadL_apply, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y v) (by norm_num)

private theorem norm_quadL_le : ‖quadL‖ ≤ 1 / 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_quadL_apply_le

private theorem fderiv_quad : fderiv ℝ (fun y : Plane => -(1 / 4 : ℝ) * ‖y‖ ^ 2) = ⇑quadL := by
  funext y
  have h1 : HasFDerivAt (fun y : Plane => ‖y‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  rw [(h1.const_mul (-(1 / 4 : ℝ))).fderiv]
  ext v
  rw [quadL_apply]
  simp
  ring

private theorem norm_iteratedFDeriv_quad_le {i : ℕ} (hi : 1 ≤ i) (x : Plane) :
    ‖iteratedFDeriv ℝ i (fun y : Plane => -(1 / 4 : ℝ) * ‖y‖ ^ 2) x‖ ≤ (1 + ‖x‖) ^ i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← norm_iteratedFDeriv_fderiv, fderiv_quad]
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have h3 : fderiv ℝ (⇑quadL) = fun _ => quadL := by funext y; exact quadL.hasFDerivAt.fderiv
  match n with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    have := norm_quadL_apply_le x
    simp only [zero_add, pow_one]; linarith
  | 1 =>
    rw [← norm_iteratedFDeriv_fderiv, h3, norm_iteratedFDeriv_zero]
    have h1 : 1 ≤ (1 + ‖x‖) ^ (1 + 1) := one_le_pow₀ (by linarith)
    linarith [norm_quadL_le]
  | n + 2 =>
    rw [← norm_iteratedFDeriv_fderiv, h3, iteratedFDeriv_succ_const]
    simp only [Pi.zero_apply, norm_zero]
    positivity

private theorem norm_iteratedFDeriv_gauss_le (n : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ n (fun y : Plane => Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) x‖ ≤
      n.factorial * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ n := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun y : Plane => -(1 / 4 : ℝ) * ‖y‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  refine norm_iteratedFDeriv_comp_le (g := Real.exp) (f := fun y : Plane => -(1 / 4 : ℝ) * ‖y‖ ^ 2)
    (N := (⊤ : ℕ∞)) Real.contDiff_exp hf (by exact_mod_cast le_top) x ?_ ?_
  · intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · intro i hi1 _
    exact norm_iteratedFDeriv_quad_le hi1 x

private theorem pow_mul_exp_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ n * Real.exp (-(1 / 8) * r ^ 2) ≤ n.factorial * Real.exp 3 := by
  have h1 := Real.pow_div_factorial_le_exp (1 + r) (by linarith) n
  rw [div_le_iff₀ (by positivity)] at h1
  calc _ ≤ (Real.exp (1 + r) * n.factorial) * Real.exp (-(1 / 8) * r ^ 2) := by gcongr
    _ = n.factorial * Real.exp (1 + r + -(1 / 8) * r ^ 2) := by rw [Real.exp_add (1 + r)]; ring
    _ ≤ _ := by gcongr; nlinarith [sq_nonneg (r - 4)]

/-- The scaling of the heat kernel, for all derivatives. -/
theorem iteratedFDeriv_heat (n : ℕ) {t : ℝ} (ht : 0 < t) (x : Plane) :
    iteratedFDeriv ℝ n (heat t) x = (4 * Real.pi * t)⁻¹ • (√t)⁻¹ ^ n •
      iteratedFDeriv ℝ n (fun y : Plane => Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) ((√t)⁻¹ • x) := by
  have hg : ContDiff ℝ n (fun y : Plane => Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).exp
  have e : heat t = fun x => (4 * Real.pi * t)⁻¹ •
      (fun y : Plane => Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) ((√t)⁻¹ • x) := by
    funext x
    unfold heat
    dsimp only
    rw [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt ht.le,
      smul_eq_mul]
    congr 2
    field_simp
  have h1 := congrFun (iteratedFDeriv_comp_const_smul (√t)⁻¹ hg) x
  have h2 := iteratedFDeriv_const_smul_apply' (x := x) (a := (4 * Real.pi * t)⁻¹)
    (hg.comp (contDiff_const_smul (√t)⁻¹)).contDiffAt
  rw [e]
  exact h2.trans (congrArg _ h1)

theorem norm_iteratedFDeriv_heat_le (n : ℕ) {t : ℝ} (ht : 0 < t) (x : Plane) :
    ‖iteratedFDeriv ℝ n (heat t) x‖ ≤ ((4 * Real.pi)⁻¹ * (n.factorial * (n.factorial * Real.exp 3)))
      * t ^ (-(1 + (n : ℝ) / 2)) * Real.exp (-(‖x‖ ^ 2 / (8 * t))) := by
  rw [iteratedFDeriv_heat n ht, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have hy : ‖(√t)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / t := by
    rw [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt ht.le]
    field_simp
  have h1 := norm_iteratedFDeriv_gauss_le n ((√t)⁻¹ • x)
  have h2 := pow_mul_exp_le n (norm_nonneg ((√t)⁻¹ • x))
  have e1 : Real.exp (-(1 / 4 : ℝ) * ‖(√t)⁻¹ • x‖ ^ 2) =
      Real.exp (-(1 / 8) * ‖(√t)⁻¹ • x‖ ^ 2) * Real.exp (-(‖x‖ ^ 2 / (8 * t))) := by
    rw [← Real.exp_add, hy]; congr 1; field_simp; ring
  have e2 : t⁻¹ * (√t)⁻¹ ^ n = t ^ (-(1 + (n : ℝ) / 2)) := by
    rw [neg_add, Real.rpow_add ht, Real.rpow_neg_one, Real.rpow_neg ht.le, Real.sqrt_eq_rpow,
      inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 3; ring
  rw [← e2]
  calc _ ≤ (4 * Real.pi * t)⁻¹ * ((√t)⁻¹ ^ n * (n.factorial *
        Real.exp (-(1 / 4 : ℝ) * ‖(√t)⁻¹ • x‖ ^ 2) * (1 + ‖(√t)⁻¹ • x‖) ^ n)) := by gcongr
    _ = (4 * Real.pi)⁻¹ * (t⁻¹ * (√t)⁻¹ ^ n) * n.factorial * Real.exp (-(‖x‖ ^ 2 / (8 * t))) *
        ((1 + ‖(√t)⁻¹ • x‖) ^ n * Real.exp (-(1 / 8) * ‖(√t)⁻¹ • x‖ ^ 2)) := by
      rw [e1, mul_inv]; ring
    _ ≤ (4 * Real.pi)⁻¹ * (t⁻¹ * (√t)⁻¹ ^ n) * n.factorial * Real.exp (-(‖x‖ ^ 2 / (8 * t))) *
        (n.factorial * Real.exp 3) := by gcongr
    _ = _ := by ring

end Kernels

theorem Bg.HeatDeriv.proof : Bg.HeatDeriv.Stmt :=
  fun n => ⟨_, fun _ x ht => Kernels.norm_iteratedFDeriv_heat_le n ht x⟩

end PlanarDrift
