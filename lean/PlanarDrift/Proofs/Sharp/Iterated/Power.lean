module

public import PlanarDrift.Statements.Sharp.Hoeffding
public import Mathlib.Analysis.PSeries

/-! The coupling along the powers of two, §13.1: `g⁻¹ = g₀⁻¹ + n log 2`. Proof of `Sharp.PowerSum`.
-/

public section

open Filter Topology

namespace PlanarDrift

namespace SharpIterated

variable {η Q : ℝ}

lemma inv_coupling_two_pow (η Q : ℝ) (n : ℕ) :
    (coupling η Q (2 ^ n))⁻¹ = (η ^ 2 * Q / (4 * Real.pi))⁻¹ + n * Real.log 2 := by
  rw [coupling, idealCoupling, max_eq_right (one_le_pow₀ one_le_two), inv_inv, Real.log_pow]

lemma coupling_two_pow_pos (hη : 0 < η) (hQ : 0 < Q) (n : ℕ) : 0 < coupling η Q (2 ^ n) := by
  rw [← inv_pos, inv_coupling_two_pow]
  have := Real.log_pos one_lt_two
  positivity

lemma tendsto_inv_coupling (η Q : ℝ) :
    Tendsto (fun n : ℕ => (coupling η Q (2 ^ n))⁻¹) atTop atTop := by
  simp_rw [inv_coupling_two_pow]
  exact tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two))

lemma tendsto_coupling (η Q : ℝ) :
    Tendsto (fun n : ℕ => coupling η Q (2 ^ n)) atTop (𝓝 0) := by
  exact (tendsto_inv_coupling η Q).inv_tendsto_atTop.congr fun n => inv_inv _

end SharpIterated

open SharpIterated in
theorem Sharp.PowerSum.proof : Sharp.PowerSum.Stmt := by
  intro η Q a hη hQ ha
  have hl := Real.log_pos one_lt_two
  refine (summable_nat_add_iff 1).1 ?_
  have h1 : Summable fun n : ℕ => (Real.log 2) ^ (-a) * (1 / ((n + 1 : ℕ) : ℝ) ^ a) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 ha)).mul_left _
  refine h1.of_nonneg_of_le (fun n => (Real.rpow_pos_of_pos (coupling_two_pow_pos hη hQ _) _).le)
    fun n => ?_
  have h2 : 0 < ((n + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
  have h3 : coupling η Q (2 ^ (n + 1)) ≤ (((n + 1 : ℕ) : ℝ) * Real.log 2)⁻¹ := by
    rw [le_inv_comm₀ (coupling_two_pow_pos hη hQ _) h2, inv_coupling_two_pow]
    exact le_add_of_nonneg_left (by positivity)
  calc _ ≤ (((n + 1 : ℕ) : ℝ) * Real.log 2)⁻¹ ^ a :=
        Real.rpow_le_rpow (coupling_two_pow_pos hη hQ _).le h3 (by linarith)
    _ = _ := by
        rw [Real.inv_rpow h2.le, Real.mul_rpow (by positivity) hl.le, Real.rpow_neg hl.le, mul_inv,
          one_div, mul_comm]

end PlanarDrift
