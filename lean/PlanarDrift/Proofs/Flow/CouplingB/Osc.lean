module

public import PlanarDrift.Defs.FlowChain

/-! Tools for `Flow.LongBond.Stmt` and `Flow.FourLong.Stmt`: operators which vanish on constants are
bounded by the distance from the constants, and the calculus of the class `Λ` (§7.2). -/

public section

open Set

namespace PlanarDrift.CouplingB

/-! ### The distance from the constants -/

section osc

variable {l : ℝ}

theorem norm_le_osc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : LocalSpace l →L[ℝ] V} (h1 : T (LocalSpace.one l) = 0) {A : ℝ} (hA : ‖T‖ ≤ A)
    (w : LocalSpace l) : ‖T w‖ ≤ A * w.osc := by
  have hA0 := (norm_nonneg T).trans hA
  unfold LocalSpace.osc
  rw [Real.mul_iInf_of_nonneg hA0]
  refine le_ciInf fun c => ?_
  have e : T w = T (w - c • LocalSpace.one l) := by rw [map_sub, map_smul, h1, smul_zero, sub_zero]
  rw [e]
  exact T.le_of_opNorm_le hA _

end osc

/-! ### The class `Λ` -/

/-- The logarithm of which the constants of the class `Λ` are powers. -/
@[expose] noncomputable def lam (g : ℝ) : ℝ := 1 + Real.log g⁻¹

theorem logs_eq (C : ℕ) (g : ℝ) : logs C g = C * lam g ^ C := rfl

theorem one_le_lam {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) : 1 ≤ lam g := by
  have : 0 ≤ Real.log g⁻¹ := Real.log_nonneg ((one_le_inv₀ hg.1).2 hg.2.le)
  rw [lam]; linarith

/-- A bound by a constant times a power is a bound of the class `Λ`, for every larger constant. -/
theorem le_logs {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) {B : ℝ} {n C : ℕ} (hB : B ≤ C) (hn : n ≤ C) :
    B * lam g ^ n ≤ logs C g := by
  have h := one_le_lam hg
  rw [logs_eq]
  gcongr

theorem logs_mono {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) {C C' : ℕ} (h : C ≤ C') :
    logs C g ≤ logs C' g := le_logs hg (by exact_mod_cast h) h

/-- A power of `ℓ ≤ Λ` is of the class `Λ`. -/
theorem side_pow_le {L ℓ : ℕ} {g : ℝ} (hℓ : (ℓ : ℝ) ≤ logs L g) (n : ℕ) :
    (ℓ : ℝ) ^ n ≤ (L : ℝ) ^ n * lam g ^ (L * n) := by
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ n

/-- `log K ≤ C log g⁻¹` for `K ≤ 3 g^{-1/3}`. -/
theorem log_le_lam {g K : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) (hK : K ∈ Icc 1 (3 * g ^ (-(1 / 3) : ℝ))) :
    1 + Real.log K ≤ 3 * lam g := by
  have h0 : 0 < g ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hg.1 _
  have h1 : Real.log K ≤ Real.log 3 + Real.log g⁻¹ / 3 := by
    refine (Real.log_le_log (by linarith [hK.1]) hK.2).trans_eq ?_
    rw [Real.log_mul (by norm_num) h0.ne', Real.log_rpow hg.1, Real.log_inv]
    ring
  have h2 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h3 : 0 ≤ Real.log g⁻¹ := Real.log_nonneg ((one_le_inv₀ hg.1).2 hg.2.le)
  rw [lam]; linarith

/-! ### Weights -/

theorem weight_nonneg (a : ℕ) (κ K : ℝ) (x : Fin 2 → ℤ) : 0 ≤ Bg.weight a κ K x := by
  unfold Bg.weight; positivity

theorem weight_mono (a : ℕ) {κ κ' K K' : ℝ} (hκ : 0 ≤ κ') (h : κ' ≤ κ) (hK : 0 < K)
    (hKK : K ≤ K') (x : Fin 2 → ℤ) : Bg.weight a κ K x ≤ Bg.weight a κ' K' x := by
  have hκ' : 0 ≤ κ := hκ.trans h
  unfold Bg.weight
  gcongr

end PlanarDrift.CouplingB
