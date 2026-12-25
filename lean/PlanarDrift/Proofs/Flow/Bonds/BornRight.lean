module

public import PlanarDrift.Proofs.Flow.Bonds.Born

/-! The equation of the mean resolvent with the free bond on the right, §7.3. -/

public section

namespace PlanarDrift.FlowBonds

variable {ℓ : ℝ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {T : LocalSpace ℓ →L[ℝ] SourceSpace} {γ B A M C₀ : ℝ}

namespace Small

variable (h : Small γ B A M C₀ R T)
include h

theorem norm_TR_le (y : Fin 2 → ℤ) :
    ‖T.comp (R y)‖ ≤ A * (B * Bg.weight 1 (1 / 4) M y) :=
  norm_T_comp_le h.A_nonneg h.norm_T h.one (mul_nonneg h.B_nonneg (weight_nonneg _ _ _ _))
    (h.bond.osc_le y)

theorem summable_free (a : ℕ) : Summable (Bg.weight a (1 / 4) M) :=
  Summable.of_nonneg_of_le (weight_nonneg _ _ _)
    (weight_mono le_rfl (by norm_num) (by norm_num) h.M_pos le_rfl)
    (h.conv.summable_one M a h.one_le)

theorem summable_sub (x : Fin 2 → ℤ) (a : ℕ) :
    Summable fun y => Bg.weight a (1 / 4) M (x - y) :=
  (h.summable_free a).comp_injective (Equiv.subLeft x).injective

theorem summable_right (m : ℕ) (x : Fin 2 → ℤ) :
    Summable fun y => (bornBond γ R T m (x - y)).comp (T.comp (R y)) := by
  have hB := h.B_nonneg
  have hA := h.A_nonneg
  have hq := pow_nonneg h.q_nonneg m
  refine summable_comp (fun y => ((h.born_bounds m (x - y)).1.trans
    (mul_le_of_le_one_right (mul_nonneg hB hq) (weight_le_one (by norm_num) h.M_pos _))))
    h.norm_TR_le ?_
  exact ((h.summable_free 1).mul_left B).mul_left A |>.mul_left _

theorem born_succ_right (m : ℕ) (x : Fin 2 → ℤ) : bornBond γ R T (m + 1) x =
    γ • ∑' y, (bornBond γ R T m (x - y)).comp (T.comp (R y)) := by
  have hB := h.B_nonneg
  have hA := h.A_nonneg
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have hq := pow_nonneg h.q_nonneg m
    set f : (Fin 2 → ℤ) → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ := fun y z =>
      ((R (x - y)).comp T).comp ((bornBond γ R T m (y - z)).comp (T.comp (R z))) with hf
    have hs : Summable (Function.uncurry f) := by
      have h1 := ((h.summable_sub x 0).mul_left
        (B * A * (B * (B * A * (C₀ * M)) ^ m))).mul_of_nonneg
        ((h.summable_free 1).mul_left (A * B))
        (fun y => mul_nonneg (by positivity) (weight_nonneg _ _ _ _))
        (fun y => mul_nonneg (by positivity) (weight_nonneg _ _ _ _))
      refine Summable.of_norm_bounded h1 fun p => ?_
      have h2 : ‖(R (x - p.1)).comp T‖ ≤ B * Bg.weight 0 (1 / 4) M (x - p.1) * A :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (h.bond.norm_le _) h.norm_T
          (norm_nonneg _) (mul_nonneg hB (weight_nonneg _ _ _ _)))
      have h3 : ‖bornBond γ R T m (p.1 - p.2)‖ ≤ B * (B * A * (C₀ * M)) ^ m :=
        (h.born_bounds m _).1.trans
          (mul_le_of_le_one_right (mul_nonneg hB hq) (weight_le_one (by norm_num) h.M_pos _))
      have h4 := (ContinuousLinearMap.opNorm_comp_le (bornBond γ R T m (p.1 - p.2))
        (T.comp (R p.2))).trans (mul_le_mul h3 (h.norm_TR_le p.2) (norm_nonneg _)
          (mul_nonneg hB hq))
      refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h2 h4 (norm_nonneg _)
        (mul_nonneg (mul_nonneg hB (weight_nonneg _ _ _ _)) hA))).trans_eq ?_
      ring
    have h1 : ∀ y, ((R (x - y)).comp T).comp (bornBond γ R T (m + 1) y) = γ • ∑' z, f y z := by
      intro y
      rw [ih y, ContinuousLinearMap.comp_smul]
      congr 1
      exact ((h.summable_right m y).hasSum.mapL ((ContinuousLinearMap.compL ℝ SourceSpace
        (LocalSpace ℓ) (LocalSpace ℓ)) ((R (x - y)).comp T))).tsum_eq.symm
    have h2 : ∀ z, (bornBond γ R T (m + 1) (x - z)).comp (T.comp (R z)) =
        γ • ∑' y, f y z := by
      intro z
      have h3 := (h.summable_inner m (x - z)).hasSum.mapL ((ContinuousLinearMap.compL ℝ SourceSpace
        SourceSpace (LocalSpace ℓ)).flip (T.comp (R z)))
      rw [bornBond, ContinuousLinearMap.smul_comp]
      congr 1
      refine h3.tsum_eq.symm.trans ?_
      rw [← (Equiv.subRight z).tsum_eq]
      refine tsum_congr fun y => ?_
      simp only [hf, Equiv.subRight_apply]
      rw [show x - z - (y - z) = x - y by abel]
      rfl
    rw [bornBond]
    simp only [h1, h2, tsum_const_smul'']
    rw [hs.tsum_comm]

/-- The equation, with the free bond on the right. -/
theorem equation_right (x : Fin 2 → ℤ) :
    HasSum (fun y => γ • ((meanBond γ R T (x - y)).comp T).comp (R y))
      (meanBond γ R T x - R x) := by
  have hB := h.B_nonneg
  have hA := h.A_nonneg
  have hq := h.q_nonneg
  set f : ℕ × (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ :=
    fun p => (bornBond γ R T p.1 (x - p.2)).comp (T.comp (R p.2)) with hf
  have hs : Summable f := by
    have h1 := (h.summable_geom.mul_left B).mul_of_nonneg
      (((h.summable_free 1).mul_left B).mul_left A)
      (fun m => mul_nonneg hB (pow_nonneg hq m))
      (fun y => mul_nonneg hA (mul_nonneg hB (weight_nonneg _ _ _ _)))
    refine Summable.of_norm_bounded h1 fun p => ?_
    have h3 : ‖bornBond γ R T p.1 (x - p.2)‖ ≤ B * (B * A * (C₀ * M)) ^ p.1 :=
      (h.born_bounds p.1 _).1.trans (mul_le_of_le_one_right (mul_nonneg hB (pow_nonneg hq _))
        (weight_le_one (by norm_num) h.M_pos _))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h3 (h.norm_TR_le p.2)
      (norm_nonneg _) (mul_nonneg hB (pow_nonneg hq _)))
  have h3 : HasSum (fun m => ∑' y, f (m, y)) (∑' p, f p) :=
    hs.hasSum.prod_fiberwise fun m => (h.summable_right m x).hasSum
  have h4 : HasSum (fun m => bornBond γ R T (m + 1) x) (γ • ∑' p, f p) := by
    simpa only [h.born_succ_right] using h3.const_smul γ
  rw [(h.hasSum_born_succ x).unique h4]
  have h5 : HasSum (fun y => ((meanBond γ R T (x - y)).comp T).comp (R y)) (∑' p, f p) := by
    refine ((Equiv.prodComm _ _).hasSum_iff.2 hs.hasSum).prod_fiberwise fun y => ?_
    exact (h.summable_born (x - y)).hasSum.mapL ((ContinuousLinearMap.compL ℝ SourceSpace
        SourceSpace (LocalSpace ℓ)).flip (T.comp (R y)))
  exact h5.const_smul γ

end Small

end PlanarDrift.FlowBonds
