module

public import PlanarDrift.Statements.Flow.Series
public import PlanarDrift.Proofs.Flow.Series.Range

/-! `Flow.SeriesMean.Stmt` ((7.12), §7.4): the expansions around the free resolvent and
around the mean resolvent have the same sum, from `Flow.FreeBond.Stmt` and `Flow.MeanBond.Stmt`.

The sum `S` of the first series satisfies `S = R v`, `v = q + γ D S`. With `R̄ = R + γ R̄ T R` one
obtains `R̄ v = S + γ R̄ T S`, so `S = R̄ (q + γ (D - T) S)`, and the solution of this equation is
unique. -/

public section

open Set
open PlanarDrift.FlowBonds (norm_apply_le_osc osc_nonneg)

namespace PlanarDrift.FlowSeries

variable {ℓ : ℝ} {R Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {D : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
  {q : (Fin 2 → ℤ) → SourceSpace} {γ B B' A A' M C₀ : ℝ}

theorem seriesSum_eq_mean (h : Small γ B A M C₀ R D) (hR : IsBond B (1 / 4) M R)
    (hm : Small γ B' A' M C₀ Rm fun z => D z - T) (hT : ‖T‖ ≤ A) (hT1 : T (LocalSpace.one ℓ) = 0)
    (he : ∀ x, HasSum (fun y => γ • ((Rm (x - y)).comp T).comp (R y)) (Rm x - R x))
    (hq : Admissible M fun z => ‖q z‖) (z : Fin 2 → ℤ) :
    seriesSum γ R D q z = seriesSum γ Rm (fun z => D z - T) q z := by
  have hB := h.B_nonneg
  have hB' := hm.B_nonneg
  have hA := h.A_nonneg
  have hM := h.M_pos
  have hC := h.conv.one_le
  refine hm.unique hq hq (c := 2 * B) (by positivity) (fun z => (h.sum_bounds hq z).2)
    (fun z => ?_) z
  set S := seriesSum γ R D q with hS
  set v : (Fin 2 → ℤ) → SourceSpace := fun z => q z + γ • D z (S z) with hv
  set Q : (Fin 2 → ℤ) → ℝ := fun z => ‖q z‖ + A * (2 * B * wsum 1 M (fun z => ‖q z‖) z) with hQ
  have hvQ : ∀ z, ‖v z‖ ≤ Q z := fun z => by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.le_one).trans
      (h.norm_op_le z _ (h.sum_bounds hq z).2)
  have hw : Summable fun z' => Bg.weight 0 (1 / 10) M (z - z') * Q z' := by
    have h1 : Summable fun z' => Bg.weight 0 (1 / 10) M (z - z') * ‖q z'‖ :=
      Summable.of_nonneg_of_le (fun z' => mul_nonneg (weight_nonneg _ _ _ _) (norm_nonneg _))
        (fun z' => mul_le_mul_of_nonneg_right (weight_mono le_rfl (by norm_num) hM _)
          (norm_nonneg _)) (hq.summable_sub hM 0 z)
    have h2 := (conv_wsum h.conv hq h.one_le zero_le_one z).1.mul_left (A * (2 * B))
    refine (h1.add h2).congr fun z' => ?_
    simp only [hQ]
    ring
  have hP : Summable fun z' => Rm (z - z') (v z') := by
    refine Summable.of_norm_bounded (hw.mul_left B') fun z' => ?_
    refine ((Rm (z - z')).le_of_opNorm_le (hm.bond.norm_le _) _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hvQ z') (weight_nonneg _ _ _ _)) hB'
  have hSv : ∀ z, HasSum (fun z' => R (z - z') (v z')) (S z) := fun z => h.equation hq z
  set f : (Fin 2 → ℤ) × (Fin 2 → ℤ) → LocalSpace ℓ :=
    fun p => γ • Rm (z - p.2) (T (R (p.2 - p.1) (v p.1))) with hf
  set G : (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ := fun p => B' * A * B * (Bg.weight 1 (1 / 4) M
    (p.2 - p.1) * Bg.weight 0 (1 / 10) M (z - p.2) * Q p.1) with hG
  have hQ0 : ∀ z, 0 ≤ Q z := fun z => (norm_nonneg _).trans (hvQ z)
  have hG0 : 0 ≤ G := fun p => mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (weight_nonneg _ _ _ _) (weight_nonneg _ _ _ _)) (hQ0 _))
  have hGs : Summable G := by
    have key : ∀ x, Summable (fun y => G (x, y)) ∧ ∑' y, G (x, y) ≤
        B' * A * B * (C₀ * M) * (Bg.weight 0 (1 / 10) M (z - x) * Q x) := by
      intro x
      obtain ⟨h1, h2⟩ := h.conv.free M (z - x) h.one_le
      have h3 := (((Equiv.subLeft z).hasSum_iff.2 h1.hasSum).mul_right (Q x)).mul_left (B' * A * B)
      have e : (fun y => G (x, y)) = fun y => B' * A * B * (((fun y => Bg.weight 1 (1 / 4) M
          (z - x - y) * Bg.weight 0 (1 / 10) M y) ∘ (Equiv.subLeft z)) y * Q x) := by
        funext y
        simp only [hG, Function.comp_apply, Equiv.subLeft_apply]
        rw [show z - x - (z - y) = y - x by abel]
      rw [e]
      refine ⟨h3.summable, h3.tsum_eq.trans_le ?_⟩
      calc _ ≤ B' * A * B * (C₀ * M * Bg.weight 0 (1 / 10) M (z - x) * Q x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (hQ0 x)) (by positivity)
        _ = _ := by ring
    exact (summable_prod_of_nonneg hG0).2 ⟨fun x => (key x).1,
      Summable.of_nonneg_of_le (fun x => tsum_nonneg fun y => hG0 _) (fun x => (key x).2)
        (hw.mul_left _)⟩
  have hfs : Summable f := by
    refine Summable.of_norm_bounded hGs fun p => ?_
    rw [hf, norm_smul, Real.norm_eq_abs, abs_of_nonneg h.nonneg]
    refine (mul_le_of_le_one_left (norm_nonneg _) h.le_one).trans ?_
    have h1 : ‖T (R (p.2 - p.1) (v p.1))‖ ≤
        A * (B * Bg.weight 1 (1 / 4) M (p.2 - p.1) * Q p.1) :=
      (norm_apply_le_osc _ hT1 _).trans (mul_le_mul hT ((hR.osc_le _ _).trans
        (mul_le_mul_of_nonneg_left (hvQ _) (mul_nonneg hB (weight_nonneg _ _ _ _))))
          (osc_nonneg _) hA)
    calc _ ≤ B' * Bg.weight 0 (1 / 10) M (z - p.2) *
          (A * (B * Bg.weight 1 (1 / 4) M (p.2 - p.1) * Q p.1)) :=
          ((Rm (z - p.2)).le_of_opNorm_le (hm.bond.norm_le _) _).trans
            (mul_le_mul_of_nonneg_left h1 (mul_nonneg hB' (weight_nonneg _ _ _ _)))
      _ = _ := by simp only [hG]; ring
  have h1 : HasSum (fun z' => (Rm (z - z') - R (z - z')) (v z')) (∑' p, f p) := by
    refine hfs.hasSum.prod_fiberwise fun z' => ?_
    have h2 := ((Equiv.subRight z').hasSum_iff.2 (he (z - z'))).mapL
      (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) (v z'))
    refine h2.congr_fun fun y => ?_
    simp [hf]
  have h2 : HasSum (fun y => γ • Rm (z - y) (T (S y))) (∑' p, f p) := by
    refine ((Equiv.prodComm _ _).hasSum_iff.2 hfs.hasSum).prod_fiberwise fun y => ?_
    exact ((hSv y).mapL ((Rm (z - y)).comp T)).const_smul γ
  have h3 := (hP.hasSum.sub (hSv z)).unique (h1.congr_fun fun z' => by simp)
  have h4 := hP.hasSum.sub h2
  rw [← h3, sub_sub_cancel] at h4
  refine h4.congr_fun fun z' => ?_
  simp only [hv, map_add, map_smul, map_sub, smul_sub, _root_.sub_apply]
  abel

/-- The constant of the free bond is of the class `Λ`. -/
theorem exists_free_const (L C : ℕ) : ∃ N : ℕ, ∀ (g σ K A : ℝ) (ℓ : ℕ), IsRange L g σ K ℓ A →
    C * (ℓ : ℝ) ^ C * (1 + Real.log K) ≤ logs N g := by
  obtain ⟨c, hc⟩ := exists_pow_le_logs L C
  refine ⟨(C * c + C + c) * 3 + (C * c + C + c) + 3, fun g σ K A ℓ hr => ?_⟩
  have hg := hr.g_mem
  have hK := hr.length_mem.1
  have hK0 : 0 < K := by linarith
  have h1 : Real.log K ≤ 2 + Real.log g⁻¹ := by
    have h2 := Real.log_le_log hK0 hr.length_mem.2
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hg.1 _).ne', Real.log_rpow hg.1] at h2
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have h4 := one_le_base hg
    rw [Real.log_inv] at h4 ⊢
    linarith
  have h2 : 1 + Real.log K ≤ logs 3 g := by
    have h3 := one_le_base hg
    have h4 : 1 + Real.log g⁻¹ ≤ (1 + Real.log g⁻¹) ^ 3 := le_self_pow₀ h3 (by norm_num)
    unfold logs
    push_cast
    linarith
  exact mul_le_logs hg (mul_le_logs hg (natCast_le_logs hg C) (by positivity)
    ((pow_le_pow_left₀ (by positivity) hr.side_le C).trans (hc g hg)))
    (by linarith [Real.log_nonneg hK]) h2

theorem isBond_mono {B B' κ κ' M : ℝ} (h : IsBond B κ M R) (hBB : B ≤ B') (hB : 0 ≤ B')
    (hκ : κ' ≤ κ) (hM : 0 < M) : IsBond B' κ' M R := by
  have hw : ∀ a x, B * Bg.weight a κ M x ≤ B' * Bg.weight a κ' M x := fun a x =>
    mul_le_mul hBB (weight_mono le_rfl hκ hM x) (weight_nonneg _ _ _ _) hB
  exact ⟨fun x => (h.norm_le x).trans (hw 0 x), fun x u =>
    (h.osc_le x u).trans (mul_le_mul_of_nonneg_right (hw 1 x) (norm_nonneg u))⟩

/-- The free bond is a bond with a constant of the class `Λ`. -/
theorem exists_free (hF : Flow.FreeBond.Stmt) (L : ℕ) : ∃ N : ℕ, ∀ (g σ K A : ℝ) (ℓ : ℕ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ), IsRange L g σ K ℓ A →
    IsFreeBond σ K ℓ R → IsBond (logs N g) (1 / 4) (K + ℓ) R := by
  obtain ⟨C, hF⟩ := hF
  obtain ⟨N, hN⟩ := exists_free_const L C
  exact ⟨N, fun g σ K A ℓ R hr hR => isBond_mono
    ((hF σ K ℓ hr.sigma_mem hr.length_mem.1 hr.three_le).2 R hR).1 (hN g σ K A ℓ hr)
    (logs_nn hr.g_mem N) le_rfl (by linarith [one_le_length hr])⟩

end PlanarDrift.FlowSeries

namespace PlanarDrift

open FlowSeries in
theorem Flow.SeriesMean.proof_of (hF : Flow.FreeBond.Stmt) (hM : Flow.MeanBond.Stmt) :
    Flow.SeriesMean.Stmt := by
  intro L
  obtain ⟨C₀, hC₀⟩ := exists_convConst
  obtain ⟨N, hN⟩ := exists_free hF L
  obtain ⟨C, g₁, hg₁, hM⟩ := hM L
  obtain ⟨g₂, hg₂, h2⟩ := exists_small L N hC₀
  obtain ⟨g₃, hg₃, h3⟩ := exists_small (L + L) C hC₀
  refine ⟨min g₁ (min g₂ g₃), by positivity, fun g σ K A ℓ R T D q hg hr hR hT hD hq z => ?_⟩
  obtain ⟨-, -, -, he, hb, -⟩ := hM g σ K A ℓ R T (hg.trans (min_le_left _ _)) hr hR hT
  have hR4 := hN g σ K A ℓ R hr hR
  have hM0 : 0 < K + ℓ := by linarith [one_le_length hr]
  have s2 := (h2 g σ K A ℓ R D (hg.trans ((min_le_right _ _).trans (min_le_left _ _))) hr
    (isBond_mono hR4 le_rfl (logs_nn hr.g_mem N) (by norm_num) hM0) hD).1
  have s3 := (h3 g σ K (2 * A) ℓ (meanBond (1 - (K ^ 2)⁻¹) R T) (fun z => D z - T)
    (hg.trans ((min_le_right _ _).trans (min_le_right _ _))) (range_double hr) hb fun z =>
      ⟨(norm_sub_le _ _).trans (by linarith [(hD z).1, hT.norm_le]), by
        rw [_root_.sub_apply, (hD z).2, hT.one, sub_zero]⟩).1
  exact seriesSum_eq_mean s2 hR4 s3 hT.norm_le hT.one he ⟨fun z => norm_nonneg _, hq⟩ z

end PlanarDrift
