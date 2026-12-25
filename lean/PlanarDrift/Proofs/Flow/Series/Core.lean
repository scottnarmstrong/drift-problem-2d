module

public import PlanarDrift.Proofs.Flow.Bonds.Osc
public import PlanarDrift.Proofs.Flow.Series.Weights

/-! The series (7.12) for operators `D z` which vanish on constants, §7.4: convergence,
the equation, the bounds, and uniqueness. Everything follows from one number, `B A C₀ M ≤ 1/2`,
where `B` is the constant of the bond, `A` that of the operators and `M = K + ℓ`. -/

public section

open PlanarDrift.FlowBonds (norm_apply_le_osc osc_hasSum_le osc_nonneg osc_smul_le osc_sub_le)

namespace PlanarDrift.FlowSeries

variable {ℓ : ℝ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {D : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace} {q : (Fin 2 → ℤ) → SourceSpace}
  {γ B A M C₀ : ℝ} {Q : (Fin 2 → ℤ) → ℝ}

/-- The data of the series. -/
structure Small (γ B A M C₀ : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace) : Prop where
  bond : IsBond B (1 / 10) M R
  op : ∀ z, ‖D z‖ ≤ A ∧ D z (LocalSpace.one ℓ) = 0
  nonneg : 0 ≤ γ
  le_one : γ ≤ 1
  B_nonneg : 0 ≤ B
  A_nonneg : 0 ≤ A
  one_le : 1 ≤ M
  conv : ConvConst C₀
  small : B * A * (C₀ * M) ≤ 1 / 2

theorem admissible_const (hC : ConvConst C₀) (hM : 1 ≤ M) {c : ℝ} (hc : 0 ≤ c) :
    Admissible M fun _ => c :=
  ⟨fun _ => hc, (hC.sum_zero M hM).1.mul_right c⟩

namespace Small

variable (h : Small γ B A M C₀ R D)
include h

theorem M_pos : 0 < M := by linarith [h.one_le]

theorem q_nonneg : 0 ≤ B * A * (C₀ * M) :=
  mul_nonneg (mul_nonneg h.B_nonneg h.A_nonneg)
    (mul_nonneg (by linarith [h.conv.one_le]) h.M_pos.le)

/-- The operators `D z` are bounded by the distance from the constants. -/
theorem norm_op_le (z : Fin 2 → ℤ) (w : LocalSpace ℓ) {c : ℝ} (hw : w.osc ≤ c) :
    ‖D z w‖ ≤ A * c :=
  (norm_apply_le_osc _ (h.op z).2 w).trans
    (mul_le_mul (h.op z).1 hw (osc_nonneg _) h.A_nonneg)

/-- A sum of sources. -/
theorem source {u : (Fin 2 → ℤ) → SourceSpace} (hQ : Admissible M Q) (hu : ∀ z, ‖u z‖ ≤ Q z)
    (z : Fin 2 → ℤ) :
    Summable (fun z' => R (z - z') (u z')) ∧
    ‖∑' z', R (z - z') (u z')‖ ≤ B * wsum 0 M Q z ∧
    (∑' z', R (z - z') (u z')).osc ≤ B * wsum 1 M Q z := by
  have hB := h.B_nonneg
  have hM := h.M_pos
  have hs := fun a => (hQ.summable_sub hM a z).mul_left B
  have hw : ∀ a x, Bg.weight a (1 / 10) M x ≤ Bg.weight a (1 / 20) M x := fun a x =>
    weight_mono le_rfl (by norm_num) hM x
  have b0 : ∀ z', ‖R (z - z') (u z')‖ ≤ B * (Bg.weight 0 (1 / 20) M (z - z') * Q z') := by
    intro z'
    have := weight_nonneg 0 (1 / 20) M (z - z')
    calc _ ≤ B * Bg.weight 0 (1 / 10) M (z - z') * ‖u z'‖ :=
          (R (z - z')).le_of_opNorm_le (h.bond.norm_le _) _
      _ ≤ B * Bg.weight 0 (1 / 20) M (z - z') * Q z' := by
          gcongr
          · exact hw 0 _
          · exact hu z'
      _ = _ := by ring
  have b1 : ∀ z', (R (z - z') (u z')).osc ≤ B * (Bg.weight 1 (1 / 20) M (z - z') * Q z') := by
    intro z'
    have := weight_nonneg 1 (1 / 20) M (z - z')
    calc _ ≤ B * Bg.weight 1 (1 / 10) M (z - z') * ‖u z'‖ := h.bond.osc_le _ _
      _ ≤ B * Bg.weight 1 (1 / 20) M (z - z') * Q z' := by
          gcongr
          · exact hw 1 _
          · exact hu z'
      _ = _ := by ring
  have hS := Summable.of_norm_bounded (hs 0) b0
  refine ⟨hS, ?_, ?_⟩
  · refine (tsum_of_norm_bounded (hs 0).hasSum b0).trans_eq ?_
    rw [tsum_mul_left, wsum_def]
  · refine (osc_hasSum_le hS.hasSum b1 (hs 1).hasSum).trans_eq ?_
    rw [tsum_mul_left, wsum_def]

/-- One step of the series. -/
theorem step {w : (Fin 2 → ℤ) → LocalSpace ℓ} (hQ : Admissible M Q) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ z, (w z).osc ≤ c * wsum 1 M Q z) (z : Fin 2 → ℤ) :
    Summable (fun z' => R (z - z') (D z' (w z'))) ∧
    ‖∑' z', R (z - z') (D z' (w z'))‖ ≤ B * A * (C₀ * M) * c * wsum 0 M Q z ∧
    (∑' z', R (z - z') (D z' (w z'))).osc ≤ B * A * (C₀ * M) * c * wsum 1 M Q z := by
  have hB := h.B_nonneg
  have hA := h.A_nonneg
  have hD := fun z' => h.norm_op_le z' (w z') (hw z')
  have hs : ∀ a ≤ 1, Summable fun z' =>
      B * A * c * (Bg.weight a (1 / 10) M (z - z') * wsum 1 M Q z') := fun a ha =>
    (conv_wsum h.conv hQ h.one_le ha z).1.mul_left _
  have hb : ∀ a ≤ 1, ∑' z', B * A * c * (Bg.weight a (1 / 10) M (z - z') * wsum 1 M Q z') ≤
      B * A * (C₀ * M) * c * wsum a M Q z := fun a ha => by
    rw [tsum_mul_left]
    calc _ ≤ B * A * c * (C₀ * M * wsum a M Q z) :=
          mul_le_mul_of_nonneg_left (conv_wsum h.conv hQ h.one_le ha z).2 (by positivity)
      _ = _ := by ring
  have e : ∀ a z', B * Bg.weight a (1 / 10) M (z - z') * (A * (c * wsum 1 M Q z')) =
      B * A * c * (Bg.weight a (1 / 10) M (z - z') * wsum 1 M Q z') := fun a z' => by ring
  have hwn := fun a z' => mul_nonneg hB (weight_nonneg a (1 / 10) M (z - z'))
  have b0 : ∀ z', ‖R (z - z') (D z' (w z'))‖ ≤
      B * A * c * (Bg.weight 0 (1 / 10) M (z - z') * wsum 1 M Q z') := fun z' => by
    rw [← e]
    exact ((R (z - z')).le_of_opNorm_le (h.bond.norm_le _) _).trans
      (mul_le_mul_of_nonneg_left (hD z') (hwn 0 z'))
  have b1 : ∀ z', (R (z - z') (D z' (w z'))).osc ≤
      B * A * c * (Bg.weight 1 (1 / 10) M (z - z') * wsum 1 M Q z') := fun z' => by
    rw [← e]
    exact (h.bond.osc_le _ _).trans (mul_le_mul_of_nonneg_left (hD z') (hwn 1 z'))
  have hS := Summable.of_norm_bounded (hs 0 zero_le_one) b0
  exact ⟨hS, (tsum_of_norm_bounded (hs 0 zero_le_one).hasSum b0).trans (hb 0 zero_le_one),
    (osc_hasSum_le hS.hasSum b1 (hs 1 le_rfl).hasSum).trans (hb 1 le_rfl)⟩

variable (hq : Admissible M fun z => ‖q z‖)
include hq

theorem term_bounds (m : ℕ) (z : Fin 2 → ℤ) :
    ‖seriesTerm γ R D q m z‖ ≤
      B * (B * A * (C₀ * M)) ^ m * wsum 0 M (fun z => ‖q z‖) z ∧
    (seriesTerm γ R D q m z).osc ≤
      B * (B * A * (C₀ * M)) ^ m * wsum 1 M (fun z => ‖q z‖) z := by
  induction m generalizing z with
  | zero =>
    simp only [seriesTerm, pow_zero, mul_one]
    exact (h.source hq (fun z => le_rfl) z).2
  | succ m ih =>
    obtain ⟨-, h2, h3⟩ := h.step hq (mul_nonneg h.B_nonneg (pow_nonneg h.q_nonneg m))
      (fun z => (ih z).2) z
    constructor
    · rw [seriesTerm, norm_smul, Real.norm_eq_abs, abs_of_nonneg h.nonneg, pow_succ]
      exact (mul_le_of_le_one_left (norm_nonneg _) h.le_one).trans (h2.trans_eq (by ring))
    · rw [seriesTerm, pow_succ]
      refine (osc_smul_le _ _).trans ?_
      rw [abs_of_nonneg h.nonneg]
      exact (mul_le_of_le_one_left (osc_nonneg _) h.le_one).trans (h3.trans_eq (by ring))

omit hq in
theorem summable_geom : Summable fun m : ℕ => (B * A * (C₀ * M)) ^ m :=
  summable_geometric_of_lt_one h.q_nonneg (h.small.trans_lt (by norm_num))

omit hq in
theorem tsum_geom_le : ∑' m : ℕ, (B * A * (C₀ * M)) ^ m ≤ 2 := by
  rw [tsum_geometric_of_lt_one h.q_nonneg (h.small.trans_lt (by norm_num))]
  rw [inv_le_comm₀ (by linarith [h.small]) (by norm_num)]
  linarith [h.small]

theorem summable_inner (m : ℕ) (z : Fin 2 → ℤ) :
    Summable fun z' => R (z - z') (D z' (seriesTerm γ R D q m z')) :=
  (h.step hq (mul_nonneg h.B_nonneg (pow_nonneg h.q_nonneg m))
    (fun z => (h.term_bounds hq m z).2) z).1

theorem summable_term (z : Fin 2 → ℤ) : Summable fun m => seriesTerm γ R D q m z :=
  Summable.of_norm_bounded ((h.summable_geom.mul_left B).mul_right _)
    fun m => (h.term_bounds hq m z).1

theorem sum_bounds (z : Fin 2 → ℤ) :
    ‖seriesSum γ R D q z‖ ≤ 2 * B * wsum 0 M (fun z => ‖q z‖) z ∧
    (seriesSum γ R D q z).osc ≤ 2 * B * wsum 1 M (fun z => ‖q z‖) z := by
  have hB := h.B_nonneg
  have hs := fun a => ((h.summable_geom.mul_left B).mul_right (wsum a M (fun z => ‖q z‖) z)).hasSum
  have hb : ∀ a, ∑' m : ℕ, B * (B * A * (C₀ * M)) ^ m * wsum a M (fun z => ‖q z‖) z ≤
      2 * B * wsum a M (fun z => ‖q z‖) z := fun a => by
    rw [tsum_mul_right, tsum_mul_left]
    nlinarith [h.tsum_geom_le, mul_nonneg hB (hq.wsum_nonneg a z)]
  exact ⟨(tsum_of_norm_bounded (hs 0) fun m => (h.term_bounds hq m z).1).trans (hb 0),
    (osc_hasSum_le (h.summable_term hq z).hasSum (fun m => (h.term_bounds hq m z).2) (hs 1)).trans
      (hb 1)⟩

/-- The sum solves the equation `w = R (q + γ D w)`. -/
theorem equation (z : Fin 2 → ℤ) :
    HasSum (fun z' => R (z - z') (q z' + γ • D z' (seriesSum γ R D q z')))
      (seriesSum γ R D q z) := by
  have hB := h.B_nonneg
  have hA := h.A_nonneg
  have hr := h.q_nonneg
  set f : ℕ × (Fin 2 → ℤ) → LocalSpace ℓ :=
    fun p => R (z - p.2) (D p.2 (seriesTerm γ R D q p.1 p.2)) with hf
  have hs : Summable f := by
    have h1 := (h.summable_geom.mul_left (B * A * B)).mul_of_nonneg
      (conv_wsum h.conv hq h.one_le zero_le_one z).1
      (fun m => mul_nonneg (by positivity) (pow_nonneg hr m))
      (fun y => mul_nonneg (weight_nonneg _ _ _ _) (hq.wsum_nonneg _ _))
    refine Summable.of_norm_bounded h1 fun p => ?_
    calc ‖f p‖ ≤ B * Bg.weight 0 (1 / 10) M (z - p.2) *
          (A * (B * (B * A * (C₀ * M)) ^ p.1 * wsum 1 M (fun z => ‖q z‖) p.2)) :=
          ((R (z - p.2)).le_of_opNorm_le (h.bond.norm_le _) _).trans
            (mul_le_mul_of_nonneg_left (h.norm_op_le _ _ (h.term_bounds hq p.1 p.2).2)
              (mul_nonneg hB (weight_nonneg _ _ _ _)))
      _ = _ := by ring
  have h3 : HasSum (fun m => ∑' y, f (m, y)) (∑' p, f p) :=
    hs.hasSum.prod_fiberwise fun m => (h.summable_inner hq m z).hasSum
  have h4 : HasSum (fun m => seriesTerm γ R D q (m + 1) z) (γ • ∑' p, f p) := h3.const_smul γ
  have h1 := (hasSum_nat_add_iff' (f := fun m => seriesTerm γ R D q m z) 1).2
    (h.summable_term hq z).hasSum
  have h5 := h1.unique h4
  have h6 : HasSum (fun z' => R (z - z') (D z' (seriesSum γ R D q z'))) (∑' p, f p) := by
    refine ((Equiv.prodComm _ _).hasSum_iff.2 hs.hasSum).prod_fiberwise fun y => ?_
    exact (h.summable_term hq y).hasSum.mapL ((R (z - y)).comp (D y))
  have h7 := (h.source hq (fun z => le_rfl) z).1.hasSum.add (h6.const_smul γ)
  convert h7 using 1
  · funext z'
    simp
  · rw [← h5]
    simp [seriesSum, seriesTerm]

omit hq in
/-- A solution of the equation without sources vanishes. -/
theorem eq_zero {w : (Fin 2 → ℤ) → LocalSpace ℓ} (hQ : Admissible M Q) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ z, (w z).osc ≤ c * wsum 1 M Q z)
    (he : ∀ z, HasSum (fun z' => R (z - z') (γ • D z' (w z'))) (w z)) (z : Fin 2 → ℤ) :
    w z = 0 := by
  have hr := h.q_nonneg
  have e : ∀ z, w z = γ • ∑' z', R (z - z') (D z' (w z')) := fun z => by
    rw [← (he z).tsum_eq]
    simp only [map_smul]
    exact tsum_const_smul'' γ
  have key : ∀ m : ℕ, ∀ z, (w z).osc ≤ c * (B * A * (C₀ * M)) ^ m * wsum 1 M Q z := by
    intro m
    induction m with
    | zero => simpa using hw
    | succ m ih =>
      intro z
      rw [e z]
      refine (osc_smul_le _ _).trans ?_
      rw [abs_of_nonneg h.nonneg]
      refine (mul_le_of_le_one_left (osc_nonneg _) h.le_one).trans ?_
      exact (h.step hQ (mul_nonneg hc (pow_nonneg hr m)) ih z).2.2.trans_eq (by ring)
  have key2 : ∀ m : ℕ, ‖w z‖ ≤ (B * A * (C₀ * M)) ^ m *
      (B * A * (C₀ * M) * c * wsum 0 M Q z) := fun m => by
    rw [e z, norm_smul, Real.norm_eq_abs, abs_of_nonneg h.nonneg]
    refine (mul_le_of_le_one_left (norm_nonneg _) h.le_one).trans ?_
    exact (h.step hQ (mul_nonneg hc (pow_nonneg hr m)) (key m) z).2.1.trans_eq (by ring)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr
    (h.small.trans_lt (by norm_num))).mul_const (B * A * (C₀ * M) * c * wsum 0 M Q z)
  rw [zero_mul] at hlim
  exact norm_le_zero_iff.1 (ge_of_tendsto' hlim key2)

/-- Uniqueness among the functions which satisfy the bound for some finite sum of sources. -/
theorem unique {w : (Fin 2 → ℤ) → LocalSpace ℓ} (hQ : Admissible M Q) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ z, (w z).osc ≤ c * wsum 1 M Q z)
    (he : ∀ z, HasSum (fun z' => R (z - z') (q z' + γ • D z' (w z'))) (w z)) (z : Fin 2 → ℤ) :
    w z = seriesSum γ R D q z := by
  have hB := h.B_nonneg
  have hM := h.M_pos
  have hS := hQ.add hq
  refine sub_eq_zero.1 (h.eq_zero (w := fun z => w z - seriesSum γ R D q z) hS
    (c := c + 2 * B) (by positivity) (fun z => ?_) (fun z => ?_) z)
  · have m1 := wsum_mono hQ hS hM (fun z => le_add_of_nonneg_right (norm_nonneg (q z))) 1 z
    have m2 := wsum_mono hq hS hM (fun z => le_add_of_nonneg_left (hQ.nonneg z)) 1 z
    calc _ ≤ (w z).osc + (seriesSum γ R D q z).osc := osc_sub_le _ _
      _ ≤ c * wsum 1 M Q z + 2 * B * wsum 1 M (fun z => ‖q z‖) z :=
          add_le_add (hw z) (h.sum_bounds hq z).2
      _ ≤ c * wsum 1 M (fun z => Q z + ‖q z‖) z +
          2 * B * wsum 1 M (fun z => Q z + ‖q z‖) z := by gcongr
      _ = _ := by ring
  · refine ((he z).sub (h.equation hq z)).congr_fun fun z' => ?_
    simp only [map_add, map_smul, map_sub, smul_sub]
    abel

/-- Uniqueness among the functions with a finite weighted sum of the norms. -/
theorem unique' {w : (Fin 2 → ℤ) → LocalSpace ℓ} (hw : Admissible M fun z => ‖w z‖)
    (he : ∀ z, HasSum (fun z' => R (z - z') (q z' + γ • D z' (w z'))) (w z)) (z : Fin 2 → ℤ) :
    w z = seriesSum γ R D q z := by
  have hQ : Admissible M fun z => ‖q z‖ + A * ‖w z‖ := hq.add (hw.const_mul h.A_nonneg)
  refine h.unique hq hQ h.B_nonneg (fun z => ?_) he z
  have hu : ∀ z, ‖q z + γ • D z (w z)‖ ≤ ‖q z‖ + A * ‖w z‖ := fun z => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.nonneg]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) h.le_one).trans
      ((D z).le_of_opNorm_le (h.op z).1 _))
  rw [← (he z).tsum_eq]
  exact (h.source hQ hu z).2.2

end Small

end PlanarDrift.FlowSeries
