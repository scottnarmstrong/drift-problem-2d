module

public import PlanarDrift.Proofs.Flow.CouplingA.FourDifference
public import PlanarDrift.Proofs.Flow.CouplingB.Osc

/-! Two corrections which are neighbours in a chain and have the same letter (§7.5): the
operator `𝖬 = ∑_y 𝔼[𝖣'_0 𝖱̄(y) 𝖣'_{-y}]`, and the expectations for the pairings `A|ABB`, `A|BBA`,
`ABB|A` and `AAB|B` in terms of it. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open PlanarDrift.CouplingB (norm_le_osc)
open PlanarDrift.FlowBonds (osc_le_norm)

namespace PlanarDrift.FlowCoup

variable {ℓ : ℕ} {A : ℝ} {D : Drift → Op ℓ} {μ : Measure Drift}

/-- The expectation of the product of two corrections at `w` and `w'`. -/
noncomputable def twoE (μ : Measure Drift) (D : Drift → Op ℓ) (Φ : SourceSpace →L[ℝ] ℝ)
    (x : LocalSpace ℓ) (Φ' : SourceSpace →L[ℝ] ℝ) (x' : LocalSpace ℓ) (w w' : Fin 2 → ℤ) : ℝ :=
  ∫ b, Φ (centredAt μ D b w x) * Φ' (centredAt μ D b w' x') ∂μ

/-- The operator of two neighbours with the difference `y` of their points. -/
noncomputable def pairOp (μ : Measure Drift) (D : Drift → Op ℓ) (R : Bond ℓ) (y : Fin 2 → ℤ) :
    Op ℓ :=
  ∫ b, ((centredAt μ D b 0).comp (R y)).comp (centredAt μ D b (-y)) ∂μ

variable [IsProbabilityMeasure μ]

/-! ### Two corrections -/

omit [IsProbabilityMeasure μ] in
theorem twoE_comm (Φ : SourceSpace →L[ℝ] ℝ) (x : LocalSpace ℓ) (Φ' : SourceSpace →L[ℝ] ℝ)
    (x' : LocalSpace ℓ) (w w' : Fin 2 → ℤ) :
    twoE μ D Φ x Φ' x' w w' = twoE μ D Φ' x' Φ x w' w := by
  unfold twoE
  simp only [mul_comm]

omit [IsProbabilityMeasure μ] in
theorem centred_meas (hc : IsCor μ ℓ A D) (z : Fin 2 → ℤ) (Φ : SourceSpace →L[ℝ] ℝ)
    (x : LocalSpace ℓ) : StronglyMeasurable fun b => Φ (centredAt μ D b z x) :=
  Φ.continuous.comp_stronglyMeasurable (apply_stronglyMeasurable (hc.meas z) x)

omit [IsProbabilityMeasure μ] in
theorem centred_bound (hc : IsCor μ ℓ A D) (b : Drift) (z : Fin 2 → ℤ) (Φ : SourceSpace →L[ℝ] ℝ)
    (x : LocalSpace ℓ) : ‖Φ (centredAt μ D b z x)‖ ≤ ‖Φ‖ * (2 * A * ‖x‖) :=
  (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hc.bound b z).1 (norm_nonneg _))) (norm_nonneg _))

theorem integrable_centred (hc : IsCor μ ℓ A D) (z : Fin 2 → ℤ) :
    Integrable (fun b => centredAt μ D b z) μ :=
  Integrable.of_bound (hc.meas z).aestronglyMeasurable _ (.of_forall fun b => (hc.bound b z).1)

omit [IsProbabilityMeasure μ] in
theorem integral_shift (hc : IsCor μ ℓ A D) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Drift → E} (hF : StronglyMeasurable F) (z : Fin 2 → ℤ) :
    ∫ b, F b ∂μ = ∫ b, F (Drift.shift (latticePoint z) b) ∂μ := by
  have h := integral_map (μ := μ) (Drift.continuous_shift (latticePoint z)).measurable.aemeasurable
    (f := F) hF.aestronglyMeasurable
  rwa [(hc.shift z).1] at h

omit [IsProbabilityMeasure μ] in
theorem twoE_shift (hc : IsCor μ ℓ A D) (Φ : SourceSpace →L[ℝ] ℝ) (x : LocalSpace ℓ)
    (Φ' : SourceSpace →L[ℝ] ℝ) (x' : LocalSpace ℓ) (w w' : Fin 2 → ℤ) :
    twoE μ D Φ x Φ' x' w w' = twoE μ D Φ x Φ' x' 0 (w' - w) := by
  have h2 := (hc.shift w).2
  unfold twoE
  have h3 := integral_shift hc (F := fun b => Φ (centredAt μ D b 0 x) *
    Φ' (centredAt μ D b (w' - w) x')) ((centred_meas hc _ Φ x).mul (centred_meas hc _ Φ' x')) w
  rw [h3]
  refine integral_congr_ae ?_
  filter_upwards [h2] with b hb
  rw [hb, hb, zero_add, sub_add_cancel]

/-- `twoE` as a covariance of two chains with one correction. -/
theorem covQ_eq_twoE (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) (R : Bond ℓ)
    (Φ : SourceSpace →L[ℝ] ℝ) (x : LocalSpace ℓ) (Φ' : SourceSpace →L[ℝ] ℝ) (x' : LocalSpace ℓ)
    (p : Pos 0 0) : covQ μ D ⟨Φ, fun _ => R, x, Φ', fun _ => R, x'⟩ p =
      twoE μ D Φ x Φ' x' 0 (p.2 0) := by
  have m1 := chain_memLp (m := 0) H hc Φ (fun _ => R) p.fst x 2
  have m2 := chain_memLp (m := 0) H hc Φ' (fun _ => R) p.2 x' 2
  have h3 := covariance_eq_sub m1 m2
  have h4 : ∫ b, Φ (chainAt (fun _ => centredAt μ D b) (fun _ : Fin 0 => R) p.fst x) ∂μ = 0 := by
    have h2 := ContinuousLinearMap.integral_comp_comm
      (Φ.comp (ContinuousLinearMap.apply ℝ SourceSpace x)) (integrable_centred hc 0)
    rw [hc.mean 0, map_zero] at h2
    exact h2
  rw [h4, zero_mul, sub_zero] at h3
  exact h3

theorem tsum_twoE (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) (R : Bond ℓ)
    (Φ : SourceSpace →L[ℝ] ℝ) (x : LocalSpace ℓ) (Φ' : SourceSpace →L[ℝ] ℝ) (x' : LocalSpace ℓ) :
    ∑' w, twoE μ D Φ x Φ' x' 0 w =
      ∑' p, covQ μ D (m := 0) (m' := 0) ⟨Φ, fun _ => R, x, Φ', fun _ => R, x'⟩ p := by
  let f : Pos 0 0 ≃ (Fin 2 → ℤ) := (Equiv.uniqueProd _ _).trans (Equiv.funUnique (Fin 1) _)
  rw [← f.tsum_eq]
  exact tsum_congr fun p => (covQ_eq_twoE H hc R Φ x Φ' x' p).symm

/-- `twoE` is a bounded functional of its second datum. -/
theorem exists_twoE_datum (hc : IsCor μ ℓ A D) (Φ : SourceSpace →L[ℝ] ℝ) (x : LocalSpace ℓ)
    (Φ' : SourceSpace →L[ℝ] ℝ) (w : Fin 2 → ℤ) :
    ∃ B : LocalSpace ℓ →L[ℝ] ℝ, ∀ X, twoE μ D Φ x Φ' X 0 w = B X := by
  have h1 : Integrable (fun b => Φ (centredAt μ D b 0 x) • centredAt μ D b w) μ :=
    Integrable.of_bound ((centred_meas hc 0 Φ x).smul (hc.meas w)).aestronglyMeasurable
      (‖Φ‖ * (2 * A * ‖x‖) * (2 * A)) (.of_forall fun b => by
        have := hc.nonneg
        rw [norm_smul]
        exact mul_le_mul (centred_bound hc b 0 Φ x) (hc.bound b w).1 (norm_nonneg _)
          (by positivity))
  refine ⟨Φ'.comp (∫ b, Φ (centredAt μ D b 0 x) • centredAt μ D b w ∂μ), fun X => ?_⟩
  have h2 := ContinuousLinearMap.integral_comp_comm
    (Φ'.comp (ContinuousLinearMap.apply ℝ SourceSpace X)) h1
  refine Eq.trans ?_ h2
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp

/-- `twoE` is given by a source, as a function of its second functional. -/
theorem exists_twoE_source (hc : IsCor μ ℓ A D) (Φ : SourceSpace →L[ℝ] ℝ) (x : LocalSpace ℓ)
    (x' : LocalSpace ℓ) (w : Fin 2 → ℤ) :
    ∃ v : SourceSpace, ∀ Φ', twoE μ D Φ x Φ' x' 0 w = Φ' v := by
  have h1 : Integrable (fun b => Φ (centredAt μ D b 0 x) • centredAt μ D b w x') μ :=
    Integrable.of_bound ((centred_meas hc 0 Φ x).smul
      (apply_stronglyMeasurable (hc.meas w) x')).aestronglyMeasurable
      (‖Φ‖ * (2 * A * ‖x‖) * (2 * A * ‖x'‖)) (.of_forall fun b => by
        have := hc.nonneg
        rw [norm_smul]
        exact mul_le_mul (centred_bound hc b 0 Φ x) ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hc.bound b w).1 (norm_nonneg _))) (norm_nonneg _)
          (by positivity))
  refine ⟨∫ b, Φ (centredAt μ D b 0 x) • centredAt μ D b w x' ∂μ, fun Φ' => ?_⟩
  rw [← ContinuousLinearMap.integral_comp_comm Φ' h1]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp

/-! ### The operator of a pair of neighbours -/

/-- The operator in `pairOp`, for one drift, at two points. -/
noncomputable def pairAt (μ : Measure Drift) (D : Drift → Op ℓ) (R : Bond ℓ) (z z' : Fin 2 → ℤ)
    (b : Drift) : Op ℓ :=
  ((centredAt μ D b z).comp (R (z - z'))).comp (centredAt μ D b z')

omit [IsProbabilityMeasure μ] in
theorem pairAt_meas (hc : IsCor μ ℓ A D) (R : Bond ℓ) (z z' : Fin 2 → ℤ) :
    StronglyMeasurable (pairAt μ D R z z') := by
  have h2 : Continuous fun q : Op ℓ × Op ℓ => (q.1.comp (R (z - z'))).comp q.2 :=
    (continuous_fst.clm_comp continuous_const).clm_comp continuous_snd
  exact h2.comp_stronglyMeasurable ((hc.meas z).prodMk (hc.meas z'))

omit [IsProbabilityMeasure μ] in
theorem norm_pairAt_apply_le (hc : IsCor μ ℓ A D) (R : Bond ℓ) (z z' : Fin 2 → ℤ) (b : Drift)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ u, (R (z - z') u).osc ≤ B * ‖u‖) (x : LocalSpace ℓ) :
    ‖pairAt μ D R z z' b x‖ ≤ (2 * A) ^ 2 * B * x.osc := by
  have hA := hc.nonneg
  have h1 := norm_le_osc (hc.bound b z).2 (hc.bound b z).1
    (R (z - z') (centredAt μ D b z' x))
  have h2 := norm_le_osc (hc.bound b z').2 (hc.bound b z').1 x
  calc ‖pairAt μ D R z z' b x‖ ≤ 2 * A * (R (z - z') (centredAt μ D b z' x)).osc := h1
    _ ≤ 2 * A * (B * (2 * A * x.osc)) := by
        gcongr
        exact (h _).trans (by gcongr)
    _ = _ := by ring

theorem integrable_pairAt (hc : IsCor μ ℓ A D) (R : Bond ℓ) (z z' : Fin 2 → ℤ) :
    Integrable (pairAt μ D R z z') μ := by
  have hA := hc.nonneg
  refine Integrable.of_bound (pairAt_meas hc R z z').aestronglyMeasurable
    ((2 * A) ^ 2 * ‖R (z - z')‖) (.of_forall fun b => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine (norm_pairAt_apply_le hc R z z' b (norm_nonneg _)
    (fun u => (osc_le_norm _).trans (ContinuousLinearMap.le_opNorm _ _)) x).trans ?_
  gcongr
  exact osc_le_norm x

omit [IsProbabilityMeasure μ] in
theorem integral_pairAt (hc : IsCor μ ℓ A D) (R : Bond ℓ) (z z' : Fin 2 → ℤ) :
    ∫ b, pairAt μ D R z z' b ∂μ = pairOp μ D R (z - z') := by
  have h2 := (hc.shift z).2
  have h3 : pairOp μ D R (z - z') = ∫ b, pairAt μ D R 0 (z' - z) b ∂μ := by
    unfold pairOp pairAt
    simp only [neg_sub, zero_sub]
  rw [h3]
  conv_rhs => rw [integral_shift hc (pairAt_meas hc R _ _) z]
  refine integral_congr_ae ?_
  filter_upwards [h2] with b hb
  simp only [pairAt, hb, zero_add, sub_add_cancel, zero_sub, neg_sub]

theorem pairOp_eq_zero {Q : ℝ} (HI : Flow.Isolated.Stmt) (hc : IsCor μ ℓ A D) (hμ : IsDriftLaw μ Q)
    (hℓ : 1 ≤ ℓ) (hD : IsCorrection ℓ A D) (R : Bond ℓ) {y : Fin 2 → ℤ} (hy : (ℓ : ℝ) < ‖y‖) :
    pairOp μ D R y = 0 := by
  have h1 := (HI μ Q hμ ℓ A D hℓ hD 1 0 (fun _ => R) (fun j => j.elim0) 0 0 0 0
    (Fin.cons 0 fun _ => -y) fun _ => 0).2.1 fun h => by
      obtain ⟨j, hj, h⟩ := h 0
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      have h2 : ‖(0 : Fin 2 → ℤ) - -y‖ ≤ ℓ := h
      rw [zero_sub, neg_neg] at h2
      linarith
  have h2 := integral_pairAt hc R 0 (-y)
  rw [zero_sub, neg_neg] at h2
  exact h2.symm.trans h1

theorem norm_pairOp_apply_le (hc : IsCor μ ℓ A D) (R : Bond ℓ) (y : Fin 2 → ℤ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ u, (R y u).osc ≤ B * ‖u‖) (x : LocalSpace ℓ) :
    ‖pairOp μ D R y x‖ ≤ (2 * A) ^ 2 * B * x.osc := by
  have h1 := integral_pairAt hc R 0 (-y)
  rw [zero_sub, neg_neg] at h1
  have h2 := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.apply ℝ SourceSpace x)
    (integrable_pairAt hc R 0 (-y))
  rw [h1] at h2
  change _ = pairOp μ D R y x at h2
  rw [← h2]
  have h3 := norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun b =>
    norm_pairAt_apply_le hc R 0 (-y) b hB (by simpa using h) x)
  simpa using h3

theorem pairOp_sub (hc : IsCor μ ℓ A D) (R R' : Bond ℓ) (y : Fin 2 → ℤ) :
    pairOp μ D (R - R') y = pairOp μ D R y - pairOp μ D R' y := by
  have h (S : Bond ℓ) : pairOp μ D S y = ∫ b, pairAt μ D S 0 (-y) b ∂μ := by
    rw [integral_pairAt hc, zero_sub, neg_neg]
  rw [h, h, h, ← integral_sub (integrable_pairAt hc _ _ _) (integrable_pairAt hc _ _ _)]
  refine integral_congr_ae (.of_forall fun b => ?_)
  ext1 x
  simp [pairAt]

/-- `𝖬`, the sum of the operators of a pair over the points `y ∈ t`. -/
noncomputable def sumOp (μ : Measure Drift) (D : Drift → Op ℓ) (t : Finset (Fin 2 → ℤ))
    (R : Bond ℓ) : Op ℓ :=
  ∑ y ∈ t, pairOp μ D R y

theorem norm_sumOp_apply_le (hc : IsCor μ ℓ A D) {t : Finset (Fin 2 → ℤ)}
    (ht : ∀ y, y ∈ t ↔ ‖y‖ ≤ ℓ) (hcard : t.card = (2 * ℓ + 1) ^ 2) (hℓ : 1 ≤ ℓ) (R : Bond ℓ)
    {B : ℝ} (hB : 0 ≤ B) (h : Short R B) (x : LocalSpace ℓ) :
    ‖sumOp μ D t R x‖ ≤ (3 * ℓ) ^ 2 * ((2 * A) ^ 2 * B) * x.osc := by
  have hA := hc.nonneg
  have h0 := osc_nonneg x
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [sumOp, sum_apply]
  refine (norm_sum_le_of_le t (f := fun y => pairOp μ D R y x) fun y hy =>
    norm_pairOp_apply_le hc R y hB (fun u => h y u (by linarith [(ht y).1 hy])) x).trans ?_
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  calc (2 * (ℓ : ℝ) + 1) ^ 2 * ((2 * A) ^ 2 * B * x.osc)
      ≤ (3 * ℓ) ^ 2 * ((2 * A) ^ 2 * B * x.osc) := by gcongr; linarith
    _ = _ := by ring

/-! ### The four pairings -/

variable {Ψ : SourceSpace →L[ℝ] ℝ} {R : Bond ℓ} {x : LocalSpace ℓ}

private theorem inner_integral (hc : IsCor μ ℓ A D) (F : Op ℓ →L[ℝ] ℝ) (z z' : Fin 2 → ℤ) :
    ∫ b, F (pairAt μ D R z z' b) ∂μ = F (pairOp μ D R (z - z')) := by
  rw [ContinuousLinearMap.integral_comp_comm F (integrable_pairAt hc R z z'), integral_pairAt hc]

/-- `A|ABB`. -/
theorem pairQ_AABB (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) (p : Pos 0 2) :
    pairQ μ D (Sum.elim (fun _ => false) ![false, true, true]) (cfg 0 2 Ψ R x) p =
      twoE μ D Ψ x Ψ (R (p.2 0 - p.2 1) (pairOp μ D R (p.2 1 - p.2 2) x)) 0 (p.2 0) := by
  rw [pairQ, pairE_eq H hc]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact inner_integral hc ((Ψ (centredAt μ D b 0 x)) • (Ψ.comp ((centredAt μ D b (p.2 0)).comp
    (R (p.2 0 - p.2 1)))).comp (ContinuousLinearMap.apply ℝ SourceSpace x)) (p.2 1) (p.2 2)

/-- `A|BBA`. -/
theorem pairQ_ABBA (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) (p : Pos 0 2) :
    pairQ μ D (Sum.elim (fun _ => false) ![true, true, false]) (cfg 0 2 Ψ R x) p =
      twoE μ D Ψ x ((Ψ.comp (pairOp μ D R (p.2 0 - p.2 1))).comp (R (p.2 1 - p.2 2))) x 0
        (p.2 2) := by
  rw [pairQ, pairE_eq H hc]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact inner_integral hc ((Ψ (centredAt μ D b 0 x)) • Ψ.comp
    (ContinuousLinearMap.apply ℝ SourceSpace (R (p.2 1 - p.2 2) (centredAt μ D b (p.2 2) x))))
      (p.2 0) (p.2 1)

/-- `ABB|A`. -/
theorem pairQ_ABB_A (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) (p : Pos 2 0) :
    pairQ μ D (Sum.elim ![false, true, true] fun _ => false) (cfg 2 0 Ψ R x) p =
      twoE μ D Ψ x Ψ (R (0 - p.1 0) (pairOp μ D R (p.1 0 - p.1 1) x)) 0 (0 - p.2 0) := by
  rw [pairQ, pairE_eq H hc, ← twoE_shift hc, twoE_comm]
  refine integral_congr_ae (.of_forall fun b => ?_)
  refine Eq.trans ?_ (inner_integral hc ((Ψ (centredAt μ D b (p.2 0) x)) •
    (Ψ.comp ((centredAt μ D b 0).comp (R (0 - p.1 0)))).comp
      (ContinuousLinearMap.apply ℝ SourceSpace x)) (p.1 0) (p.1 1) |>.trans (mul_comm _ _))
  exact integral_congr_ae (.of_forall fun b' => mul_comm _ _)

/-- `AAB|B`. -/
theorem pairQ_AAB_B (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) (p : Pos 2 0) :
    pairQ μ D (Sum.elim ![false, false, true] fun _ => true) (cfg 2 0 Ψ R x) p =
      twoE μ D Ψ x ((Ψ.comp (pairOp μ D R (0 - p.1 0))).comp (R (p.1 0 - p.1 1))) x 0
        (p.1 1 - p.2 0) := by
  rw [pairQ, pairE, integral_prod_symm _ (integrable_val H hc), ← twoE_shift hc]
  refine integral_congr_ae (.of_forall fun b => ?_)
  refine Eq.trans ?_ (inner_integral hc ((Ψ (centredAt μ D b (p.2 0) x)) • Ψ.comp
    (ContinuousLinearMap.apply ℝ SourceSpace (R (p.1 0 - p.1 1) (centredAt μ D b (p.1 1) x))))
      0 (p.1 0))
  exact integral_congr_ae (.of_forall fun b' => mul_comm _ _)

end PlanarDrift.FlowCoup
