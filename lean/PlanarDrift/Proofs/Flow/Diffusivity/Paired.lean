module

public import PlanarDrift.Proofs.Flow.Diffusivity.Reflect
public import PlanarDrift.Proofs.Flow.Diffusivity.Terms

/-! For `Flow.FourSecond.Stmt` (§7.6): the expectation of a chain with four corrections for
two independent copies of the drift. For the pairings `ABAB` and `ABBA` it vanishes unless the two
points of each letter are close, and for `AABB` it is a product of two expectations of pairs. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open PlanarDrift.FlowBonds (weight_le_one)

namespace PlanarDrift.FlowDiff

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}
  {G K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

/-- The expectation of a chain of four corrections for two independent copies of the drift. -/
@[expose] noncomputable def meanPaired (μ : Measure Drift) (D : Drift → Oper ℓ)
    (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (c : Fin 4 → Bool)
    (p : Fin 3 → Fin 2 → ℤ) : Oper ℓ :=
  ∫ b, ∫ b', chainAt (pairedAt μ D b b' c) (fun _ => Rm) (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂μ ∂μ

/-- The operator `𝔼[𝖣'_0 𝖱̄(-y) 𝖣'_y]`; its sum over `y` is `𝖬` of §7.6. -/
@[expose] noncomputable def pairOp (μ : Measure Drift) (D : Drift → Oper ℓ)
    (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (y : Fin 2 → ℤ) : Oper ℓ :=
  ∫ b, ((centredAt μ D b 0).comp (Rm (-y))).comp (centredAt μ D b y) ∂μ

theorem chain_three (E : Fin 4 → Oper ℓ) (β : Fin 3 → SourceSpace →L[ℝ] LocalSpace ℓ) :
    chain 3 E β = ((E 0).comp (β 0)).comp (((E 1).comp (β 1)).comp
      (((E 2).comp (β 2)).comp (E 3))) := rfl

omit [IsProbabilityMeasure μ] in
/-- The chain of `meanPaired`, written out. -/
theorem chainAt_paired (b b' : Drift) (c : Fin 4 → Bool) (p : Fin 3 → Fin 2 → ℤ) :
    chainAt (pairedAt μ D b b' c) (fun _ => Rm) (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) =
      ((centredAt μ D (if c 0 then b' else b) 0).comp (Rm (0 - p 0))).comp
        (((centredAt μ D (if c 1 then b' else b) (p 0)).comp (Rm (p 0 - p 1))).comp
          (((centredAt μ D (if c 2 then b' else b) (p 1)).comp (Rm (p 1 - p 2))).comp
            (centredAt μ D (if c 3 then b' else b) (p 2)))) := rfl

theorem integrable_paired (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T)
    (c : Fin 4 → Bool) (p : Fin 3 → Fin 2 → ℤ) :
    Integrable (fun q : Drift × Drift => chainAt (pairedAt μ D q.1 q.2 c) (fun _ => Rm)
      (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ)) (μ.prod μ) := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  exact integrable_of_oscBd (mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (bondProd_nonneg _ _ _ _))) (hc.measurable_paired _ _ _) fun q =>
      oscBd_chainAt h hA (fun j z => hc.pairedAt_oscBd c q j z) _

theorem meanPaired_eq_prod (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T)
    (c : Fin 4 → Bool) (p : Fin 3 → Fin 2 → ℤ) : meanPaired μ D Rm c p =
      ∫ q, chainAt (pairedAt μ D q.1 q.2 c) (fun _ => Rm) (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ)
        ∂(μ.prod μ) :=
  (integral_prod _ (integrable_paired hc h c p)).symm

theorem meanPaired_swap (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T)
    (c : Fin 4 → Bool) (p : Fin 3 → Fin 2 → ℤ) : meanPaired μ D Rm c p =
      ∫ b', ∫ b, chainAt (pairedAt μ D b b' c) (fun _ => Rm)
        (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂μ ∂μ :=
  integral_integral_swap (integrable_paired hc h c p)

theorem oscBd_meanPaired (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T)
    (c : Fin 4 → Bool) (p : Fin 3 → Fin 2 → ℤ) : OscBd (meanPaired μ D Rm c p)
      ((2 * A) ^ 4 * (G ^ 3 * bondProd (Bg.weight 1 (1 / 10) (K + ℓ))
        (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ))) := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  rw [meanPaired_eq_prod hc h]
  exact OscBd.integral (mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (bondProd_nonneg _ _ _ _))) (hc.measurable_paired _ _ _) fun q =>
      oscBd_chainAt h hA (fun j z => hc.pairedAt_oscBd c q j z) _

theorem integral_second_paired (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T)
    (c : Fin 4 → Bool) (p : Fin 3 → Fin 2 → ℤ) (w : Fin 2 → ℤ) :
    ∫ b, ∫ b', secondMoment K Rm T (chainAt (pairedAt μ D b b' c) (fun _ => Rm)
      (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ)) w ∂μ ∂μ =
        secondMoment K Rm T (meanPaired μ D Rm c p) w := by
  obtain ⟨Φ, hΦ⟩ := h.exists_second w
  have hi := integrable_paired hc h c p
  simp only [← hΦ]
  rw [meanPaired_eq_prod hc h, ← Φ.integral_comp_comm hi]
  exact (integral_prod _ (Φ.integrable_comp hi)).symm

theorem abs_paired_le (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T)
    (c : Fin 4 → Bool) (p : Fin 3 → Fin 2 → ℤ) :
    |secondMoment K Rm T (meanPaired μ D Rm c p) (p 2)| ≤ 9 * G ^ 2 * ((2 * A) ^ 4 * G ^ 3) *
      ((1 + ‖latticePoint (p 2)‖) * bondProd (Bg.weight 1 (1 / 10) (K + ℓ))
        (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ)) := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  refine (h.abs_second_le (mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (bondProd_nonneg _ _ _ _))) (oscBd_meanPaired hc h c p) _).trans (le_of_eq ?_)
  ring

theorem bondProd_three (w : (Fin 2 → ℤ) → ℝ) (p : Fin 3 → Fin 2 → ℤ) :
    bondProd w (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) =
      w (0 - p 0) * w (p 0 - p 1) * w (p 1 - p 2) := by
  rw [bondProd, Fin.prod_univ_three]
  rfl

theorem summable_paired (H : Flow.ClusterAll.Stmt) (hc : Cor μ ℓ A D) {T : Oper ℓ}
    (h : Level G K ℓ Rm T) (c : Fin 4 → Bool) : Summable fun p : Fin 3 → Fin 2 → ℤ =>
      secondMoment K Rm T (meanPaired μ D Rm c p) (p 2) := by
  obtain ⟨C, hC⟩ := H (1 / 10) (by norm_num)
  have hK := h.length
  have hℓ : 1 ≤ ℓ := by have := h.three_le; omega
  obtain ⟨h1, -⟩ := summable_of_ofReal (fun p => mul_nonneg (by positivity)
    (bondProd_nonneg 1 (1 / 10) (K + ℓ) _)) (by positivity) (hC 3 0 K ℓ hK hℓ).2
  exact .of_norm_bounded (h1.mul_left (9 * G ^ 2 * ((2 * A) ^ 4 * G ^ 3))) (abs_paired_le hc h c)

/-! ### Close pairs -/

/-- A pair at a distance inside a product of operators. -/
theorem integral_pair_mid (hc : Cor μ ℓ A D)
    (V : SourceSpace →L[ℝ] SourceSpace) (X : SourceSpace →L[ℝ] LocalSpace ℓ)
    (W : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) (x y : Fin 2 → ℤ) :
    ∫ b, (V.comp (((centredAt μ D b x).comp X).comp (centredAt μ D b y))).comp W ∂μ =
      (V.comp (∫ b, ((centredAt μ D b x).comp X).comp (centredAt μ D b y) ∂μ)).comp W := by
  have h1 := hc.integrable_pair X x y
  rw [integral_comp_left h1, integral_comp_right]
  exact (ContinuousLinearMap.compL ℝ (LocalSpace ℓ) SourceSpace SourceSpace V).integrable_comp h1

theorem integral_pair_mid_zero (hc : Cor μ ℓ A D) (V : SourceSpace →L[ℝ] SourceSpace)
    (X : SourceSpace →L[ℝ] LocalSpace ℓ) (W : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) {x y : Fin 2 → ℤ}
    (h : ¬‖y - x‖ ≤ ℓ) :
    ∫ b, (V.comp (((centredAt μ D b x).comp X).comp (centredAt μ D b y))).comp W ∂μ = 0 := by
  rw [integral_pair_mid hc, hc.integral_pair X h]
  simp

/-- `ABAB`: the expectation in the drift of the letter `A`. -/
theorem integral_first_third (hc : Cor μ ℓ A D) (b' d : Oper ℓ)
    (x y z : SourceSpace →L[ℝ] LocalSpace ℓ) {u v : Fin 2 → ℤ} (h : ¬‖v - u‖ ≤ ℓ) :
    ∫ b, ((centredAt μ D b u).comp x).comp ((b'.comp y).comp (((centredAt μ D b v).comp z).comp d))
      ∂μ = 0 := by
  rw [← integral_pair_mid_zero hc (.id ℝ _) (x.comp (b'.comp y)) (z.comp d) h]
  refine integral_congr_ae (.of_forall fun b => ?_)
  dsimp only
  generalize centredAt μ D b u = a
  generalize centredAt μ D b v = c
  rfl

theorem integral_second_fourth (hc : Cor μ ℓ A D) (a c : Oper ℓ)
    (x y z : SourceSpace →L[ℝ] LocalSpace ℓ) {u v : Fin 2 → ℤ} (h : ¬‖v - u‖ ≤ ℓ) :
    ∫ b, (a.comp x).comp (((centredAt μ D b u).comp y).comp ((c.comp z).comp (centredAt μ D b v)))
      ∂μ = 0 := by
  rw [← integral_pair_mid_zero hc (a.comp x) (y.comp (c.comp z)) (.id ℝ _) h]
  refine integral_congr_ae (.of_forall fun b => ?_)
  dsimp only
  generalize centredAt μ D b u = b'
  generalize centredAt μ D b v = d
  rfl

theorem integral_first_fourth (hc : Cor μ ℓ A D) (b' c : Oper ℓ)
    (x y z : SourceSpace →L[ℝ] LocalSpace ℓ) {u v : Fin 2 → ℤ} (h : ¬‖v - u‖ ≤ ℓ) :
    ∫ b, ((centredAt μ D b u).comp x).comp ((b'.comp y).comp ((c.comp z).comp (centredAt μ D b v)))
      ∂μ = 0 := by
  rw [← integral_pair_mid_zero hc (.id ℝ _) (x.comp ((b'.comp y).comp (c.comp z))) (.id ℝ _) h]
  refine integral_congr_ae (.of_forall fun b => ?_)
  dsimp only
  generalize centredAt μ D b u = a
  generalize centredAt μ D b v = d
  rfl

theorem integral_second_third (hc : Cor μ ℓ A D) (a d : Oper ℓ)
    (x y z : SourceSpace →L[ℝ] LocalSpace ℓ) {u v : Fin 2 → ℤ} (h : ¬‖v - u‖ ≤ ℓ) :
    ∫ b, (a.comp x).comp (((centredAt μ D b u).comp y).comp (((centredAt μ D b v).comp z).comp d))
      ∂μ = 0 := by
  rw [← integral_pair_mid_zero hc (a.comp x) y (z.comp d) h]
  refine integral_congr_ae (.of_forall fun b => ?_)
  dsimp only
  generalize centredAt μ D b u = b'
  generalize centredAt μ D b v = c
  rfl

/-- `ABAB`: the two points of each letter are close. -/
theorem meanPaired_abab (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T)
    {p : Fin 3 → Fin 2 → ℤ} (hp : ¬(‖p 1‖ ≤ ℓ ∧ ‖p 2 - p 0‖ ≤ ℓ)) :
    meanPaired μ D Rm ![false, true, false, true] p = 0 := by
  rw [not_and_or] at hp
  rcases hp with hp | hp
  · rw [meanPaired_swap hc h]
    simp only [chainAt_paired, Matrix.cons_val, Bool.false_eq_true, ite_true, ite_false]
    exact integral_eq_zero_of_ae (.of_forall fun b' =>
      integral_first_third hc _ _ _ _ _ (by simpa using hp))
  · rw [meanPaired]
    simp only [chainAt_paired, Matrix.cons_val, Bool.false_eq_true, ite_true, ite_false]
    exact integral_eq_zero_of_ae (.of_forall fun b => integral_second_fourth hc _ _ _ _ _ hp)

/-- `ABBA`: the two points of each letter are close. -/
theorem meanPaired_abba (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T)
    {p : Fin 3 → Fin 2 → ℤ} (hp : ¬(‖p 2‖ ≤ ℓ ∧ ‖p 1 - p 0‖ ≤ ℓ)) :
    meanPaired μ D Rm ![false, true, true, false] p = 0 := by
  rw [not_and_or] at hp
  rcases hp with hp | hp
  · rw [meanPaired_swap hc h]
    simp only [chainAt_paired, Matrix.cons_val, Bool.false_eq_true, ite_true, ite_false]
    exact integral_eq_zero_of_ae (.of_forall fun b' =>
      integral_first_fourth hc _ _ _ _ _ (by simpa using hp))
  · rw [meanPaired]
    simp only [chainAt_paired, Matrix.cons_val, Bool.false_eq_true, ite_true, ite_false]
    exact integral_eq_zero_of_ae (.of_forall fun b => integral_second_third hc _ _ _ _ _ hp)

/-- `AABB`: the product of the expectations of the two pairs. -/
theorem meanPaired_aabb (hc : Cor μ ℓ A D) (p : Fin 3 → Fin 2 → ℤ) :
    meanPaired μ D Rm ![false, false, true, true] p =
      ((pairOp μ D Rm (p 0)).comp (Rm (p 0 - p 1))).comp (pairOp μ D Rm (p 2 - p 1)) := by
  have h1 : ∫ b', ((centredAt μ D b' (p 1)).comp (Rm (p 1 - p 2))).comp (centredAt μ D b' (p 2))
      ∂μ = pairOp μ D Rm (p 2 - p 1) := by
    have h2 := hc.integral_pair_shift (Rm (p 1 - p 2)) 0 (p 2 - p 1) (p 1)
    rw [zero_add, sub_add_cancel] at h2
    rw [h2, pairOp, neg_sub]
  have h3 (b : Drift) : ∫ b', chainAt (pairedAt μ D b b' ![false, false, true, true])
      (fun _ => Rm) (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂μ =
      (((centredAt μ D b 0).comp (Rm (0 - p 0))).comp (centredAt μ D b (p 0))).comp
        ((Rm (p 0 - p 1)).comp (pairOp μ D Rm (p 2 - p 1))) := by
    have h4 := integral_pair_mid hc (((centredAt μ D b 0).comp (Rm (0 - p 0))).comp
      ((centredAt μ D b (p 0)).comp (Rm (p 0 - p 1)))) (Rm (p 1 - p 2)) (.id ℝ _) (p 1) (p 2)
    rw [h1] at h4
    exact (integral_congr_ae (.of_forall fun b' => rfl)).trans h4
  rw [meanPaired]
  simp only [h3]
  rw [← integral_comp_right (hc.integrable_pair _ _ _), pairOp, zero_sub]
  rfl

omit [IsProbabilityMeasure μ] in
theorem pairOp_eq_zero (hc : Cor μ ℓ A D) {y : Fin 2 → ℤ} (hy : ¬‖y‖ ≤ ℓ) :
    pairOp μ D Rm y = 0 := hc.integral_pair _ (by simpa using hy)

theorem oscBd_pairOp (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) (y : Fin 2 → ℤ) :
    OscBd (pairOp μ D Rm y) (G * (2 * A) ^ 2) := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  refine (OscBd.integral (N := 2 * A * G * (2 * A)) (by positivity) (hc.measurable_pair _ _ _)
    fun b => ?_).mono (le_of_eq (by ring))
  refine (hc.bound b 0).comp hA (by linarith) (fun u => ?_) (hc.bound b y)
  refine (h.bond.osc_le _ u).trans ?_
  gcongr
  exact mul_le_of_le_one_right (by linarith) (weight_le_one (a := 1) (by norm_num)
    (by linarith [h.length, h.one_le_side]) _)

end PlanarDrift.FlowDiff
