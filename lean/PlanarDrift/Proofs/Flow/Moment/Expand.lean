module

public import PlanarDrift.Proofs.Flow.Series.Fields
public import PlanarDrift.Proofs.Flow.Diffusivity.Chains
public import PlanarDrift.Proofs.Flow.Diffusivity.Weights

/-! For `Flow.Moment.Stmt` (§7.6), for one realization: the series around the mean resolvent
with the sources `(D z + T) X_z`. The part `T X_z` of the sources is absorbed by a correction of the
data, `X̂ = X + γ R T X`, and the terms which remain are sums over chains. -/

public section

namespace PlanarDrift.FlowMoment

open FlowSeries

variable {ℓ : ℝ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {D : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
  {X Y : (Fin 2 → ℤ) → LocalSpace ℓ} {γ B A M C₀ : ℝ}

/-- The sources `T X_z` change the data `X` to `Y = X + γ R T X`, up to a first term. -/
theorem seriesSum_resum (h : Small γ B A M C₀ R D)
    (h1 : Admissible M fun z => ‖D z (X z) + T (X z)‖) (h2 : Admissible M fun z => ‖T (X z)‖)
    (h3 : Admissible M fun z => ‖D z (Y z)‖)
    (hY : ∀ z, Y z = X z + γ • ∑' z', R (z - z') (T (X z'))) (z : Fin 2 → ℤ) :
    seriesSum γ R D (fun z => D z (X z) + T (X z)) z =
      ∑' z', R (z - z') (T (X z')) + seriesSum γ R D (fun z => D z (Y z)) z := by
  have hB := h.B_nonneg
  have hQ := h2.add h3
  symm
  refine h.unique (w := fun z => ∑' z', R (z - z') (T (X z')) +
    seriesSum γ R D (fun z => D z (Y z)) z) h1 hQ (c := 3 * B) (by positivity) (fun z => ?_)
    (fun z => ?_) z
  · have a1 := (h.source h2 (fun _ => le_rfl) z).2.2
    have a2 := (h.sum_bounds h3 z).2
    have m1 := wsum_mono h2 hQ h.M_pos (fun z => le_add_of_nonneg_right (norm_nonneg _)) 1 z
    have m2 := wsum_mono h3 hQ h.M_pos (fun z => le_add_of_nonneg_left (norm_nonneg _)) 1 z
    refine (FlowBonds.osc_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left m1 hB, mul_le_mul_of_nonneg_left m2 hB]
  · refine ((h.source h2 (fun _ => le_rfl) z).1.hasSum.add (h.equation h3 z)).congr_fun
      fun z' => ?_
    rw [← map_add]
    congr 1
    simp only [hY z', map_add, map_smul, smul_add]
    abel

/-- A chain and a translation: the first point `x` and the differences of the others. -/
def shiftE (m : ℕ) : (Fin 2 → ℤ) × (Fin m → Fin 2 → ℤ) ≃ (Fin (m + 1) → Fin 2 → ℤ) where
  toFun q j := (Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ) j + q.1
  invFun p := (p 0, fun j => p j.succ - p 0)
  left_inv q := by simp
  right_inv p := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

theorem shiftE_apply {m : ℕ} (q : (Fin 2 → ℤ) × (Fin m → Fin 2 → ℤ)) :
    shiftE m q = fun j => (Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ) j + q.1 := by
  rfl

theorem shiftE_zero {m : ℕ} (q : (Fin 2 → ℤ) × (Fin m → Fin 2 → ℤ)) : shiftE m q 0 = q.1 := by
  simp [shiftE_apply]

theorem bondProd_shiftE {m : ℕ} (w : (Fin 2 → ℤ) → ℝ) (q : (Fin 2 → ℤ) × (Fin m → Fin 2 → ℤ)) :
    bondProd w (shiftE m q) = bondProd w (Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ) := by
  simp only [bondProd, shiftE_apply, add_sub_add_right_eq_sub]

theorem one_add_lattice_le (x y : Fin 2 → ℤ) : 1 + ‖latticePoint (x + y)‖ ≤
    (1 + ‖latticePoint x‖) * (1 + ‖latticePoint y‖) := by
  rw [latticePoint_add]
  nlinarith [norm_add_le (latticePoint x) (latticePoint y), norm_nonneg (latticePoint x),
    norm_nonneg (latticePoint y),
    mul_nonneg (norm_nonneg (latticePoint x)) (norm_nonneg (latticePoint y))]

/-- The sum over the positions of a chain with the first point `0`, with a linear weight. -/
@[expose] def ChainSum (M : ℝ) : Prop := ∀ m : ℕ, Summable fun p : Fin m → Fin 2 → ℤ =>
  (1 + ‖latticePoint ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))‖) *
    bondProd (Bg.weight 1 (1 / 10) M) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)

theorem bondProd_nonneg {m : ℕ} (z : Fin (m + 1) → Fin 2 → ℤ) :
    0 ≤ bondProd (Bg.weight 1 (1 / 10) M) z :=
  Finset.prod_nonneg fun _ _ => weight_nonneg _ _ _ _

theorem summable_growth (hR : IsBond B (1 / 10) M R) (hB : 0 ≤ B) (hC : ConvConst C₀)
    (hM : 1 ≤ M) (z : Fin 2 → ℤ) :
    Summable fun x => ‖R (z - x)‖ * (1 + ‖latticePoint x‖) := by
  have hM0 : 0 < M := by linarith
  refine (((admissible_growth hC hM zero_le_one).summable_sub hM0 0 z).mul_left B).of_nonneg_of_le
    (fun _ => by positivity) fun x => ?_
  have h1 := (hR.norm_le (z - x)).trans (mul_le_mul_of_nonneg_left
    (weight_mono (κ' := 1 / 20) le_rfl (by norm_num) hM0 (z - x)) hB)
  calc _ ≤ B * Bg.weight 0 (1 / 20) M (z - x) * (1 + ‖latticePoint x‖) := by gcongr
    _ = _ := by ring

/-- The weights of all chains seen from a point. -/
theorem summable_shift (hR : IsBond B (1 / 10) M R) (hB : 0 ≤ B) (hC : ConvConst C₀)
    (hM : 1 ≤ M) (hW : ChainSum M) (m : ℕ) (z : Fin 2 → ℤ) :
    Summable fun q : (Fin 2 → ℤ) × (Fin m → Fin 2 → ℤ) =>
      ‖R (z - q.1)‖ * (1 + ‖latticePoint q.1‖) *
        ((1 + ‖latticePoint ((Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))‖) *
          bondProd (Bg.weight 1 (1 / 10) M) (Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ)) := by
  -- without the expected type: unifying it with the product `f x.1 * g x.2` is very slow
  have h := (summable_growth hR hB hC hM z).mul_of_nonneg (hW m) (fun _ => by positivity)
    fun _ => mul_nonneg (by positivity) (bondProd_nonneg _)
  exact h

theorem summable_point (hR : IsBond B (1 / 10) M R) (hB : 0 ≤ B) (hC : ConvConst C₀)
    (hM : 1 ≤ M) (hW : ChainSum M) (m : ℕ) (z : Fin 2 → ℤ) :
    Summable fun p : Fin (m + 1) → Fin 2 → ℤ => ‖R (z - p 0)‖ *
      ((1 + ‖latticePoint (p (Fin.last m))‖) * bondProd (Bg.weight 1 (1 / 10) M) p) := by
  rw [← (shiftE m).summable_iff]
  refine (summable_shift hR hB hC hM hW m z).of_nonneg_of_le (fun q => mul_nonneg (norm_nonneg _)
    (mul_nonneg (by positivity) (bondProd_nonneg _))) fun q => ?_
  have h1 := one_add_lattice_le ((Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) q.1
  have h2 := bondProd_nonneg (M := M) (Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ)
  simp only [Function.comp_apply, shiftE_zero, bondProd_shiftE]
  rw [shiftE_apply]
  calc _ ≤ ‖R (z - q.1)‖ * ((1 + ‖latticePoint ((Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ)
        (Fin.last m))‖) * (1 + ‖latticePoint q.1‖) *
        bondProd (Bg.weight 1 (1 / 10) M) (Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ)) := by gcongr
    _ = _ := by ring

theorem norm_chainAt_le (hR : IsBond B (1 / 10) M R) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hD : ∀ z, FlowDiff.OscBd (D z) A) {m : ℕ} (p : Fin (m + 1) → Fin 2 → ℤ) :
    ‖chainAt (fun _ => D) (fun _ => R) p‖ ≤
      A ^ (m + 1) * B ^ m * bondProd (Bg.weight 1 (1 / 10) M) p := by
  have h1 := bondProd_nonneg (M := M) p
  refine FlowDiff.OscBd.norm_le (by positivity) ((FlowDiff.oscBd_chain hA (fun j => hD (p j))
    (fun j => mul_nonneg hB (weight_nonneg 1 (1 / 10) M (p j.castSucc - p j.succ)))
    fun j u => hR.osc_le _ u).mono (le_of_eq ?_))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, bondProd]
  ring

/-- §7.5: the term number `m` of the series is the sum over the chains with `m+1` corrections. -/
theorem seriesTerm_eq_chains (h : Small γ B A M C₀ R D) (hW : ChainSum M) {c : ℝ}
    (hY : ∀ z, ‖Y z‖ ≤ c * (1 + ‖latticePoint z‖)) (m : ℕ) (z : Fin 2 → ℤ) :
    Summable (fun p : Fin (m + 1) → Fin 2 → ℤ =>
      R (z - p 0) (chainAt (fun _ => D) (fun _ => R) p (Y (p (Fin.last m))))) ∧
    seriesTerm γ R D (fun z => D z (Y z)) m z = γ ^ m • ∑' p : Fin (m + 1) → Fin 2 → ℤ,
      R (z - p 0) (chainAt (fun _ => D) (fun _ => R) p (Y (p (Fin.last m)))) := by
  have hA := h.A_nonneg
  have hB := h.B_nonneg
  have key : ∀ (m : ℕ) (z : Fin 2 → ℤ), Summable (fun p : Fin (m + 1) → Fin 2 → ℤ =>
      R (z - p 0) (chainAt (fun _ => D) (fun _ => R) p (Y (p (Fin.last m))))) := fun m z => by
    refine .of_norm_bounded ((summable_point h.bond hB h.conv h.one_le hW m z).mul_left
      (A ^ (m + 1) * B ^ m * c)) fun p => ?_
    have h1 := norm_chainAt_le h.bond hB hA
      (fun z => FlowDiff.OscBd.of_norm (h.op z).1 (h.op z).2) p
    have h2 := bondProd_nonneg (M := M) p
    calc _ ≤ ‖R (z - p 0)‖ * (A ^ (m + 1) * B ^ m * bondProd (Bg.weight 1 (1 / 10) M) p *
          (c * (1 + ‖latticePoint (p (Fin.last m))‖))) := by
          refine ((R (z - p 0)).le_opNorm _).trans ?_
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hY _)
      _ = _ := by ring
  refine ⟨key m z, ?_⟩
  induction m generalizing z with
  | zero =>
    rw [pow_zero, one_smul, ← (Equiv.funUnique (Fin 1) (Fin 2 → ℤ)).symm.tsum_eq]
    rfl
  | succ m ih =>
    have h1 := ((FlowDiff.consE (Fin 2 → ℤ) (m + 1)).summable_iff.2 (key (m + 1) z))
    rw [← (FlowDiff.consE (Fin 2 → ℤ) (m + 1)).tsum_eq, seriesTerm, pow_succ', mul_smul]
    congr 1
    refine Eq.trans ?_ (congrArg (γ ^ m • ·) (h1.tsum_prod' fun z' => h1.prod_factor z').symm)
    rw [← tsum_const_smul'']
    refine tsum_congr fun z' => ?_
    rw [ih z', map_smul, map_smul]
    congr 1
    exact ((R (z - z')).comp (D z')).map_tsum (key m z')

end PlanarDrift.FlowMoment
