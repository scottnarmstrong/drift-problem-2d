module

public import PlanarDrift.Proofs.Flow.Unfold.Positions
public import PlanarDrift.Proofs.Flow.Series.Fields

/-! For `Flow.Unfold.Stmt`, §7.6: the series `𝖱̄ (γ 𝖣' 𝖱̄)^m 𝖣' x` as a sum over chains, and
`𝖱̃ (𝖣' x₁ + 𝖣̄ x₁) = 𝖱̄ 𝖣̄ x₁ + 𝖱̃ 𝖣' x̂₁` for the series around the mean resolvent. No
probability. -/

public section

open Set

namespace PlanarDrift.FlowUnfold

open FlowCoup FlowSeries

variable {ℓ : ℕ} {γ B A M C₀ q : ℝ} {R : Bond ℓ} {D : Pt → Op ℓ}

/-- The weight of a chain. -/
theorem norm_chainAt_le (H : Flow.ChainBound.Stmt) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hR : IsBond B (1 / 10) M R) (hD : ∀ z, ‖D z‖ ≤ A ∧ D z (LocalSpace.one ℓ) = 0) {m : ℕ}
    (z : Fin (m + 1) → Pt) (x : LocalSpace ℓ) :
    ‖chainAt (fun _ => D) (fun _ => R) z x‖ ≤
      A ^ (m + 1) * B ^ m * bondProd (Bg.weight 1 (1 / 10) M) z * x.osc := by
  refine (H ℓ m A (fun _ => D) (fun _ => R) (fun _ y => B * Bg.weight 1 (1 / 10) M y) hA
    (fun _ => hD) (fun _ y => mul_nonneg hB (FlowCoup.weight_nonneg _ _ _ y))
    (fun _ => hR.osc_le) z x).trans_eq ?_
  rw [prod_bond]
  ring

theorem summable_weight (hM : 1 ≤ M) (z : Pt) :
    Summable fun y => Bg.weight 0 (1 / 10) M (z - y) := by
  obtain ⟨C, hC⟩ := Bg.LatticeSum.proof (1 / 10) (by norm_num)
  exact (Equiv.subLeft z).summable_iff (f := fun u => Bg.weight 0 (1 / 10) M u) |>.2
    (hC M 0 hM).1

theorem admissible_apply (h : Small γ B A M C₀ R D) (x : LocalSpace ℓ) :
    Admissible M fun z => ‖D z x‖ :=
  (admissible_const h.conv h.one_le (mul_nonneg h.A_nonneg (norm_nonneg x))).of_le
    (fun _ => norm_nonneg _) (c := 1) fun z => by
      rw [one_mul]; exact (D z).le_of_opNorm_le (h.op z).1 x

section

variable (H : Flow.ChainBound.Stmt) (h : Small γ B A M C₀ R D)
  (hS : SumBound ℓ (Bg.weight 1 (1 / 10) M) q) (hq : 0 ≤ q) (hs : A * B * q ≤ 1 / 2)
include H h hS hq hs

/-- The sum over all chains converges. -/
theorem summable_chain_terms (x : LocalSpace ℓ) (z : Pt) : Summable fun a : Chains =>
    γ ^ a.1 • R (z - a.2 0) (chainAt (fun _ => D) (fun _ => R) a.2 x) := by
  have hB := h.B_nonneg
  have h1 := (summable_chains hS hq h.A_nonneg hB hs
    (φ := fun y => B * Bg.weight 0 (1 / 10) M (z - y))
    (fun y => mul_nonneg hB (FlowCoup.weight_nonneg _ _ _ _))
    ((summable_weight h.one_le z).mul_left B)).mul_right x.osc
  refine Summable.of_norm_bounded h1 fun a => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h.nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h.nonneg h.le_one)).trans ?_
  refine ((R (z - a.2 0)).le_of_opNorm_le (h.bond.norm_le _) _).trans ?_
  exact (mul_le_mul_of_nonneg_left (norm_chainAt_le H h.A_nonneg hB h.bond h.op a.2 x)
    (mul_nonneg hB (FlowCoup.weight_nonneg _ _ _ _))).trans_eq (by ring)

/-- One term of the series as a sum over chains. -/
theorem hasSum_seriesTerm (x : LocalSpace ℓ) (m : ℕ) (z : Pt) :
    HasSum (fun y : Fin (m + 1) → Pt =>
        γ ^ m • R (z - y 0) (chainAt (fun _ => D) (fun _ => R) y x))
      (seriesTerm γ R D (fun z' => D z' x) m z) := by
  have hq' := admissible_apply h x
  induction m generalizing z with
  | zero =>
    refine (Equiv.funUnique (Fin 1) Pt).symm.hasSum_iff.1 ?_
    refine (h.source hq' (fun z => le_rfl) z).1.hasSum.congr_fun fun y => ?_
    simp [chainAt, chain]
  | succ m ih =>
    have h1 : Summable fun y : Fin (m + 1 + 1) → Pt =>
        γ ^ (m + 1) • R (z - y 0) (chainAt (fun _ => D) (fun _ => R) y x) :=
      (summable_chain_terms H h hS hq hs x z).sigma_factor (m + 1)
    have h2 := (Fin.consEquiv fun _ : Fin (m + 1 + 1) => Pt).hasSum_iff.2 h1.hasSum
    have h3 := h2.prod_fiberwise (g := fun z' => γ • R (z - z')
      (D z' (seriesTerm γ R D (fun z' => D z' x) m z'))) fun z' => by
        have h4 := ((ih z').mapL ((R (z - z')).comp (D z'))).const_smul γ
        refine h4.congr_fun fun y => ?_
        simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.cons_zero, chainAt, chain,
          ContinuousLinearMap.comp_apply, map_smul, smul_smul, pow_succ']
        rfl
    have h5 := (h.summable_inner hq' m z).hasSum.const_smul γ
    rw [seriesTerm, h5.unique h3]
    exact h1.hasSum

/-- The series as a sum over all chains. -/
theorem hasSum_seriesSum (x : LocalSpace ℓ) (z : Pt) : HasSum (fun a : Chains =>
      γ ^ a.1 • R (z - a.2 0) (chainAt (fun _ => D) (fun _ => R) a.2 x))
    (seriesSum γ R D (fun z' => D z' x) z) :=
  HasSum.sigma_of_hasSum
    (h.summable_term (admissible_apply h x) z).hasSum
    (fun m => hasSum_seriesTerm H h hS hq hs x m z) (summable_chain_terms H h hS hq hs x z)

end

/-- A constant source changes the datum of the other sources. -/
theorem seriesSum_add_const (h : Small γ B A M C₀ R D) (x : LocalSpace ℓ) (t : SourceSpace)
    (z : Pt) : seriesSum γ R D (fun z' => D z' x + t) z =
      ∑' y, R y t + seriesSum γ R D (fun z' => D z' (x + γ • ∑' y, R y t)) z := by
  have hA := h.A_nonneg
  have hB := h.B_nonneg
  have adm {E : Type} [NormedAddCommGroup E] {u : Pt → E} {c : ℝ} (hc : 0 ≤ c)
      (hu : ∀ z, ‖u z‖ ≤ c) :
      Admissible M fun z => ‖u z‖ :=
    (admissible_const h.conv h.one_le hc).of_le (fun _ => norm_nonneg _) (c := 1) fun z => by
      rw [one_mul]; exact hu z
  have bD (y : LocalSpace ℓ) (z : Pt) : ‖D z y‖ ≤ A * ‖y‖ := (D z).le_of_opNorm_le (h.op z).1 y
  have a0 := adm (norm_nonneg t) fun _ => le_rfl
  have a1 := adm (u := fun z' => D z' x + t) (c := A * ‖x‖ + ‖t‖) (by positivity)
    fun z => (norm_add_le _ _).trans (by linarith [bD x z])
  set c₀ := ∑' y, R y t with hc₀
  set y := x + γ • c₀ with hy
  have hc : 0 ≤ A * ‖y‖ := by positivity
  have a2 := adm (u := fun z' => D z' y) hc (bD y)
  have s0 (z : Pt) : HasSum (fun z' => R (z - z') t) c₀ := by
    have h1 := (h.source a0 (fun _ => le_rfl) z).1
    have h2 := (Equiv.subLeft z).tsum_eq fun y => R y t
    simp only [Equiv.subLeft_apply] at h2
    rw [hc₀, ← h2]
    exact h1.hasSum
  symm
  refine h.unique' a1 (w := fun z => c₀ + seriesSum γ R D (fun z' => D z' y) z)
    (adm (u := fun z => c₀ + seriesSum γ R D (fun z' => D z' y) z)
      (c := ‖c₀‖ + 2 * B * (C₀ * M ^ 2 * (A * ‖y‖)))
      ?_ fun z => ?_) (fun z => ?_) z
  · have := h.conv.one_le
    positivity
  · refine (norm_add_le _ _).trans (add_le_add le_rfl ((h.sum_bounds a2 z).1.trans ?_))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (wsum_mono a2 (admissible_const h.conv h.one_le hc) h.M_pos (bD y) 0 z).trans
      (wsum_const_zero_le h.conv h.one_le hc z)
  · refine ((s0 z).add (h.equation a2 z)).congr_fun fun z' => ?_
    simp only [hy, map_add, map_smul, smul_add]
    abel

end PlanarDrift.FlowUnfold
