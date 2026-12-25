module

public import PlanarDrift.Proofs.Flow.CouplingA.Sums
public import Mathlib.Data.Pi.Interval

/-! The covariances and the expectations for the pairings, as functions of the configuration and of
the positions (§7.5, §7.6): multilinearity, the positions where they do not vanish, and
the sizes of their sums, from `Flow.Isolated.Stmt`, `Flow.ClusterSum.Stmt`, `Flow.ClusterAll.Stmt`
and `Flow.FourPairs.Stmt`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal
open PlanarDrift.FlowBonds (osc_smul_le)

namespace PlanarDrift.FlowCoup

/-- The positions of two chains; the first point of the first chain is `0`. -/
abbrev Pos (m m' : ℕ) := (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ)

variable {ℓ : ℕ} {m m' : ℕ}

/-- The first chain. -/
abbrev Pos.fst (p : Pos m m') : Fin (m + 1) → Fin 2 → ℤ := Fin.cons 0 p.1

/-- The covariance at the positions `p`. -/
noncomputable def covQ (μ : Measure Drift) (D : Drift → Op ℓ) (k : Cfg ℓ m m') (p : Pos m m') : ℝ :=
  covE μ D k p.fst p.2

/-- The expectation for the pairing `c` at the positions `p`. -/
noncomputable def pairQ (μ : Measure Drift) (D : Drift → Op ℓ)
    (c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool) (k : Cfg ℓ m m') (p : Pos m m') : ℝ :=
  pairE μ D c k p.fst p.2

open Classical in
/-- The covariance without the expectations for the pairings. -/
noncomputable def restQ (μ : Measure Drift) (D : Drift → Op ℓ) (k : Cfg ℓ m m') (p : Pos m m') :
    ℝ :=
  covQ μ D k p - ∑ c with IsPairing c, pairQ μ D c k p

theorem isMulti_of_val {P : Type*} {Q : Cfg ℓ m m' → P → ℝ}
    (h : ∀ k k₁ k₂ : Cfg ℓ m m', (∀ z z' E, val k z z' E = val k₁ z z' E - val k₂ z z' E) →
      ∀ p, Q k p = Q k₁ p - Q k₂ p) : IsMulti Q := by
  refine ⟨fun k a b => h _ _ _ fun z z' E => ?_, fun k a b => h _ _ _ fun z z' E => ?_,
    fun k a b => h _ _ _ fun z z' E => ?_, fun k a b => h _ _ _ fun z z' E => ?_,
    fun k f j a b => h _ _ _ fun z z' E => ?_, fun k f j a b => h _ _ _ fun z z' E => ?_⟩
  · simp only [val, sub_apply]; ring
  · simp only [val, map_sub]; ring
  · simp only [val, sub_apply]; ring
  · simp only [val, map_sub]; ring
  · obtain ⟨P, R, hP⟩ := chain_bond_slot m (E ∘ Sum.inl) (fun i => f i (z i.castSucc - z i.succ)) j
    have h1 (X : Bond ℓ) : (fun i => update f j X i (z i.castSucc - z i.succ)) =
        update (fun i => f i (z i.castSucc - z i.succ)) j (X (z j.castSucc - z j.succ)) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [update_of_ne hi]
    simp only [val, h1, hP, Pi.sub_apply, ContinuousLinearMap.comp_apply,
      sub_apply, map_sub]
    ring
  · obtain ⟨P, R, hP⟩ := chain_bond_slot m' (E ∘ Sum.inr)
      (fun i => f i (z' i.castSucc - z' i.succ)) j
    have h1 (X : Bond ℓ) : (fun i => update f j X i (z' i.castSucc - z' i.succ)) =
        update (fun i => f i (z' i.castSucc - z' i.succ)) j (X (z' j.castSucc - z' j.succ)) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [update_of_ne hi]
    simp only [val, h1, hP, Pi.sub_apply, ContinuousLinearMap.comp_apply,
      sub_apply, map_sub]
    ring

section

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {A : ℝ} {D : Drift → Op ℓ}

theorem isMulti_covQ (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) :
    IsMulti (covQ (m := m) (m' := m') μ D) :=
  isMulti_of_val fun _ _ _ h p => by
    simp only [covQ, covE_eq H hc, pairE_sub H hc (h p.fst p.2)]
    ring

theorem isMulti_restQ (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) :
    IsMulti (restQ (m := m) (m' := m') μ D) :=
  isMulti_of_val fun _ _ _ h p => by
    simp only [restQ, covQ, pairQ, covE_eq H hc, pairE_sub H hc (h p.fst p.2),
      Finset.sum_sub_distrib]
    ring

/-! ### Sizes at given positions -/

theorem abs_covQ_le (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) (k : Cfg ℓ m m')
    (p : Pos m m') (w : Fin m → ℝ) (w' : Fin m' → ℝ)
    (hw : ∀ j u, (k.β j (p.fst j.castSucc - p.fst j.succ) u).osc ≤ w j * ‖u‖) (hw0 : ∀ j, 0 ≤ w j)
    (hw' : ∀ j u, (k.β' j (p.2 j.castSucc - p.2 j.succ) u).osc ≤ w' j * ‖u‖)
    (hw0' : ∀ j, 0 ≤ w' j)
    {N O N' O' : ℝ} (hN : ‖k.ν‖ ≤ N) (hO : k.h.osc ≤ O) (hN' : ‖k.ν'‖ ≤ N') (hO' : k.h'.osc ≤ O') :
    |covQ μ D k p| ≤
      2 * ((2 * A) ^ (m + m' + 2) * ((∏ j, w j) * ∏ j, w' j) * (N * O * N' * O')) := by
  have h (c) := abs_pairE_le (c := c) H hc w w' hw hw0 hw' hw0' hN hO hN' hO'
  rw [covQ, covE_eq H hc]
  exact (abs_sub _ _).trans (by linarith [h (fun _ => false), h sep])

theorem covQ_eq_zero {Q : ℝ} (HI : Flow.Isolated.Stmt) (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ)
    (hD : IsCorrection ℓ A D) (k : Cfg ℓ m m') (p : Pos m m')
    (h : ¬NoIsolated ℓ (Sum.elim p.fst p.2) ∨ ¬IsLinked ℓ p.fst p.2) : covQ μ D k p = 0 :=
  (HI μ Q hμ ℓ A D hℓ hD m m' k.β k.β' k.ν k.ν' k.h k.h' p.fst p.2).2.2 h

/-- The partner of a correction in a pairing. -/
theorem exists_partner (hm : m + m' = 2) {c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool} (hc : IsPairing c)
    (s : Fin (m + 1) ⊕ Fin (m' + 1)) :
    ∃ t, s ≠ t ∧ c s = c t ∧ ∀ r, c r = c s → r = s ∨ r = t := by
  classical
  have h1 : (Finset.univ.filter fun i => c i = true).card = 2 := by
    rw [← Fintype.card_subtype]; exact hc.2.1
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => c i = true)
  have h3 : (Finset.univ : Finset (Fin (m + 1) ⊕ Fin (m' + 1))).card = 4 := by
    simp; omega
  have h4 : (Finset.univ.filter fun i => c i = c s).card = 2 := by
    cases hs : c s
    · have h5 : (Finset.univ.filter fun i => c i = false) =
          Finset.univ.filter fun i => ¬c i = true := by ext i; simp
      rw [h5]; omega
    · exact h1
  obtain ⟨x, y, hxy, h5⟩ := Finset.card_eq_two.1 h4
  have h6 (r) : c r = c s ↔ r = x ∨ r = y := by
    have : r ∈ Finset.univ.filter (fun i => c i = c s) ↔ r ∈ ({x, y} : Finset _) := by rw [h5]
    simpa using this
  rcases (h6 s).1 rfl with h7 | h7
  · subst h7
    exact ⟨y, hxy, ((h6 y).2 (Or.inr rfl)).symm, fun r hr => (h6 r).1 hr⟩
  · subst h7
    exact ⟨x, hxy.symm, ((h6 x).2 (Or.inl rfl)).symm, fun r hr => ((h6 r).1 hr).symm⟩

theorem pairQ_eq_zero (H : Flow.ChainBound.Stmt) (hc : IsCor μ ℓ A D) (hm : m + m' = 2)
    {c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool} (hp : IsPairing c) (k : Cfg ℓ m m') (p : Pos m m')
    (h : ¬(NoIsolated ℓ (Sum.elim p.fst p.2) ∧ IsLinked ℓ p.fst p.2)) : pairQ μ D c k p = 0 := by
  by_contra h0
  have key (s) : ∃ t, s ≠ t ∧ (∀ r, c r = c s → r = s ∨ r = t) ∧
      ‖Sum.elim p.fst p.2 s - Sum.elim p.fst p.2 t‖ ≤ ℓ := by
    obtain ⟨t, h1, h2, h3⟩ := exists_partner hm hp s
    refine ⟨t, h1, h3, ?_⟩
    by_contra h4
    exact h0 (pairE_eq_zero H hc h1 h2 h3 (not_le.1 h4))
  refine h ⟨fun s => ?_, ?_⟩
  · obtain ⟨t, h1, -, h2⟩ := key s
    exact ⟨t, h1.symm, h2⟩
  · obtain ⟨i, i', hi⟩ := hp.2.2
    obtain ⟨t, h1, h2, h3⟩ := key (Sum.inl i)
    rcases h2 (Sum.inr i') hi.symm with h4 | h4
    · cases h4
    · subst h4
      exact ⟨i, i', h3⟩

/-! ### Sums with weights -/

theorem weight_nonneg (a : ℕ) (κ M : ℝ) (x : Fin 2 → ℤ) : 0 ≤ Bg.weight a κ M x := by
  unfold Bg.weight; positivity

/-- Two chains with equal bonds which have the weight `b ϖ`. -/
theorem prod_bond (w : (Fin 2 → ℤ) → ℝ) (b : ℝ) (z : Fin (m + 1) → Fin 2 → ℤ) :
    ∏ j : Fin m, b * w (z j.castSucc - z j.succ) = b ^ m * bondProd w z := by
  rw [Finset.prod_mul_distrib, bondProd]
  simp

theorem absLe_cluster (HC : Flow.ClusterSum.Stmt) {κ : ℝ} (hκ : 0 < κ) (m m' : ℕ) :
    ∃ C : ℕ, ∀ (ℓ : ℕ) (K a : ℝ) (F : Pos m m' → ℝ), 1 ≤ K → 1 ≤ ℓ → 0 ≤ a →
      (∀ p, ¬(NoIsolated ℓ (Sum.elim p.fst p.2) ∧ IsLinked ℓ p.fst p.2) → F p = 0) →
      (∀ p, |F p| ≤ a * (bondProd (Bg.weight 1 κ (K + ℓ)) p.fst *
        bondProd (Bg.weight 1 κ (K + ℓ)) p.2)) →
      AbsLe F (a * (C * (ℓ : ℝ) ^ C * K ^ ((m + m') / 2))) := by
  obtain ⟨C, hC⟩ := HC κ m m' hκ
  refine ⟨C, fun ℓ K a F hK hℓ ha h0 h1 => ?_⟩
  have h := (hC K ℓ hK hℓ).1
  refine AbsLe.of_ennreal (by positivity) ?_
  rw [ENNReal.ofReal_mul ha]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : NoIsolated ℓ (Sum.elim p.fst p.2) ∧ IsLinked ℓ p.fst p.2
  · rw [indicator_of_mem (by exact hp), ← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal (h1 p)
  · simp [h0 p hp]

theorem absLe_all (HA : Flow.ClusterAll.Stmt) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℕ, ∀ (m m' ℓ : ℕ) (K a : ℝ) (F : Pos m m' → ℝ), 1 ≤ K → 1 ≤ ℓ → 0 ≤ a →
      (∀ p, ¬IsLinked ℓ p.fst p.2 → F p = 0) →
      (∀ p, |F p| ≤ a * (bondProd (Bg.weight 1 κ (K + ℓ)) p.fst *
        bondProd (Bg.weight 1 κ (K + ℓ)) p.2)) →
      AbsLe F (a * (C * (ℓ : ℝ) ^ C * K) ^ (m + m' + 2)) := by
  obtain ⟨C, hC⟩ := HA κ hκ
  refine ⟨C, fun m m' ℓ K a F hK hℓ ha h0 h1 => ?_⟩
  have h := (hC m m' K ℓ hK hℓ).1
  refine AbsLe.of_ennreal (by positivity) ?_
  rw [ENNReal.ofReal_mul ha]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : IsLinked ℓ p.fst p.2
  · rw [indicator_of_mem (by exact hp), ← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal (h1 p)
  · simp [h0 p hp]

/-! ### One cluster -/

/-- With at most three points and one cluster, all points have distance at most `2ℓ` from `0`. -/
theorem norm_le_of_noIsolated (hm : m + m' ≤ 1) (p : Pos m m')
    (h : NoIsolated ℓ (Sum.elim p.fst p.2)) (s : Fin (m + 1) ⊕ Fin (m' + 1)) :
    ‖Sum.elim p.fst p.2 s‖ ≤ 2 * ℓ := by
  classical
  set q := Sum.elim p.fst p.2 with hq
  have h0 : q (Sum.inl 0) = 0 := by simp [hq, Pos.fst]
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  obtain ⟨j, hj, h1⟩ := h (Sum.inl 0)
  rw [h0, zero_sub, norm_neg] at h1
  by_cases hs : s = Sum.inl 0
  · rw [hs, h0, norm_zero]; positivity
  by_cases hs2 : s = j
  · rw [hs2]; linarith
  obtain ⟨i, hi, h2⟩ := h s
  have h3 : i = Sum.inl 0 ∨ i = j := by
    by_contra h4
    push Not at h4
    have h5 : ({Sum.inl 0, j, s, i} : Finset (Fin (m + 1) ⊕ Fin (m' + 1))).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simpa using hi.symm
      · simpa using ⟨fun h => hs2 h.symm, h4.2.symm⟩
      · simpa using ⟨hj.symm, fun h => hs h.symm, h4.1.symm⟩
    have h6 := Finset.card_le_univ ({Sum.inl 0, j, s, i} : Finset (Fin (m + 1) ⊕ Fin (m' + 1)))
    rw [h5] at h6
    simp at h6
    omega
  have h4 : ‖q i‖ ≤ ℓ := by
    rcases h3 with h3 | h3
    · rw [h3, h0, norm_zero]; exact hℓ
    · rw [h3]; exact h1
  calc ‖q s‖ = ‖(q s - q i) + q i‖ := by rw [sub_add_cancel]
    _ ≤ ‖q s - q i‖ + ‖q i‖ := norm_add_le _ _
    _ ≤ 2 * ℓ := by linarith

/-- The lattice points with norm at most `n`. -/
theorem exists_box (n : ℕ) : ∃ t : Finset (Fin 2 → ℤ), (∀ x, x ∈ t ↔ ‖x‖ ≤ n) ∧
    t.card = (2 * n + 1) ^ 2 := by
  refine ⟨Finset.Icc (fun _ => -(n : ℤ)) fun _ => (n : ℤ), fun x => ?_, ?_⟩
  · rw [Finset.mem_Icc, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n), Pi.le_def, Pi.le_def,
      ← forall_and]
    refine forall_congr' fun i => ?_
    rw [Int.norm_eq_abs, ← abs_le]
    exact_mod_cast Iff.rfl
  · rw [Pi.card_Icc]
    simp only [Int.card_Icc, Fin.prod_univ_two]
    have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
    rw [this]; ring

theorem sizeLe_covQ {Q : ℝ} (H : Flow.ChainBound.Stmt) (HI : Flow.Isolated.Stmt)
    (hc : IsCor μ ℓ A D) (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ) (hD : IsCorrection ℓ A D)
    (hm : m + m' ≤ 1) :
    SizeLe (covQ (m := m) (m' := m') μ D) ((5 * ℓ : ℝ) ^ 4 * (2 * (2 * A) ^ (m + m' + 2))) := by
  intro k N O N' O' B B' hN hO hN' hO' hB hB' hk
  obtain ⟨t, ht, hcard⟩ := exists_box (2 * ℓ)
  have ht' (x : Fin 2 → ℤ) : x ∈ t ↔ ‖x‖ ≤ 2 * ℓ := by rw [ht]; push_cast; rfl
  have hA := hc.nonneg
  have p1 : 0 ≤ ∏ j, B j := Finset.prod_nonneg fun j _ => hB j
  have p2 : 0 ≤ ∏ j, B' j := Finset.prod_nonneg fun j _ => hB' j
  have h1 := AbsLe.of_finite (F := covQ μ D k)
    ((Fintype.piFinset fun _ : Fin m => t) ×ˢ Fintype.piFinset fun _ : Fin (m' + 1) => t)
    (b := 2 * ((2 * A) ^ (m + m' + 2) * ((∏ j, B j) * ∏ j, B' j) * (N * O * N' * O')))
    (by positivity) (fun p hp => ?_) fun p hp => ?_
  · refine h1.mono ?_
    rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (((2 * (2 * ℓ) + 1) ^ 2) ^ m * ((2 * (2 * ℓ) + 1) ^ 2) ^ (m' + 1) : ℕ) ≤
        (5 * ℓ) ^ 4 := by
      rw [← pow_add, ← pow_mul]
      calc _ ≤ (5 * ℓ) ^ (2 * (m + (m' + 1))) := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (((2 * (2 * ℓ) + 1) ^ 2) ^ m * ((2 * (2 * ℓ) + 1) ^ 2) ^ (m' + 1) : ℝ) ≤
        (5 * ℓ) ^ 4 := by exact_mod_cast h2
    push_cast
    calc _ ≤ (5 * ℓ : ℝ) ^ 4 *
          (2 * ((2 * A) ^ (m + m' + 2) * ((∏ j, B j) * ∏ j, B' j) * (N * O * N' * O'))) := by gcongr
      _ = _ := by ring
  · refine covQ_eq_zero HI hμ hℓ hD k p (Or.inl fun h2 => hp ?_)
    have h3 := norm_le_of_noIsolated hm p h2
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact ⟨fun i => (ht' _).2 (by simpa [Pos.fst] using h3 (Sum.inl i.succ)),
      fun i => (ht' _).2 (h3 (Sum.inr i))⟩
  · rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
    have h3 : ∀ i, ‖p.fst i‖ ≤ 2 * ℓ := fun i => by
      induction i using Fin.cases with
      | zero => simp [Pos.fst]
      | succ i => simpa [Pos.fst] using (ht' _).1 (hp.1 i)
    have h4 : ∀ i, ‖p.2 i‖ ≤ 2 * ℓ := fun i => (ht' _).1 (hp.2 i)
    refine abs_covQ_le H hc k p B B' (fun j u => hk.β j _ u ?_) hB (fun j u => hk.β' j _ u ?_) hB'
      hk.ν hk.h hk.ν' hk.h'
    · exact (norm_sub_le _ _).trans (by linarith [h3 j.castSucc, h3 j.succ])
    · exact (norm_sub_le _ _).trans (by linarith [h4 j.castSucc, h4 j.succ])

/-! ### Four corrections -/

open Classical in
theorem finsum_pairing {M : Type*} [AddCommMonoid M]
    (f : (Fin (m + 1) ⊕ Fin (m' + 1) → Bool) → M) :
    ∑ᶠ (c) (_ : IsPairing c), f c = ∑ c with IsPairing c, f c :=
  finsum_cond_eq_sum_of_cond_iff f fun _ => by simp

theorem sizeLe_restQ (HF : Flow.FourPairs.Stmt) (H : Flow.ChainBound.Stmt) :
    ∃ C : ℕ, ∀ (m m' : ℕ), m + m' = 2 → ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ),
      IsDriftLaw μ Q → ∀ (ℓ : ℕ) (A : ℝ) (D : Drift → Op ℓ), 1 ≤ ℓ → IsCorrection ℓ A D →
      IsCor μ ℓ A D → SizeLe (restQ (m := m) (m' := m') μ D) (C * (ℓ : ℝ) ^ C * A ^ 4) := by
  obtain ⟨C, hC⟩ := HF
  refine ⟨C, fun m m' hm μ _ Q hμ ℓ A D hℓ hD hc k N O N' O' B B' hN hO hN' hO' hB hB' hk => ?_⟩
  set k₁ : Cfg ℓ m m' := ⟨N⁻¹ • k.ν, k.β, O⁻¹ • k.h, N'⁻¹ • k.ν', k.β', O'⁻¹ • k.h'⟩ with hk₁
  have scal {x y : ℝ} (hy : 0 < y) (hxy : x ≤ y) : |y⁻¹| * x ≤ 1 := by
    rw [abs_of_pos (inv_pos.2 hy), inv_mul_le_iff₀ hy, mul_one]; exact hxy
  have nν {ν : SourceSpace →L[ℝ] ℝ} {y : ℝ} (hy : 0 < y) (h : ‖ν‖ ≤ y) : ‖y⁻¹ • ν‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]; exact scal hy h
  have hA := hc.nonneg
  have p1 : 0 ≤ ∏ j, B j := Finset.prod_nonneg fun j _ => hB j
  have p2 : 0 ≤ ∏ j, B' j := Finset.prod_nonneg fun j _ => hB' j
  have h1 := hC m m' hm μ Q hμ ℓ A D hℓ hD k.β k.β' B B' (fun _ => N⁻¹ • k.ν) (fun _ => N'⁻¹ • k.ν')
    (fun _ => O⁻¹ • k.h) (fun _ => O'⁻¹ • k.h') hB hB'
    (fun x u hx => ⟨fun j => hk.β j x u hx, fun j => hk.β' j x u hx⟩)
    fun _ => ⟨nν hN hk.ν, nν hN' hk.ν', (osc_smul_le _ _).trans (scal hO hk.h),
      (osc_smul_le _ _).trans (scal hO' hk.h')⟩
  have h2 : AbsLe (restQ μ D k₁) (C * (ℓ : ℝ) ^ C * A ^ 4 * ((∏ j, B j) * ∏ j, B' j)) := by
    refine AbsLe.of_ennreal (by positivity) (le_trans (le_of_eq ?_) h1)
    refine tsum_congr fun p => ?_
    rw [finsum_pairing]
    simp only [restQ, pairQ, pairE_eq H hc]
    rfl
  have h3 (z z' E) : val k z z' E = (N * O * N' * O') * val k₁ z z' E := by
    simp only [val, hk₁, smul_apply, map_smul, smul_eq_mul]
    field_simp
  have h4 (p) : restQ μ D k p = (N * O * N' * O') * restQ μ D k₁ p := by
    have h5 (c) (z z') : pairE μ D c k z z' = (N * O * N' * O') * pairE μ D c k₁ z z' :=
      pairE_mul (h3 z z')
    simp only [restQ, covQ, pairQ, covE_eq H hc, h5, ← Finset.mul_sum]
    ring
  refine ((h2.const_mul (N * O * N' * O')).of_abs_le fun p => (congrArg _ (h4 p)).le).mono
    (le_of_eq ?_)
  rw [abs_of_pos (by positivity)]
  ring

end

end PlanarDrift.FlowCoup
