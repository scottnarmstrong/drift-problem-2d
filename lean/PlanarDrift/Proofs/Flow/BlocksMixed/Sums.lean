module

public import PlanarDrift.Proofs.Flow.BlocksMixed.StarSums
public import PlanarDrift.Proofs.Flow.BlocksMixed.Weights
public import PlanarDrift.Proofs.Flow.SixBlocks.Vanish

/-! For `Flow.BlocksMixed.Stmt` (§7.6): the sums of the weights of the positions with close blocks,
for the divisions which are not consecutive: a logarithm for two blocks, and `K²` times a logarithm
for three blocks. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowMixed

open FlowDiff FlowClusters

/-- The sums of the weights, with one constant. -/
@[expose] def WeightSums (E M : ℝ) : Prop :=
  ∀ a : ℕ, ∑' x, ENNReal.ofReal (Bg.weight a (1 / 10) M x) ≤ ENNReal.ofReal (E * Bg.weightSum M a)

theorem exists_weightSums : ∃ E : ℝ, 0 ≤ E ∧ ∀ M : ℝ, 1 ≤ M → WeightSums E M := by
  obtain ⟨C, hC⟩ := Bg.LatticeSum.proof (1 / 10) (by norm_num)
  refine ⟨|C|, abs_nonneg C, fun M hM a => ?_⟩
  obtain ⟨h1, h2⟩ := hC M a hM
  rw [← ENNReal.ofReal_tsum_of_nonneg (weight_nonneg' a (1 / 10) M) h1]
  refine ENNReal.ofReal_le_ofReal (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) ?_))
  have hl : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  rcases a with _ | _ | _ | a <;> simp only [Bg.weightSum] <;> positivity

theorem exists_nearSum : ∃ a : ℕ, 1 ≤ a ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∑' x, FlowClusters.near (2 * ℓ) x ≤ ENNReal.ofReal (a * (2 * ℓ : ℝ) ^ a) := by
  obtain ⟨a, h1, h2⟩ := exists_edge_sums 1 one_pos
  refine ⟨a, h1, fun ℓ hℓ => ?_⟩
  have := (h2 1 (2 * ℓ) le_rfl (by omega)).2.2.1
  push_cast at this
  exact this

theorem isTree_parents (t : Fin 3) : IsTree 0 (parents t) := by
  refine ⟨by fin_cases t <;> rfl, ![![0, 1, 2], ![0, 1, 2], ![0, 2, 1]] t, ?_⟩
  revert t
  unfold parents
  decide

/-- Two blocks, §7.6: the sum is a logarithm. -/
theorem tsum_five_le {E N M K : ℝ} {ℓ : ℕ} (hN : 1 ≤ N) (hℓ : 1 ≤ ℓ) (hK : 1 ≤ K)
    (hM : M = K + ℓ) (hW : WeightSums E M)
    (hnear : ∑' x, FlowClusters.near (2 * ℓ) x ≤ ENNReal.ofReal N) {c : Fin 5 → Fin 2}
    (hc : IsFiveBlocks c) (hn : ¬IsConsecutive c) :
    ∑' p, (closeSet ℓ c).indicator (fun p => ENNReal.ofReal (chainWeight K ℓ p)) p ≤
      ENNReal.ofReal (5 * ℓ * (27 * ℓ) ^ 4 * (N ^ 4 * (E * Real.log (2 * M)))) := by
  obtain ⟨r, h0, hr⟩ := exists_rep c hc.1 fun k => (five_card c hc k).1
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hM0 : 0 < M := by linarith
  have hl : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  have hπ : IsTree (0 : Fin 2) fun _ => 0 := ⟨rfl, fun k => k, by decide⟩
  have hs := tsum_star_le (ENNReal.one_le_ofReal.2 hN) hnear h0 hr hπ
    fun _ x => ENNReal.ofReal (Bg.weight 2 (1 / 10) M x)
  have hu : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  simp only [hu, Finset.prod_singleton] at hs
  calc _ ≤ ∑' p, ENNReal.ofReal (5 * ℓ * (27 * ℓ) ^ 4) * (closeSet ℓ c).indicator (fun p =>
        ENNReal.ofReal (Bg.weight 2 (1 / 10) M (oneZ p (r 1) - oneZ p (r 0)))) p := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        by_cases hp : p ∈ closeSet ℓ c
        · rw [indicator_of_mem hp, indicator_of_mem hp, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e0 : oneZ p (r 0) = 0 := by rw [h0]; rfl
          have h1 := weight_close_le hℓ (by linarith : (ℓ : ℝ) ≤ M) hr hp
          rw [prod_two c M (fun k => oneZ p (r k)) e0] at h1
          rw [e0, sub_zero, chainWeight, ← hM]
          exact h1.trans (mul_le_mul_of_nonneg_left (two_blocks_le hM0 (fun k => oneZ p (r k)) e0
            (five_cases c hc hn)) (by positivity))
        · rw [indicator_of_notMem hp]; exact zero_le
    _ ≤ ENNReal.ofReal (5 * ℓ * (27 * ℓ) ^ 4) * (ENNReal.ofReal N ^ 4 *
          ENNReal.ofReal (E * Real.log (2 * M))) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        refine hs.trans ?_
        gcongr
        exact hW 2
    _ = _ := by
        rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

/-- The sum over a tree of three blocks. -/
theorem tsum_tree_three_le {E N M : ℝ} {ℓ : ℕ} (hE : 0 ≤ E) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hW : WeightSums E M) (hnear : ∑' x, FlowClusters.near (2 * ℓ) x ≤ ENNReal.ofReal N)
    {c : Fin 6 → Fin 3} {r : Fin 3 → Fin 6} (h0 : r 0 = 0) (hr : ∀ k, c (r k) = k)
    (t : Fin 3 × Fin 3) :
    ∑' p, (closeSet ℓ c).indicator
        (fun p => ENNReal.ofReal (treeWeight M t fun k => oneZ p (r k))) p ≤
      ENNReal.ofReal (N ^ 5 * (E ^ 2 * (M ^ 2 * (1 + Real.log (2 * M))))) := by
  have hl : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  have hs := tsum_star_le (ENNReal.one_le_ofReal.2 hN) hnear h0 hr (isTree_parents t.2)
    fun k x => ENNReal.ofReal (Bg.weight (if k = 1 then t.1 else 2 - t.1) (1 / 10) M x)
  have hu : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  simp only [hu, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), ite_true,
    (by decide : ¬(2 : Fin 3) = 1), ite_false] at hs
  have e (p : Fin 5 → Fin 2 → ℤ) : ENNReal.ofReal (treeWeight M t fun k => oneZ p (r k)) =
      ENNReal.ofReal (Bg.weight t.1 (1 / 10) M (oneZ p (r 1) - oneZ p (r (parents t.2 1)))) *
      ENNReal.ofReal (Bg.weight (2 - t.1) (1 / 10) M
        (oneZ p (r 2) - oneZ p (r (parents t.2 2)))) :=
    ENNReal.ofReal_mul (weight_nonneg' _ _ _ _)
  simp only [e]
  refine hs.trans ?_
  have hb : ENNReal.ofReal (E * Bg.weightSum M t.1) * ENNReal.ofReal (E * Bg.weightSum M (2 - t.1))
      ≤ ENNReal.ofReal (E ^ 2 * (M ^ 2 * (1 + Real.log (2 * M)))) := by
    obtain ⟨i, j⟩ := t
    have q : 0 ≤ E ^ 2 * M ^ 2 := by positivity
    have q' : 0 ≤ E ^ 2 * M ^ 2 * Real.log (2 * M) := by positivity
    fin_cases i
    all_goals
      simp only [Bg.weightSum, Nat.sub_zero, Nat.sub_self, Nat.reduceSub]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith
  calc _ ≤ ENNReal.ofReal N ^ 5 * (ENNReal.ofReal (E * Bg.weightSum M t.1) *
        ENNReal.ofReal (E * Bg.weightSum M (2 - t.1))) := by
        gcongr
        exacts [hW _, hW _]
    _ ≤ ENNReal.ofReal N ^ 5 * ENNReal.ofReal (E ^ 2 * (M ^ 2 * (1 + Real.log (2 * M)))) := by
        gcongr
    _ = _ := by rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity)]

/-- Three blocks, §7.6: the sum is at most `K²` times a logarithm. -/
theorem tsum_six_le {E N M K : ℝ} {ℓ : ℕ} (hE : 0 ≤ E) (hN : 1 ≤ N) (hℓ : 1 ≤ ℓ) (hK : 1 ≤ K)
    (hM : M = K + ℓ) (hW : WeightSums E M)
    (hnear : ∑' x, FlowClusters.near (2 * ℓ) x ≤ ENNReal.ofReal N) {c : Fin 6 → Fin 3}
    (hc : IsSixBlocks c) (hn : ¬IsConsecutive c) :
    ∑' p, (closeSet ℓ c).indicator (fun p => ENNReal.ofReal (chainWeight K ℓ p)) p ≤
      ENNReal.ofReal (9 * (5 * ℓ * (27 * ℓ) ^ 5 * 2 *
        (N ^ 5 * (E ^ 2 * (M ^ 2 * (1 + Real.log (2 * M))))))) := by
  obtain ⟨r, h0, hr⟩ := exists_rep c hc.1 fun k => (six_card c hc k).1
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hM1 : 1 ≤ M := by linarith
  have key := tsum_le_card_mul (T := Fin 3 × Fin 3)
    ((closeSet ℓ c).indicator fun p => ENNReal.ofReal (chainWeight K ℓ p))
    (fun t p => ENNReal.ofReal (5 * ℓ * (27 * ℓ) ^ 5 * 2) * (closeSet ℓ c).indicator
      (fun p => ENNReal.ofReal (treeWeight M t fun k => oneZ p (r k))) p) (fun _ => True)
    (fun p hp => ?_) (R := 5 * ℓ * (27 * ℓ) ^ 5 * 2 *
        (N ^ 5 * (E ^ 2 * (M ^ 2 * (1 + Real.log (2 * M)))))) fun t _ => ?_
  · refine key.trans_eq ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    norm_num
  · have hp := mem_of_indicator_ne_zero hp
    have e0 : oneZ p (r 0) = 0 := by rw [h0]; rfl
    obtain ⟨t, ht⟩ := three_blocks_le (by linarith : 0 < M) (fun k => oneZ p (r k)) e0
      (six_cases c hc hn)
    refine ⟨t, trivial, ?_⟩
    rw [indicator_of_mem hp, indicator_of_mem hp, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := weight_close_le hℓ (by linarith : (ℓ : ℝ) ≤ M) hr hp
    rw [prod_three c M (fun k => oneZ p (r k)) e0] at h1
    rw [chainWeight, ← hM, mul_assoc _ (2 : ℝ)]
    exact h1.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  · rw [ENNReal.tsum_mul_left,
      ENNReal.ofReal_mul (p := 5 * ℓ * (27 * ℓ) ^ 5 * 2) (by positivity)]
    refine mul_le_mul_right ?_ _
    exact tsum_tree_three_le hE hN hM1 hW hnear h0 hr t

/-- The value of a division whose blocks have at most three elements, from the sum of the weights
over the positions with close blocks. -/
theorem abs_blocks_sum_le {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ}
    {D : Drift → Oper ℓ} {G K Q : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {m n : ℕ}
    (hc : Cor μ ℓ A D) (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ) (hD : IsCorrection ℓ A D)
    (h : Level G K ℓ Rm (∫ d, D d ∂μ)) (c : Fin (m + 1) → Fin (n + 1))
    (hcard : ∀ k, Fintype.card {j // c j = k} ≤ 3) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∑' p, (closeSet ℓ c).indicator (fun p => ENNReal.ofReal (chainWeight K ℓ p)) p ≤
      ENNReal.ofReal B) :
    |diffusivityBlocks μ K Rm D c| ≤ 9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m) * B := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  have e (p) : (closeSet ℓ c).indicator (fun p => ENNReal.ofReal (chainWeight K ℓ p)) p =
      ENNReal.ofReal ((closeSet ℓ c).indicator (chainWeight K ℓ) p) := by
    by_cases hp : p ∈ closeSet ℓ c <;> simp [hp]
  simp only [e] at hs
  obtain ⟨h1, h2⟩ := summable_of_ofReal
    (fun p => indicator_nonneg (fun p _ => chainWeight_nonneg K ℓ p) p) hB hs
  rw [diffusivityBlocks_eq hc h]
  refine (abs_tsum_le (h1.mul_left (9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m)))
    fun p => ?_).2.trans ?_
  · by_cases hp : p ∈ closeSet ℓ c
    · rw [indicator_of_mem hp]
      exact abs_blocks_le hc h c p
    · have h3 : ∃ i, ∀ j ≠ i, c j = c i → (ℓ : ℝ) < ‖oneZ p i - oneZ p j‖ := by
        by_contra hcon
        push Not at hcon
        exact hp fun i j hij => close_of_noIsolated hcard hcon hij
      obtain ⟨i, hi⟩ := h3
      obtain ⟨Φ, hΦ⟩ := h.exists_second ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))
      rw [meanBlocks_eq_zero hμ hℓ hD c p hi, indicator_of_notMem hp, ← hΦ, map_zero]
      simp
  · rw [tsum_mul_left]
    gcongr

end PlanarDrift.FlowMixed
