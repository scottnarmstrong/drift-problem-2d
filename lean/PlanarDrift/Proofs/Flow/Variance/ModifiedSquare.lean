module

public import PlanarDrift.Statements.Flow.Variance
public import PlanarDrift.Proofs.Flow.Series.Range

/-! Assembly of `Flow.ModifiedSquare.Stmt`, (7.37), §7.10, from the unfolded sum
over the pairs of chains (`Flow.SquareUnfold.Stmt`), the expectation of the field
(`Flow.SquareMean.Stmt`) and the sizes of the terms (`Flow.SquareOrders.Stmt`). The series is cut at
40 corrections, as in `Proofs/Flow/Unfold/Coupling.lean`. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift.FlowVariance

/-- The pairs of chains with less than 40 corrections, except the shortest one. -/
private def short : Finset (ℕ × ℕ) :=
  (Finset.range 38 ×ˢ Finset.range 38).filter fun p => 1 ≤ p.1 + p.2 ∧ p.1 + p.2 < 38

private theorem card_short : (short.card : ℝ) ≤ 1444 := by
  have h : short.card ≤ 1444 := (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast h

private theorem zero_notMem_short : ((0, 0) : ℕ × ℕ) ∉ short := by simp [short]

private theorem le_of_notMem {p : ℕ × ℕ} (h : p ∉ insert (0, 0) short) : 38 ≤ p.1 + p.2 := by
  obtain ⟨a, b⟩ := p
  simp only [short, Finset.mem_insert, Prod.mk.injEq, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range] at h
  simp only
  omega

end PlanarDrift.FlowVariance

namespace PlanarDrift

open FlowVariance in
/-- (7.37) for the modified field. -/
theorem Flow.ModifiedSquare.proof_of (H0 : Flow.CellProduct.Stmt) (H1 : Flow.SquareUnfold.Stmt)
    (H2 : Flow.SquareMean.Stmt) (H3 : Flow.SquareOrders.Stmt) : Flow.ModifiedSquare.Stmt := by
  intro L
  obtain ⟨g₁, hg₁, H1⟩ := H1 L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := H2 L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := H3 L
  obtain ⟨g₄, hg₄, H4⟩ := FlowSeries.exists_tail C₃
  -- the constant of the square of the expectation
  obtain ⟨a, ha⟩ := FlowSeries.exists_pow_le_logs L 2
  obtain ⟨b, hb⟩ := FlowSeries.exists_pow_le_logs C₂ 2
  refine ⟨1445 * C₃ + (a * b + a + b), min g₁ (min g₂ (min g₃ g₄)), by positivity,
    fun g σ K A ℓ R D μ _ Q hg hr hR hμ hD => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ : g ≤ g₁ ∧ g ≤ g₂ ∧ g ≤ g₃ ∧ g ≤ g₄ := by
    simpa only [le_min_iff] using hg
  have hg0 := hr.g_mem
  have hK := hr.length_mem.1
  have hK0 : 0 < K := by linarith only [hK]
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hS := (H1 g σ K A ℓ R D μ Q k1 hr hR hμ hD).2
  have hm := H2 g σ K A ℓ R D μ Q k2 hr hR hμ hD
  obtain ⟨o0, o1, o2, o3⟩ := H3 g σ K A ℓ R D μ Q k3 hr hR hμ hD
  obtain ⟨t1, t2⟩ := H4 g hg0 k4 K hK hr.length_mem.2
  obtain ⟨F, hF, hF'⟩ := H0 ℓ hℓ
  have γm := FlowSeries.gamma_mem hr
  have lC := FlowSeries.logs_nn hg0 C₃
  have lC₂ := FlowSeries.logs_nn hg0 C₂
  have hg3 : 0 ≤ g ^ 3 := pow_nonneg hg0.1.le 3
  set e := g ^ (49 / 100 : ℝ) with he
  have he0 : 0 ≤ e := Real.rpow_nonneg hg0.1.le _
  have he1 : e ≤ 1 := Real.rpow_le_one hg0.1.le hg0.2.le (by norm_num)
  set w := ∫ b, linearField K R D 0 b 0 ∂μ with hw
  set γ := 1 - (K ^ 2)⁻¹ with hγ
  set E := logs C₃ g * (e ^ 2 * (K ^ 2)⁻¹ + e ^ 3 * K) with hE
  have hE0 : 0 ≤ E := by positivity
  have e3 : logs C₃ g * e ^ 3 * K ≤ E := by
    rw [hE, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) lC
  have hK3 : logs C₃ g * e ^ 3 ≤ logs C₃ g * e ^ 3 * K := le_mul_of_one_le_right (by positivity) hK
  -- each short term
  have hterm (p : ℕ × ℕ) (hp : p ∈ short) :
      |γ ^ (p.1 + p.2) * squareTerm μ K (lawBond μ K R D) D p.1 p.2| ≤ E := by
    have hp' := (Finset.mem_filter.1 hp).2
    rw [abs_mul, abs_of_nonneg (pow_nonneg γm.1 _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ γm.1 γm.2)).trans ?_
    have small (n : ℕ) (hn : 3 ≤ n) : logs C₃ g * e ^ n * K ≤ E := by
      refine le_trans ?_ e3
      gcongr logs C₃ g * ?_ * K
      exact pow_le_pow_of_le_one he0 he1 hn
    rcases (by omega : p.1 + p.2 = 1 ∨ p.1 + p.2 = 2 ∨ 3 ≤ p.1 + p.2) with h | h | h
    · exact (o1 _ _ h).trans (hK3.trans e3)
    · exact (o2 _ _ h).trans (small 4 (by norm_num))
    · exact ((o3 _ _).2 h hp'.2).trans (small 5 (by norm_num))
  have hsum : |∑ p ∈ short, γ ^ (p.1 + p.2) * squareTerm μ K (lawBond μ K R D) D p.1 p.2| ≤
      1444 * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ E hterm).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card_short hE0
  have htail := FlowSeries.abs_tail_le (t := insert (0, 0) short) (fun p => le_of_notMem)
    (by positivity) t1 (fun p => by
      rw [abs_mul, abs_of_nonneg (pow_nonneg γm.1 _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ γm.1 γm.2)).trans (o3 _ _).1) hS
  rw [Finset.sum_insert zero_notMem_short] at htail
  simp only [add_zero, pow_zero, one_mul] at htail
  -- the square of the expectation
  have hsq : |(K ^ 2)⁻¹ * cellProduct w w| ≤ logs (a * b + a + b) g * (e ^ 2 * (K ^ 2)⁻¹) := by
    have h1 : |cellProduct w w| ≤ (ℓ : ℝ) ^ 2 * ‖w‖ * ‖w‖ := by
      rw [← hF, ← Real.norm_eq_abs]
      refine (F.le_opNorm₂ w w).trans ?_
      gcongr
    have h2 : (ℓ : ℝ) ^ 2 ≤ logs a g :=
      (pow_le_pow_left₀ (by positivity) hr.side_le 2).trans (ha g hg0)
    have h3 := FlowSeries.mul_le_logs hg0 h2 (pow_nonneg lC₂ 2) (hb g hg0)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (K ^ 2)⁻¹ * |cellProduct w w| ≤ (K ^ 2)⁻¹ * ((ℓ : ℝ) ^ 2 * ‖w‖ * ‖w‖) := by gcongr
      _ ≤ (K ^ 2)⁻¹ * ((ℓ : ℝ) ^ 2 * (logs C₂ g * e) * (logs C₂ g * e)) := by gcongr
      _ = (ℓ : ℝ) ^ 2 * logs C₂ g ^ 2 * (e ^ 2 * (K ^ 2)⁻¹) := by ring
      _ ≤ _ := by gcongr
  have hsq' : logs (a * b + a + b) g * (e ^ 2 * (K ^ 2)⁻¹) ≤
      logs (a * b + a + b) g * (e ^ 2 * (K ^ 2)⁻¹ + e ^ 3 * K) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (FlowSeries.logs_nn hg0 _)
  have hbig : (1445 * logs C₃ g + logs (a * b + a + b) g) * (e ^ 2 * (K ^ 2)⁻¹ + e ^ 3 * K) ≤
      logs (1445 * C₃ + (a * b + a + b)) g * (e ^ 2 * (K ^ 2)⁻¹ + e ^ 3 * K) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans (add_le_add ?_ le_rfl) (FlowSeries.logs_add_le hg0 _ _)
    unfold logs
    push_cast
    rw [mul_assoc]
    have := FlowSeries.one_le_base hg0
    gcongr
    omega
  rw [add_mul, mul_assoc 1445, ← hE] at hbig
  refine le_trans ?_ (add_le_add hbig le_rfl)
  rw [abs_le] at htail hsum hsq o0 ⊢
  constructor <;> linarith only [htail.1, htail.2, hsum.1, hsum.2, hsq.1, hsq.2, hsq', o0.1, o0.2,
    t2, hg3]

end PlanarDrift
