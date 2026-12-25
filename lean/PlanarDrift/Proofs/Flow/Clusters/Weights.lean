module

public import PlanarDrift.Proofs.Flow.Diffusivity.Weights

/-! The sums over one edge of a tree (§7.5): over a bond with the weight `Bg.weight 1 κ
(K+ℓ)`, with or without the factor `1+|x|`, and over the points at distance at most `ℓ`. -/

public section

open Set
open scoped ENNReal
open PlanarDrift.FlowDiff (norm_lattice_le)

namespace PlanarDrift.FlowClusters

/-- The function which is one at the points at distance at most `ℓ`. -/
@[expose] noncomputable def near (ℓ : ℕ) (x : Fin 2 → ℤ) : ℝ≥0∞ := {x | ‖x‖ ≤ ℓ}.indicator 1 x

theorem near_eq {ℓ : ℕ} {x : Fin 2 → ℤ} (h : ‖x‖ ≤ ℓ) : near ℓ x = 1 :=
  Set.indicator_of_mem (s := {x : Fin 2 → ℤ | ‖x‖ ≤ ℓ}) h 1

theorem near_eq_zero {ℓ : ℕ} {x : Fin 2 → ℤ} (h : ¬‖x‖ ≤ ℓ) : near ℓ x = 0 :=
  Set.indicator_of_notMem (s := {x : Fin 2 → ℤ | ‖x‖ ≤ ℓ}) h 1

private theorem weight_nonneg (a : ℕ) (κ K : ℝ) (x : Fin 2 → ℤ) : 0 ≤ Bg.weight a κ K x := by
  unfold Bg.weight; positivity

private theorem tsum_le {a : ℕ} {κ K C : ℝ} (h : Summable (Bg.weight a κ K) ∧
    ∑' x, Bg.weight a κ K x ≤ C) :
    ∑' x, ENNReal.ofReal (Bg.weight a κ K x) ≤ ENNReal.ofReal C := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (weight_nonneg a κ K) h.1]
  exact ENNReal.ofReal_le_ofReal h.2

theorem mul_weight_one (κ K : ℝ) (x : Fin 2 → ℤ) :
    (1 + ‖latticePoint x‖) * Bg.weight 1 κ K x = Bg.weight 0 κ K x := by
  have : (1 + ‖latticePoint x‖) ≠ 0 := by positivity
  unfold Bg.weight
  field_simp

/-- The sums over one edge. -/
theorem exists_edge_sums (κ : ℝ) (hκ : 0 < κ) : ∃ a : ℕ, 1 ≤ a ∧ ∀ (K : ℝ) (ℓ : ℕ), 1 ≤ K →
    1 ≤ ℓ →
    ∑' x, ENNReal.ofReal (Bg.weight 1 κ (K + ℓ) x) ≤ ENNReal.ofReal (a * (ℓ : ℝ) ^ a * K) ∧
    ∑' x, ENNReal.ofReal (1 + ‖latticePoint x‖) * ENNReal.ofReal (Bg.weight 1 κ (K + ℓ) x) ≤
      ENNReal.ofReal (a * (ℓ : ℝ) ^ a * K ^ 2) ∧
    ∑' x, near ℓ x ≤ ENNReal.ofReal (a * (ℓ : ℝ) ^ a) ∧
    ∑' x, ENNReal.ofReal (1 + ‖latticePoint x‖) * near ℓ x ≤
      ENNReal.ofReal (a * (ℓ : ℝ) ^ a) := by
  obtain ⟨C, hC⟩ := Bg.LatticeSum.proof κ hκ
  obtain ⟨C', hC'⟩ := Bg.LatticeSum.proof 1 one_pos
  obtain ⟨a, ha⟩ := exists_nat_ge (max 3 (max (4 * |C|) (27 * |C'|)))
  have a1 : (3 : ℝ) ≤ a := (le_max_left _ _).trans ha
  have a2 : 4 * |C| ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have a3 : 27 * |C'| ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have a4 : 3 ≤ a := by exact_mod_cast a1
  refine ⟨a, by omega, fun K ℓ hK hℓ => ?_⟩
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hKℓ : K + ℓ ≤ 2 * K * ℓ := by nlinarith
  have p : ∀ k ≤ 3, (ℓ : ℝ) ^ k ≤ (ℓ : ℝ) ^ a := fun k hk => pow_le_pow_right₀ hℓ' (by omega)
  have hM : 1 ≤ K + ℓ := by linarith
  have cC := le_abs_self C
  have cC' := le_abs_self C'
  have n1 := abs_nonneg C
  have n2 := abs_nonneg C'
  have near_sum : ∑' x, near ℓ x ≤ ENNReal.ofReal (9 * |C'| * (ℓ : ℝ) ^ 2) := by
    calc ∑' x, near ℓ x ≤ ∑' x, ENNReal.ofReal 9 * ENNReal.ofReal (Bg.weight 0 1 ℓ x) := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          by_cases h : ‖x‖ ≤ ℓ
          · rw [near_eq h, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : ‖latticePoint x‖ / ℓ ≤ 2 := by
              rw [div_le_iff₀ (by linarith)]
              linarith [norm_lattice_le x]
            have h2 : Real.exp (-2) ≤ Bg.weight 0 1 ℓ x := by
              simp only [Bg.weight, pow_zero, div_one, one_mul]
              exact Real.exp_le_exp.2 (by linarith)
            have h3 : Real.exp 2 ≤ 9 := by
              have := Real.exp_one_lt_d9
              have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
                rw [← Real.exp_add]; norm_num
              nlinarith [Real.exp_pos 1]
            have h5 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
            nlinarith [Real.exp_pos (-2)]
          · rw [near_eq_zero h]; exact zero_le
      _ ≤ ENNReal.ofReal 9 * ENNReal.ofReal (C' * (ℓ : ℝ) ^ 2) := by
          rw [ENNReal.tsum_mul_left]
          gcongr
          exact tsum_le (hC' ℓ 0 hℓ')
      _ = ENNReal.ofReal (9 * (C' * (ℓ : ℝ) ^ 2)) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (ℓ : ℝ)])
  refine ⟨(tsum_le (hC (K + ℓ) 1 hM)).trans (ENNReal.ofReal_le_ofReal ?_), ?_, ?_, ?_⟩
  · calc C * (K + ℓ) ≤ |C| * (2 * K * ℓ) := by gcongr
      _ = (2 * |C|) * (ℓ : ℝ) ^ 1 * K := by ring
      _ ≤ a * (ℓ : ℝ) ^ a * K := by gcongr ?_ * ?_ * K; exacts [by linarith, p 1 (by norm_num)]
  · simp only [← ENNReal.ofReal_mul (add_nonneg zero_le_one (norm_nonneg _)), mul_weight_one]
    refine (tsum_le (hC (K + ℓ) 0 hM)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * (K + ℓ) ^ 2 ≤ |C| * (2 * K * ℓ) ^ 2 := by gcongr
      _ = (4 * |C|) * (ℓ : ℝ) ^ 2 * K ^ 2 := by ring
      _ ≤ a * (ℓ : ℝ) ^ a * K ^ 2 := by gcongr ?_ * ?_ * K ^ 2; exact p 2 (by norm_num)
  · refine near_sum.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr ?_ * ?_
    exacts [by linarith, p 2 (by norm_num)]
  · calc ∑' x, ENNReal.ofReal (1 + ‖latticePoint x‖) * near ℓ x
        ≤ ∑' x, ENNReal.ofReal (3 * ℓ) * near ℓ x := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          by_cases h : ‖x‖ ≤ ℓ
          · gcongr
            linarith [norm_lattice_le x]
          · rw [near_eq_zero h]; simp
      _ ≤ ENNReal.ofReal (3 * ℓ) * ENNReal.ofReal (9 * |C'| * (ℓ : ℝ) ^ 2) := by
          rw [ENNReal.tsum_mul_left]; gcongr
      _ = ENNReal.ofReal ((27 * |C'|) * (ℓ : ℝ) ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

end PlanarDrift.FlowClusters
