module

public import PlanarDrift.Proofs.Flow.CouplingB.FourSums
public import PlanarDrift.Proofs.Flow.Diffusivity.Weights
public import PlanarDrift.Proofs.Flow.FourAlternating.Chain
public import PlanarDrift.Statements.Flow.FourStep
public import PlanarDrift.Proofs.Flow.Bonds.Weights

/-! For `Flow.FourAlternating.Stmt` (§7.6): the leading part of the pairing `ABAB` is
`4 Z₀² γ³ V`, with `V = |∇G|² x·∇G / 2`, and the sum over the positions, from
`Flow.LatticeCube.Stmt`. -/

public section

open MeasureTheory Set

namespace PlanarDrift.FourAlt

open CouplingB

/-- The function `V` at the points with `|s| > 10ℓ`, and zero for the other points. -/
@[expose] noncomputable def farCube (σ K : ℝ) (ℓ : ℕ) (s : Fin 2 → ℤ) : ℝ :=
  {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
    (fun x => cubicSlope σ K (latticePoint x)) s

/-- The leading part for the slopes `γ ∇G`. -/
theorem quadForm_slopes (Z γ σ K : ℝ) (ℓ : ℕ) (s : Fin 2 → ℤ) :
    quadForm Z (altCoeff (fun j => γ * farSlope σ K ℓ j s) s) =
      4 * Z ^ 2 * (γ ^ 3 * farCube σ K ℓ s) := by
  rw [quadForm_altCoeff]
  by_cases hs : s ∈ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
  · have e : ∀ f : (Fin 2 → ℤ) → ℝ,
        {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator f s = f s :=
      fun f => indicator_of_mem hs f
    have lp : ∀ j, latticePoint s j = (s j : ℝ) := fun _ => rfl
    simp only [farSlope, farCube, e, cubicSlope, Fin.sum_univ_two, lp]
    ring
  · simp only [farSlope, farCube, indicator_of_notMem hs, Fin.sum_univ_two]
    ring

theorem exists_cube_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ K : ℝ) (ℓ : ℕ),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → 1 ≤ ℓ → |∑' s, farCube σ K ℓ s| ≤ C * K := by
  obtain ⟨C, hC, h⟩ := exists_freeSlope_le
  obtain ⟨C', h'⟩ := Bg.LatticeSum.proof (1 / 2) (by norm_num)
  refine ⟨2 * C ^ 3 * (|C'| * 2), by positivity, fun σ K ℓ hσ hK hℓ => ?_⟩
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨a2, b2⟩ := h' K 2 hK
  have hb : ∀ s, ‖farCube σ K ℓ s‖ ≤ 2 * C ^ 3 * Bg.weight 2 (1 / 2) K s := fun s => by
    have hC2 : 0 ≤ 2 * C ^ 3 * Bg.weight 2 (1 / 2) K s := by unfold Bg.weight; positivity
    by_cases hx : s ∈ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
    swap
    · rw [farCube, indicator_of_notMem hx, norm_zero]; exact hC2
    rw [farCube, indicator_of_mem hx, Real.norm_eq_abs]
    have hx' : 10 * (ℓ : ℝ) < ‖latticePoint s‖ := hx
    have h1 := fun j => h σ K j s hσ hK (by linarith)
    have e : Bg.weight 1 (1 / 4) K s ^ 2 = Bg.weight 2 (1 / 2) K s := by
      rw [Bg.weight, Bg.weight, div_pow, ← Real.exp_nat_mul, pow_one]
      congr 2
      push_cast
      ring
    have w1 : ‖latticePoint s‖ * Bg.weight 1 (1 / 4) K s ≤ 1 := by
      have k1 := FlowBonds.weight_le_one (a := 0) (κ := 1 / 4) (by norm_num) (by linarith : 0 < K) s
      rw [weight_zero_eq] at k1
      linarith [weight_nonneg 1 (1 / 4) K s]
    set W := Bg.weight 1 (1 / 4) K s
    have hW : 0 ≤ W := weight_nonneg _ _ _ _
    set N := ‖latticePoint s‖
    have hN : 0 ≤ N := norm_nonneg _
    have q1 : |∑ j, freeSlope σ K j (latticePoint s) ^ 2| ≤ 2 * (C * W) ^ 2 := by
      have k := fun j => pow_le_pow_left₀ (abs_nonneg _) (h1 j) 2
      simp only [sq_abs] at k
      rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _), Fin.sum_univ_two]
      linarith [k 0, k 1]
    have q2 : |∑ j, latticePoint s j * freeSlope σ K j (latticePoint s)| ≤ 2 * (N * (C * W)) := by
      have k : ∀ j, |latticePoint s j * freeSlope σ K j (latticePoint s)| ≤ N * (C * W) :=
        fun j => abs_mul_le_mul' (FlowDiff.abs_int_le' s j) (h1 j)
      rw [Fin.sum_univ_two]
      refine (abs_add_le _ _).trans ?_
      linarith [k 0, k 1]
    rw [cubicSlope, ← e, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc _ ≤ 1 / 2 * (2 * (C * W) ^ 2) * (2 * (N * (C * W))) := by gcongr
      _ = 2 * C ^ 3 * W ^ 2 * (N * W) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) w1
  refine (tsum_of_norm_bounded (a2.mul_left (2 * C ^ 3)).hasSum hb).trans ?_
  rw [tsum_mul_left, mul_assoc (2 * C ^ 3)]
  refine mul_le_mul_of_nonneg_left (b2.trans ?_) (by positivity)
  simp only [Bg.weightSum]
  have h1 : Real.log (2 * K) ≤ 2 * K := (Real.log_le_sub_one_of_pos (by positivity)).trans
    (by linarith)
  have h0 : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  calc C' * Real.log (2 * K) ≤ |C'| * (2 * K) :=
        mul_le_mul (le_abs_self C') h1 h0 (abs_nonneg C')
    _ = _ := by ring

/-- The difference of the sums of `γ³ V`. -/
theorem cube_sum_sub {C₁ q K K' σ E : ℝ} {ℓ : ℕ} (hK : 1 ≤ K) (hKK : K ≤ K') (hC : 0 ≤ C₁)
    (s1 : Summable (farCube σ K ℓ)) (s2 : Summable (farCube σ K' ℓ))
    (b1 : |∑' s, farCube σ K ℓ s| ≤ C₁ * K) (b2 : |∑' s, farCube σ K' ℓ s| ≤ C₁ * K')
    (hE : |∑' x, {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
        (fun x => cubicSlope σ K' (latticePoint x) - cubicSlope σ K (latticePoint x)) x + q| ≤
      E * K⁻¹) :
    |∑' s, ((1 - (K' ^ 2)⁻¹) ^ 3 * farCube σ K' ℓ s - (1 - (K ^ 2)⁻¹) ^ 3 * farCube σ K ℓ s) + q| ≤
      (E + 6 * C₁) * K⁻¹ := by
  have hK0 : 0 < K := by linarith
  have hK0' : 0 < K' := by linarith
  have e0 : ∀ s, {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
        (fun x => cubicSlope σ K' (latticePoint x) - cubicSlope σ K (latticePoint x)) s =
      farCube σ K' ℓ s - farCube σ K ℓ s := fun s => congrFun (indicator_sub _ _ _) s
  simp only [e0] at hE
  rw [s2.tsum_sub s1] at hE
  rw [(s2.mul_left _).tsum_sub (s1.mul_left _), tsum_mul_left, tsum_mul_left]
  set X := ∑' s, farCube σ K ℓ s
  set X' := ∑' s, farCube σ K' ℓ s
  have g : ∀ k : ℝ, 1 ≤ k → |(1 - (k ^ 2)⁻¹) ^ 3 - 1| ≤ 3 * (k ^ 2)⁻¹ := fun k hk => by
    have h1 : (k ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hk)
    have h0 : 0 ≤ (k ^ 2)⁻¹ := by positivity
    have h2 : 0 ≤ (k ^ 2)⁻¹ ^ 2 := sq_nonneg _
    have h3 : (k ^ 2)⁻¹ ^ 3 ≤ (k ^ 2)⁻¹ ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
    have h4 : (k ^ 2)⁻¹ ^ 2 ≤ (k ^ 2)⁻¹ := pow_le_of_le_one h0 h1 two_ne_zero
    have h5 : 0 ≤ (k ^ 2)⁻¹ ^ 3 := by positivity
    have e : (1 - (k ^ 2)⁻¹) ^ 3 - 1 =
        -(3 * (k ^ 2)⁻¹) + 3 * (k ^ 2)⁻¹ ^ 2 - (k ^ 2)⁻¹ ^ 3 := by ring
    rw [e]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e : (1 - (K' ^ 2)⁻¹) ^ 3 * X' - (1 - (K ^ 2)⁻¹) ^ 3 * X + q =
      (X' - X + q) + (((1 - (K' ^ 2)⁻¹) ^ 3 - 1) * X' - ((1 - (K ^ 2)⁻¹) ^ 3 - 1) * X) := by ring
  rw [e]
  have k1 : |((1 - (K ^ 2)⁻¹) ^ 3 - 1) * X| ≤ 3 * C₁ * K⁻¹ := by
    refine (abs_mul_le_mul' (g K hK) b1).trans_eq ?_
    field_simp
  have k2 : |((1 - (K' ^ 2)⁻¹) ^ 3 - 1) * X'| ≤ 3 * C₁ * K⁻¹ := by
    refine (abs_mul_le_mul' (g K' (hK.trans hKK)) b2).trans ?_
    calc 3 * (K' ^ 2)⁻¹ * (C₁ * K') = 3 * C₁ * K'⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have n1 := abs_add_le (X' - X + q)
    (((1 - (K' ^ 2)⁻¹) ^ 3 - 1) * X' - ((1 - (K ^ 2)⁻¹) ^ 3 - 1) * X)
  have n2 := abs_sub (((1 - (K' ^ 2)⁻¹) ^ 3 - 1) * X') (((1 - (K ^ 2)⁻¹) ^ 3 - 1) * X)
  linarith

end PlanarDrift.FourAlt
