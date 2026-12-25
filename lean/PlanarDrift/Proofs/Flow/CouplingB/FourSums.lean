module

public import PlanarDrift.Proofs.Flow.CouplingB.KitFour
public import PlanarDrift.Proofs.Flow.CouplingB.KitMean

/-! For `Flow.FourLong.Stmt` (Step 5 of Proposition 7.10, §7.6): the sums over the positions of
the errors and of the squares of the slopes, and the bound `|Z₀| ≤ Λ ε²`. -/

public section

open MeasureTheory Set
open PlanarDrift.FlowSeries (norm_coord_le)

namespace PlanarDrift.CouplingB

theorem weight_sq (M : ℝ) (s : Fin 2 → ℤ) :
    Bg.weight 1 (1 / 10) M s ^ 2 = Bg.weight 2 (1 / 5) M s := by
  simp only [Bg.weight, div_pow, pow_one]
  rw [← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The sum over `s` of the errors. -/
theorem exists_error_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K K' e : ℝ) (ℓ : ℕ), 1 ≤ K → K ≤ K' → K' ≤ 2 * K →
    1 ≤ ℓ → 0 ≤ e → (Summable fun s => Bg.weight 1 (1 / 10) (K' + ℓ) s ^ 2) ∧
    (Summable fun s => Bg.weight 1 (1 / 10) (K' + ℓ) s ^ 2 * relErr e ℓ s * rate K s) ∧
    ∑' s, Bg.weight 1 (1 / 10) (K' + ℓ) s ^ 2 * relErr e ℓ s * rate K s ≤
      C * (ℓ : ℝ) ^ 2 * (9 * e + 33 * K⁻¹) := by
  obtain ⟨C, h⟩ := Bg.LatticeSum.proof (1 / 5) (by norm_num)
  refine ⟨|C|, abs_nonneg C, fun K K' e ℓ hK hKK hK2 hℓ he => ?_⟩
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hK0 : 0 < K := by linarith
  have hM : 1 ≤ K' + ℓ := by linarith
  have hM3 : K' + ℓ ≤ 3 * ℓ * K := by nlinarith
  obtain ⟨a0, b0⟩ := h (K' + ℓ) 0 hM
  obtain ⟨a1, b1⟩ := h (K' + ℓ) 1 hM
  obtain ⟨a2, -⟩ := h (K' + ℓ) 2 hM
  have e1 : ∀ s, Bg.weight 1 (1 / 10) (K' + ℓ) s ^ 2 * relErr e ℓ s * rate K s =
      (K ^ 2)⁻¹ * (e * Bg.weight 0 (1 / 5) (K' + ℓ) s +
        11 * ℓ * Bg.weight 1 (1 / 5) (K' + ℓ) s) := fun s => by
    have hn : (1 + ‖latticePoint s‖) ≠ 0 := by positivity
    rw [weight_sq]
    simp only [relErr, rate, Bg.weight, pow_zero, pow_one]
    field_simp
  refine ⟨by simpa only [weight_sq] using a2, ?_, ?_⟩
  · simp only [e1]
    exact ((a0.mul_left e).add (a1.mul_left _)).mul_left _
  · simp only [e1]
    rw [tsum_mul_left, (a0.mul_left e).tsum_add (a1.mul_left _), tsum_mul_left, tsum_mul_left]
    simp only [Bg.weightSum] at b0 b1
    have c0 : ∑' s, Bg.weight 0 (1 / 5) (K' + ℓ) s ≤ |C| * (3 * ℓ * K) ^ 2 :=
      b0.trans (mul_le_mul (le_abs_self C) (by gcongr) (by positivity) (abs_nonneg C))
    have c1 : ∑' s, Bg.weight 1 (1 / 5) (K' + ℓ) s ≤ |C| * (3 * ℓ * K) :=
      b1.trans (mul_le_mul (le_abs_self C) hM3 (by positivity) (abs_nonneg C))
    calc _ ≤ (K ^ 2)⁻¹ * (e * (|C| * (3 * ℓ * K) ^ 2) + 11 * ℓ * (|C| * (3 * ℓ * K))) := by gcongr
      _ = _ := by field_simp; ring

theorem farSlope_sq (σ K : ℝ) (ℓ : ℕ) (j : Fin 2) (s : Fin 2 → ℤ) : farSlope σ K ℓ j s ^ 2 =
    {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
      (fun x => freeSlope σ K j (latticePoint x) ^ 2) s := by
  rw [farSlope]
  by_cases h : s ∈ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h]; norm_num

/-- The sum of the squares of the slopes. -/
theorem exists_slope_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ K : ℝ) (ℓ : ℕ) (j : Fin 2),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → 1 ≤ ℓ → (Summable fun s => farSlope σ K ℓ j s ^ 2) ∧
      ∑' s, farSlope σ K ℓ j s ^ 2 ≤ C * K := by
  obtain ⟨C, hC, h⟩ := exists_freeSlope_le
  obtain ⟨C', h'⟩ := Bg.LatticeSum.proof (1 / 2) (by norm_num)
  refine ⟨C ^ 2 * (|C'| * 2), by positivity, fun σ K ℓ j hσ hK hℓ => ?_⟩
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hs : Summable fun s => farSlope σ K ℓ j s ^ 2 := by
    simp only [farSlope_sq]; exact summable_freeSlope_sq hσ hK hℓ j
  obtain ⟨a2, b2⟩ := h' K 2 hK
  refine ⟨hs, (hs.tsum_le_tsum (fun s => ?_) (a2.mul_left (C ^ 2))).trans ?_⟩
  · rw [farSlope_sq]
    have hC2 : 0 ≤ C ^ 2 * Bg.weight 2 (1 / 2) K s := by unfold Bg.weight; positivity
    by_cases hx : s ∈ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
    swap
    · rwa [indicator_of_notMem hx]
    rw [indicator_of_mem hx]
    have hx' : 10 * (ℓ : ℝ) < ‖latticePoint s‖ := hx
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (h σ K j s hσ hK (by linarith)) 2
    rw [sq_abs, mul_pow] at h1
    have e : Bg.weight 1 (1 / 4) K s ^ 2 = Bg.weight 2 (1 / 2) K s := by
      rw [Bg.weight, Bg.weight, div_pow, ← Real.exp_nat_mul, pow_one]
      congr 2
      push_cast
      ring
    rwa [e] at h1
  · rw [tsum_mul_left, mul_assoc]
    refine mul_le_mul_of_nonneg_left (b2.trans ?_) (sq_nonneg C)
    simp only [Bg.weightSum]
    have h1 : Real.log (2 * K) ≤ 2 * K := (Real.log_le_sub_one_of_pos (by positivity)).trans
      (by linarith)
    have h0 : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
    calc C' * Real.log (2 * K) ≤ |C'| * (2 * K) :=
          mul_le_mul (le_abs_self C') h1 h0 (abs_nonneg C')
      _ = _ := by ring

/-- The difference of the sums of the squares, with the factors `γ`. -/
theorem slope_sum_sub {C₁ q K K' σ : ℝ} {ℓ : ℕ} {E : ℝ} (j : Fin 2) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2)
    (hK : 1 ≤ K) (hKK : K ≤ K') (hℓ : 1 ≤ ℓ) (hC0 : 0 ≤ C₁)
    (hC : ∀ (σ K : ℝ) (ℓ : ℕ) (j : Fin 2),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → 1 ≤ ℓ → (Summable fun s => farSlope σ K ℓ j s ^ 2) ∧
      ∑' s, farSlope σ K ℓ j s ^ 2 ≤ C₁ * K)
    (hE : |∑' x, {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
        (fun x => freeSlope σ K' j (latticePoint x) ^ 2 - freeSlope σ K j (latticePoint x) ^ 2) x -
      q| ≤ E * K⁻¹) :
    (Summable fun s => ((1 - (K' ^ 2)⁻¹) * farSlope σ K' ℓ j s) ^ 2 -
      ((1 - (K ^ 2)⁻¹) * farSlope σ K ℓ j s) ^ 2) ∧
    |∑' s, (((1 - (K' ^ 2)⁻¹) * farSlope σ K' ℓ j s) ^ 2 -
      ((1 - (K ^ 2)⁻¹) * farSlope σ K ℓ j s) ^ 2) - q| ≤ (E + 6 * C₁) * K⁻¹ := by
  obtain ⟨s1, b1⟩ := hC σ K ℓ j hσ hK hℓ
  obtain ⟨s2, b2⟩ := hC σ K' ℓ j hσ (hK.trans hKK) hℓ
  have hK0 : 0 < K := by linarith
  have hK0' : 0 < K' := by linarith
  have p1 : 0 ≤ ∑' s, farSlope σ K ℓ j s ^ 2 := tsum_nonneg fun s => sq_nonneg _
  have p2 : 0 ≤ ∑' s, farSlope σ K' ℓ j s ^ 2 := tsum_nonneg fun s => sq_nonneg _
  have e0 : ∀ s, {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
        (fun x => freeSlope σ K' j (latticePoint x) ^ 2 - freeSlope σ K j (latticePoint x) ^ 2) s =
      farSlope σ K' ℓ j s ^ 2 - farSlope σ K ℓ j s ^ 2 := fun s => by
    rw [farSlope_sq, farSlope_sq]
    exact congrFun (indicator_sub _ _ _) s
  simp only [e0] at hE
  rw [s2.tsum_sub s1] at hE
  simp only [mul_pow]
  refine ⟨(s2.mul_left _).sub (s1.mul_left _), ?_⟩
  rw [(s2.mul_left _).tsum_sub (s1.mul_left _), tsum_mul_left, tsum_mul_left]
  set X := ∑' s, farSlope σ K ℓ j s ^ 2
  set X' := ∑' s, farSlope σ K' ℓ j s ^ 2
  have g : ∀ k : ℝ, 1 ≤ k → |(1 - (k ^ 2)⁻¹) ^ 2 - 1| ≤ 2 * (k ^ 2)⁻¹ := fun k hk => by
    have h1 : (k ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hk)
    have h0 : 0 ≤ (k ^ 2)⁻¹ := by positivity
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have e : (1 - (K' ^ 2)⁻¹) ^ 2 * X' - (1 - (K ^ 2)⁻¹) ^ 2 * X - q =
      (X' - X - q) + (((1 - (K' ^ 2)⁻¹) ^ 2 - 1) * X' - ((1 - (K ^ 2)⁻¹) ^ 2 - 1) * X) := by ring
  rw [e]
  have k1 : |((1 - (K ^ 2)⁻¹) ^ 2 - 1) * X| ≤ 2 * C₁ * K⁻¹ := by
    rw [abs_mul, abs_of_nonneg p1]
    refine (mul_le_mul (g K hK) b1 p1 (by positivity)).trans_eq ?_
    field_simp
  have k2 : |((1 - (K' ^ 2)⁻¹) ^ 2 - 1) * X'| ≤ 2 * C₁ * K⁻¹ := by
    rw [abs_mul, abs_of_nonneg p2]
    refine (mul_le_mul (g K' (hK.trans hKK)) b2 p2 (by positivity)).trans ?_
    calc 2 * (K' ^ 2)⁻¹ * (C₁ * K') = 2 * C₁ * K'⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have k3 : 0 ≤ C₁ * K⁻¹ := by positivity
  have n1 := abs_add_le (X' - X - q)
    (((1 - (K' ^ 2)⁻¹) ^ 2 - 1) * X' - ((1 - (K ^ 2)⁻¹) ^ 2 - 1) * X)
  have n2 := abs_sub (((1 - (K' ^ 2)⁻¹) ^ 2 - 1) * X') (((1 - (K ^ 2)⁻¹) ^ 2 - 1) * X)
  linarith

/-- `|Z₀| ≤ Λ ε²`. -/
theorem abs_leadingStrength_le {ℓ : ℕ} {μ : Measure Drift} [IsProbabilityMeasure μ] {a : ℝ}
    {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} (hc : Centred ℓ a μ (centredAt μ D)) (hℓ : 1 ≤ ℓ)
    {I : SourceSpace →L[ℝ] ℝ} (hI : ∀ u, I u = u.integral) :
    |leadingStrength μ D| ≤ (2 * ℓ + 1) ^ 2 * (‖I‖ * (a * (2 * ℓ))) ^ 2 := by
  have h1 : ∀ z, |pairMoment μ (centredAt μ D) 0 0 z| ≤ (‖I‖ * (a * (2 * ℓ))) ^ 2 := fun z => by
    have k : ∀ b y, |(centredAt μ D b y (LocalSpace.coord ℓ 0)).integral| ≤
        ‖I‖ * (a * (2 * ℓ)) := fun b y => by
      rw [← hI]
      exact abs_apply_le (hc.bound b y) (norm_coord_le (by exact_mod_cast hℓ) 0)
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun b =>
      (centredAt μ D b 0 (LocalSpace.coord ℓ 0)).integral *
        (centredAt μ D b z (LocalSpace.coord ℓ 0)).integral)
      (C := ‖I‖ * (a * (2 * ℓ)) * (‖I‖ * (a * (2 * ℓ))))
      (.of_forall fun b => abs_mul_le_mul' (k b 0) (k b z))
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
    rw [sq]
    exact this
  have h2 : leadingStrength μ D = ∑ z ∈ box ℓ, pairMoment μ (centredAt μ D) 0 0 z :=
    tsum_eq_sum fun z hz => hc.pairMoment_far 0 0 (not_le.1 fun h => hz (mem_box.2 h))
  rw [h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
    fun z _ => h1 z).trans_eq ?_)
  rw [nsmul_eq_mul, card_box]

end PlanarDrift.CouplingB
