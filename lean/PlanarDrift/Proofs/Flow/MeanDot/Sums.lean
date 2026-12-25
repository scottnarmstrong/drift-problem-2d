module

public import PlanarDrift.Proofs.Flow.Bonds.Weights

/-! The sums over `ℤ²` of the table in `docs/mean-resolvent.md`, with the weights
`e^{-κ|x|/M}`, `M = K + ℓ`. -/

public section

namespace PlanarDrift.FlowMeanDot

open FlowBonds
open PlanarDrift.LatticeBg (weightSum_nonneg)

/-- The factor `1 + |x|`. -/
@[expose] noncomputable def size (x : Fin 2 → ℤ) : ℝ := 1 + ‖latticePoint x‖

theorem one_le_size (x : Fin 2 → ℤ) : 1 ≤ size x := by
  have := norm_nonneg (latticePoint x); unfold size; linarith

theorem size_pos (x : Fin 2 → ℤ) : 0 < size x := by linarith [one_le_size x]

theorem size_mul_weight (a : ℕ) (κ M : ℝ) (x : Fin 2 → ℤ) :
    size x * Bg.weight (a + 1) κ M x = Bg.weight a κ M x := mul_weight_succ a κ M x

/-- The property of the constant of the sums. -/
structure SumConst (C : ℝ) : Prop where
  one_le : 1 ≤ C
  conv : ConvConst C
  /-- A bond with a bounded datum which grows, without a cancellation. -/
  crude : ∀ (M : ℝ) (x : Fin 2 → ℤ), 1 ≤ M →
    Summable (fun y => Bg.weight 1 (1 / 4) M (x - y) * (size y * Bg.weight 0 (1 / 10) M y)) ∧
    ∑' y, Bg.weight 1 (1 / 4) M (x - y) * (size y * Bg.weight 0 (1 / 10) M y) ≤
      C * (M * size x + M ^ 2) * Bg.weight 0 (1 / 10) M x
  crude' : ∀ (M : ℝ) (x : Fin 2 → ℤ), 1 ≤ M →
    Summable (fun y => size (x - y) * Bg.weight 0 (1 / 4) M (x - y) * Bg.weight 1 (1 / 10) M y) ∧
    ∑' y, size (x - y) * Bg.weight 0 (1 / 4) M (x - y) * Bg.weight 1 (1 / 10) M y ≤
      C * (M * size x + M ^ 2) * Bg.weight 0 (1 / 10) M x
  second : ∀ (M : ℝ) (x : Fin 2 → ℤ), 1 ≤ M →
    Summable (fun y => Bg.weight 2 (1 / 4) M (x - y) * (size y * Bg.weight 0 (1 / 10) M y)) ∧
    ∑' y, Bg.weight 2 (1 / 4) M (x - y) * (size y * Bg.weight 0 (1 / 10) M y) ≤
      C * (Real.log (2 * M) * size x + M)
  near : ∀ (M : ℝ) (x : Fin 2 → ℤ), 1 ≤ M → ‖latticePoint x‖ ≤ M →
    Summable (fun y => (size (x - y))⁻¹ * Bg.weight 0 (1 / 10) M y) ∧
    ∑' y, (size (x - y))⁻¹ * Bg.weight 0 (1 / 10) M y ≤ C * M
  growth : ∀ (M : ℝ) (x : Fin 2 → ℤ) (b : ℕ), 1 ≤ M → b ≤ 2 →
    Summable (fun y => size (x - y) * Bg.weight 0 (1 / 4) M (x - y) * Bg.weight b (1 / 10) M y) ∧
    ∑' y, size (x - y) * Bg.weight 0 (1 / 4) M (x - y) * Bg.weight b (1 / 10) M y ≤
      C * M * Bg.weightSum M b * Bg.weight 0 (1 / 10) M x

theorem tsum_le_of {f g : (Fin 2 → ℤ) → ℝ} {B : ℝ} (hf : ∀ y, 0 ≤ f y) (h : ∀ y, f y ≤ g y)
    (hg : Summable g) (hB : ∑' y, g y ≤ B) : Summable f ∧ ∑' y, f y ≤ B := by
  have h1 := Summable.of_nonneg_of_le hf h hg
  exact ⟨h1, (h1.tsum_le_tsum h hg).trans hB⟩

theorem size_le (x y : Fin 2 → ℤ) : size y ≤ size x + size (x - y) := one_add_norm_le x y

theorem size_sub_le (x y : Fin 2 → ℤ) : size (x - y) ≤ size x + size y := one_add_norm_sub_le x y

/-- The factor `1 + |x|` costs a factor `M` and a part of the exponent. -/
theorem size_mul_exp_le {M : ℝ} (hM : 1 ≤ M) (x : Fin 2 → ℤ) :
    size x * Bg.weight 0 (1 / 4) M x ≤ 20 * M * Bg.weight 0 (1 / 5) M x := by
  have ht : 0 ≤ ‖latticePoint x‖ := norm_nonneg _
  set t := ‖latticePoint x‖ with h
  have hM0 : 0 < M := by linarith
  have h1 : 1 + t ≤ 20 * M * Real.exp (1 / 20 * t / M) := by
    have h2 := Real.add_one_le_exp (1 / 20 * t / M)
    have h3 : 20 * M * (1 / 20 * t / M + 1) = t + 20 * M := by field_simp
    nlinarith
  simp only [Bg.weight, pow_zero, div_one, size, ← h]
  calc _ ≤ 20 * M * Real.exp (1 / 20 * t / M) * Real.exp (-(1 / 4 * t / M)) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem exists_sumConst : ∃ C, SumConst C := by
  obtain ⟨C₀, h0⟩ := exists_convConst
  obtain ⟨C₁, h1⟩ := Bg.LatticeConv.proof (1 / 20) (by norm_num)
  obtain ⟨C₂, h2⟩ := Bg.LatticeConv.proof (1 / 5) (by norm_num)
  have c0 := h0.one_le
  have a1 := abs_nonneg C₁
  have a2 := abs_nonneg C₂
  set C := C₀ + 2 * |C₁| + 20 * |C₂| with hC
  have hC0 : C₀ ≤ C := by linarith
  have w := weight_nonneg
  have pull : ∀ {a b : ℝ}, 0 ≤ b → a ≤ C₀ * b → a ≤ C * b := fun hb h =>
    h.trans (mul_le_mul_of_nonneg_right hC0 hb)
  -- the sums with exponents 1/4 and 1/10, split by the triangle inequality
  have two : ∀ (f g₁ g₂ : (Fin 2 → ℤ) → ℝ) (c B₁ B₂ : ℝ), 0 ≤ c → (∀ y, 0 ≤ f y) →
      (∀ y, f y ≤ c * g₁ y + g₂ y) → Summable g₁ → Summable g₂ → ∑' y, g₁ y ≤ B₁ →
      ∑' y, g₂ y ≤ B₂ → Summable f ∧ ∑' y, f y ≤ c * B₁ + B₂ := by
    intro f g₁ g₂ c B₁ B₂ hc hf h s1 s2 b1 b2
    refine tsum_le_of hf h ((s1.mul_left c).add s2) ?_
    rw [(s1.mul_left c).tsum_add s2, tsum_mul_left]
    gcongr
  refine ⟨C, by linarith, ⟨by linarith, h0.summable, fun M x a b hM ha hb => ?_, h0.summable_one,
    fun M a hM => pull (weightSum_nonneg hM a) (h0.sum_le M a hM)⟩, fun M x hM => ?_,
    fun M x hM => ?_, fun M x hM => ?_, fun M x hM hx => ?_, fun M x b hM hb => ?_⟩
  · rw [mul_assoc]
    exact pull (mul_nonneg (weightSum_nonneg hM _) (w _ _ _ _))
      ((h0.le M x a b hM ha hb).trans_eq (by ring))
  · have b1 := h0.le M x 1 0 hM (by norm_num) (by norm_num)
    have b2 := h0.le M x 0 0 hM (by norm_num) (by norm_num)
    have hf : ∀ y, Bg.weight 1 (1 / 4) M (x - y) *
      (size y * Bg.weight 0 (1 / 10) M y) ≤
        size x * (Bg.weight 1 (1 / 4) M (x - y) * Bg.weight 0 (1 / 10) M y) +
        Bg.weight 0 (1 / 4) M (x - y) * Bg.weight 0 (1 / 10) M y := fun y => by
      have h3 := mul_le_mul_of_nonneg_right (size_le x y)
        (mul_nonneg (w 1 (1 / 4) M (x - y)) (w 0 (1 / 10) M y))
      rw [← size_mul_weight 0 (1 / 4) M (x - y)]
      nlinarith
    obtain ⟨s, b⟩ := two (fun y => Bg.weight 1 (1 / 4) M (x - y) *
      (size y * Bg.weight 0 (1 / 10) M y)) _ _ (size x) _ _ (size_pos x).le
      (fun y => mul_nonneg (w _ _ _ _) (mul_nonneg (size_pos y).le (w _ _ _ _)))
      hf (h0.summable M x 1 0 hM (by norm_num) (by norm_num))
      (h0.summable M x 0 0 hM (by norm_num) (by norm_num)) b1 b2
    refine ⟨s, ?_⟩
    rw [mul_assoc]
    refine pull (mul_nonneg (by have := size_pos x; positivity) (w _ _ _ _)) (b.trans_eq ?_)
    simp only [Bg.weightSum, max_def, min_def]; norm_num; ring
  · have b1 := h0.le M x 0 1 hM (by norm_num) (by norm_num)
    have b2 := h0.le M x 0 0 hM (by norm_num) (by norm_num)
    have hf : ∀ y, size (x - y) * Bg.weight 0 (1 / 4) M (x - y) *
      Bg.weight 1 (1 / 10) M y ≤
        size x * (Bg.weight 0 (1 / 4) M (x - y) * Bg.weight 1 (1 / 10) M y) +
        Bg.weight 0 (1 / 4) M (x - y) * Bg.weight 0 (1 / 10) M y := fun y => by
      have h3 := mul_le_mul_of_nonneg_right (size_sub_le x y)
        (mul_nonneg (w 0 (1 / 4) M (x - y)) (w 1 (1 / 10) M y))
      rw [← size_mul_weight 0 (1 / 10) M y]
      nlinarith
    obtain ⟨s, b⟩ := two (fun y => size (x - y) * Bg.weight 0 (1 / 4) M (x - y) *
      Bg.weight 1 (1 / 10) M y) _ _ (size x) _ _ (size_pos x).le
      (fun y => mul_nonneg (mul_nonneg (size_pos _).le (w _ _ _ _)) (w _ _ _ _))
      hf (h0.summable M x 0 1 hM (by norm_num) (by norm_num))
      (h0.summable M x 0 0 hM (by norm_num) (by norm_num)) b1 b2
    refine ⟨s, ?_⟩
    rw [mul_assoc]
    refine pull (mul_nonneg (by have := size_pos x; positivity) (w _ _ _ _)) (b.trans_eq ?_)
    simp only [Bg.weightSum, max_def, min_def]; norm_num; ring
  · have b1 := h0.le M x 2 0 hM (by norm_num) (by norm_num)
    have b2 := h0.le M x 1 0 hM (by norm_num) (by norm_num)
    have hf : ∀ y, Bg.weight 2 (1 / 4) M (x - y) *
      (size y * Bg.weight 0 (1 / 10) M y) ≤
        size x * (Bg.weight 2 (1 / 4) M (x - y) * Bg.weight 0 (1 / 10) M y) +
        Bg.weight 1 (1 / 4) M (x - y) * Bg.weight 0 (1 / 10) M y := fun y => by
      have h3 := mul_le_mul_of_nonneg_right (size_le x y)
        (mul_nonneg (w 2 (1 / 4) M (x - y)) (w 0 (1 / 10) M y))
      rw [← size_mul_weight 1 (1 / 4) M (x - y)]
      nlinarith
    obtain ⟨s, b⟩ := two (fun y => Bg.weight 2 (1 / 4) M (x - y) *
      (size y * Bg.weight 0 (1 / 10) M y)) _ _ (size x) _ _ (size_pos x).le
      (fun y => mul_nonneg (w _ _ _ _) (mul_nonneg (size_pos y).le (w _ _ _ _)))
      hf (h0.summable M x 2 0 hM (by norm_num) (by norm_num))
      (h0.summable M x 1 0 hM (by norm_num) (by norm_num)) b1 b2
    refine ⟨s, ?_⟩
    have hl : 0 ≤ Real.log (2 * M) := weightSum_nonneg hM 2
    have hp : 0 ≤ Real.log (2 * M) * size x + M := by have := size_pos x; positivity
    refine pull hp (b.trans ?_)
    simp only [Bg.weightSum, max_def, min_def]
    norm_num
    have h5 := weight_le_one (a := 0) (κ := 1 / 10) (M := M) (by norm_num) (by linarith) x
    calc _ = C₀ * (Real.log (2 * M) * size x + M) * Bg.weight 0 (1 / 10) M x := by
          norm_num; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h5
  · obtain ⟨s, b⟩ := (h1 M (1 / 40) x hM (by norm_num) (by norm_num)).1 1 0 (by norm_num)
      (by norm_num)
    have hM0 : 0 < M := by linarith
    refine tsum_le_of (fun y => mul_nonneg (inv_nonneg.2 (size_pos _).le) (w _ _ _ _))
      (fun y => ?_) (s.mul_left 2) ?_
    · have h3 := size_sub_le x y
      simp only [size] at h3
      have h4 : -(1 / 10 * ‖latticePoint y‖ / M) ≤ 1 / 20 + 1 / 20 + (-(1 / 20 *
          ‖latticePoint (x - y)‖ / M) + -(1 / 40 * ‖latticePoint y‖ / M)) := by
        have h5 : 1 ≤ M / M := by rw [div_self hM0.ne']
        have h6 : ‖latticePoint (x - y)‖ / M ≤ (M + 1 + ‖latticePoint y‖) / M := by
          gcongr; linarith
        have h7 : 1 / M ≤ 1 := by rw [div_le_one hM0]; exact hM
        have h8 : 0 ≤ ‖latticePoint y‖ / M := by positivity
        rw [add_div, add_div, div_self hM0.ne'] at h6
        simp only [mul_div_assoc]
        linarith
      have h5 : Real.exp (1 / 20 + 1 / 20) ≤ 2 := by
        rw [← Real.le_log_iff_exp_le two_pos]
        linarith [Real.one_sub_inv_le_log_of_pos (zero_lt_two (α := ℝ))]
      simp only [Bg.weight, pow_zero, div_one, pow_one, size]
      calc _ ≤ (1 + ‖latticePoint (x - y)‖)⁻¹ * (2 * (Real.exp (-(1 / 20 *
          ‖latticePoint (x - y)‖ / M)) * Real.exp (-(1 / 40 * ‖latticePoint y‖ / M)))) := by
            gcongr
            refine (Real.exp_le_exp.2 h4).trans ?_
            rw [Real.exp_add, Real.exp_add (-_)]
            gcongr
        _ = _ := by rw [div_eq_mul_inv]; ring
    · rw [tsum_mul_left]
      simp only [Bg.weightSum, max_def, min_def] at b
      norm_num at b
      have h5 := weight_le_one (a := 0) (κ := 1 / 40) (M := M) (by norm_num) hM0 x
      have h6 : C₁ * M * Bg.weight 0 (1 / 40) M x ≤ |C₁| * M := by
        calc _ ≤ |C₁| * M * Bg.weight 0 (1 / 40) M x := by
              have := w 0 (1 / 40) M x
              gcongr; exact le_abs_self _
          _ ≤ _ := mul_le_of_le_one_right (by positivity) h5
      norm_num at h6 ⊢
      nlinarith
  · obtain ⟨s, t⟩ := (h2 M (1 / 10) x hM (by norm_num) (by norm_num)).1 0 b (by norm_num) hb
    refine tsum_le_of (fun y => mul_nonneg (mul_nonneg (size_pos _).le (w _ _ _ _)) (w _ _ _ _))
      (fun y => ?_) (s.mul_left (20 * M)) ?_
    · calc _ ≤ 20 * M * Bg.weight 0 (1 / 5) M (x - y) * Bg.weight b (1 / 10) M y :=
          mul_le_mul_of_nonneg_right (size_mul_exp_le hM _) (w _ _ _ _)
        _ = _ := by ring
    · rw [tsum_mul_left]
      simp only [Nat.zero_max, Nat.zero_min] at t
      have hp : 0 ≤ M * Bg.weightSum M b * Bg.weight 0 (1 / 10) M x :=
        mul_nonneg (mul_nonneg (by linarith) (weightSum_nonneg hM b)) (w _ _ _ _)
      calc _ ≤ 20 * M * (C₂ * Bg.weightSum M b * Bg.weight 0 (1 / 10) M x) := by gcongr
        _ = 20 * C₂ * (M * Bg.weightSum M b * Bg.weight 0 (1 / 10) M x) := by ring
        _ ≤ C * (M * Bg.weightSum M b * Bg.weight 0 (1 / 10) M x) := by
          gcongr; linarith [le_abs_self C₂]
        _ = _ := by ring

end PlanarDrift.FlowMeanDot
