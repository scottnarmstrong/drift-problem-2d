module

public import PlanarDrift.Proofs.Bg.Lattice.Sum

/-! Proof of `Bg.LatticeConv.Stmt` (node `b.s7.latticesums`; §7.5, §7.6):
convolutions of two weights on `ℤ²`, from the sums of one weight.

With `u + v = x`, `A = 1+|u|`, `B = 1+|v|` and `M = max a b`, `m = min a b`, one has
`A^{-a} B^{-b} ≤ (2/(1+|x|))^m (A^{-M} + B^{-M})`, and `e^{-t|u|} B^{-M}` is at most the sum of the
weights with the exponent `M` at `u` and at `v`. -/

public section

namespace PlanarDrift

namespace LatticeBg

private lemma latticePoint_sub_norm_le (x y : Fin 2 → ℤ) :
    ‖latticePoint x‖ ≤ ‖latticePoint (x - y)‖ + ‖latticePoint y‖ := by
  have h : latticePoint x = latticePoint (x - y) + latticePoint y := by
    ext i
    simp [latticePoint]
  rw [h]
  exact norm_add_le _ _

/-- The splitting of the two denominators, in the case `A ≤ B`. -/
private lemma split_of_le {a b : ℕ} {A B X : ℝ} (hA : 1 ≤ A) (hX : 0 < X) (hAB : A ≤ B)
    (hXB : X ≤ 2 * B) :
    1 / (A ^ a * B ^ b) ≤ 2 ^ min a b / X ^ min a b * (1 / A ^ max a b) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have key : X ^ min a b * A ^ max a b ≤ 2 ^ min a b * (A ^ a * B ^ b) := by
    have h1 : X ^ min a b ≤ 2 ^ min a b * B ^ min a b := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hX.le hXB _
    have h2 : B ^ min a b * A ^ max a b ≤ A ^ a * B ^ b := by
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        calc B ^ a * A ^ (a + d) = (A ^ a * B ^ a) * A ^ d := by rw [pow_add]; ring
          _ ≤ (A ^ a * B ^ a) * B ^ d := by gcongr
          _ = A ^ a * B ^ (a + d) := by rw [pow_add]; ring
      · rw [min_eq_right h, max_eq_left h, mul_comm]
    calc X ^ min a b * A ^ max a b ≤ (2 ^ min a b * B ^ min a b) * A ^ max a b := by gcongr
      _ = 2 ^ min a b * (B ^ min a b * A ^ max a b) := by ring
      _ ≤ 2 ^ min a b * (A ^ a * B ^ b) := by gcongr
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact key

private lemma split_denominators {a b : ℕ} {A B X : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hX : 0 < X)
    (hXAB : X ≤ A + B) :
    1 / (A ^ a * B ^ b) ≤
      2 ^ min a b / X ^ min a b * (1 / A ^ max a b + 1 / B ^ max a b) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  rw [mul_add]
  rcases le_total A B with h | h
  · refine (split_of_le hA hX h (by linarith)).trans (le_add_of_nonneg_right (by positivity))
  · have := split_of_le (a := b) (b := a) hB hX h (by linarith)
    rw [min_comm, max_comm, mul_comm (B ^ b)] at this
    exact this.trans (le_add_of_nonneg_left (by positivity))

/-- `e^{-t|u|} (1+|v|)^{-M}` is at most the sum of the two weights with the exponent `M`. -/
private lemma exp_div_le {t p q : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (M : ℕ) :
    Real.exp (-(t * p)) / (1 + q) ^ M ≤
      Real.exp (-(t * p)) / (1 + p) ^ M + Real.exp (-(t * q)) / (1 + q) ^ M := by
  rcases le_total p q with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    gcongr
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    gcongr

/-- The exponential of the two weights: the decay of the second one is moved to `x`. -/
private lemma exp_move {c κ K p q s : ℝ} (hK : 0 < K) (hκ : 0 ≤ κ) (hκc : κ ≤ c / 2)
    (hp : 0 ≤ p) (hs : s ≤ p + q) :
    Real.exp (-(c * p / K)) * Real.exp (-(κ * q / K)) ≤
      Real.exp (-(κ * s / K)) * Real.exp (-(c / 2 / K * p)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 : κ * s ≤ κ * (p + q) := mul_le_mul_of_nonneg_left hs hκ
  have h2 : κ * p ≤ c / 2 * p := mul_le_mul_of_nonneg_right hκc hp
  have h3 : κ * s + c / 2 * p ≤ c * p + κ * q := by linarith
  have h4 := div_le_div_of_nonneg_right h3 hK.le
  have e1 : -(c * p / K) + -(κ * q / K) = -((c * p + κ * q) / K) := by ring
  have e2 : -(κ * s / K) + -(c / 2 / K * p) = -((κ * s + c / 2 * p) / K) := by ring
  rw [e1, e2]
  exact neg_le_neg h4

private lemma weight_eq (a : ℕ) (t K : ℝ) (x : Fin 2 → ℤ) :
    Bg.weight a t K x =
      Real.exp (-(t / K * ‖latticePoint x‖)) / (1 + ‖latticePoint x‖) ^ a := by
  unfold Bg.weight
  rw [div_mul_eq_mul_div]

/-- One term of the convolution. -/
private lemma conv_term {a b : ℕ} {c κ K E : ℝ} (hc : 0 < c) (hK : 0 < K) (hκ : 0 ≤ κ)
    (hκc : κ ≤ c / 2) (x y : Fin 2 → ℤ) (hE : 0 ≤ E) {N : ℕ}
    (hsplit : 1 / ((1 + ‖latticePoint (x - y)‖) ^ a * (1 + ‖latticePoint y‖) ^ b) ≤
      E * (1 / (1 + ‖latticePoint (x - y)‖) ^ N + 1 / (1 + ‖latticePoint y‖) ^ N)) :
    Bg.weight a c K (x - y) * Bg.weight b κ K y ≤
      E * Real.exp (-(κ * ‖latticePoint x‖ / K)) *
        (2 * Bg.weight N (c / 2) K (x - y) + Bg.weight N (c / 2) K y) := by
  have htri := latticePoint_sub_norm_le x y
  set p := ‖latticePoint (x - y)‖ with hp
  set q := ‖latticePoint y‖ with hq
  set s := ‖latticePoint x‖ with hs
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have ht : 0 ≤ c / 2 / K := by positivity
  rw [weight_eq N (c / 2) K (x - y), weight_eq N (c / 2) K y, ← hp, ← hq]
  unfold Bg.weight
  rw [← hp, ← hq]
  set e := Real.exp (-(c / 2 / K * p)) with he
  have he0 : 0 < e := Real.exp_pos _
  have h1 : Real.exp (-(c * p / K)) / (1 + p) ^ a * (Real.exp (-(κ * q / K)) / (1 + q) ^ b) =
      (Real.exp (-(c * p / K)) * Real.exp (-(κ * q / K))) * (1 / ((1 + p) ^ a * (1 + q) ^ b)) := by
    rw [div_mul_div_comm, mul_one_div]
  have h2 : e / (1 + q) ^ N ≤
      e / (1 + p) ^ N + Real.exp (-(c / 2 / K * q)) / (1 + q) ^ N := exp_div_le ht hp0 hq0 N
  rw [h1]
  calc Real.exp (-(c * p / K)) * Real.exp (-(κ * q / K)) * (1 / ((1 + p) ^ a * (1 + q) ^ b))
      ≤ Real.exp (-(κ * s / K)) * e * (E * (1 / (1 + p) ^ N + 1 / (1 + q) ^ N)) :=
        mul_le_mul (exp_move hK hκ hκc hp0 htri) hsplit (by positivity) (by positivity)
    _ = E * Real.exp (-(κ * s / K)) * (e / (1 + p) ^ N + e / (1 + q) ^ N) := by ring
    _ ≤ E * Real.exp (-(κ * s / K)) *
          (2 * (e / (1 + p) ^ N) + Real.exp (-(c / 2 / K * q)) / (1 + q) ^ N) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hE (Real.exp_pos _).le)
        linarith

/-- A function on `ℤ²` below `P (2 w(x-y) + w(y))`, with `w` summable. -/
private lemma tsum_le_of_two {F w : (Fin 2 → ℤ) → ℝ} {P S : ℝ} (x : Fin 2 → ℤ) (hF : ∀ y, 0 ≤ F y)
    (hP : 0 ≤ P) (hw : Summable w) (hS : ∑' y, w y ≤ S)
    (h : ∀ y, F y ≤ P * (2 * w (x - y) + w y)) :
    Summable F ∧ ∑' y, F y ≤ P * (3 * S) := by
  have h1 : HasSum (fun y => w (x - y)) (∑' y, w y) := (Equiv.subLeft x).hasSum_iff.2 hw.hasSum
  have h2 : HasSum (fun y => P * (2 * w (x - y) + w y)) (P * (2 * ∑' y, w y + ∑' y, w y)) :=
    ((h1.mul_left 2).add hw.hasSum).mul_left P
  have hs : Summable F := h2.summable.of_nonneg_of_le hF h
  refine ⟨hs, ((hs.tsum_le_tsum h h2.summable).trans_eq h2.tsum_eq).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) hP

lemma weightSum_nonneg {K : ℝ} (hK : 1 ≤ K) (M : ℕ) : 0 ≤ Bg.weightSum K M := by
  match M with
  | 0 => exact sq_nonneg K
  | 1 => exact zero_le_one.trans hK
  | 2 => exact Real.log_nonneg (by linarith)
  | _ + 3 => exact zero_le_one

end LatticeBg

open LatticeBg in
/-- `b.s7.latticesums`: convolutions of two weights. -/
theorem Bg.LatticeConv.proof : Bg.LatticeConv.Stmt := by
  intro c hc
  obtain ⟨C₀, hC₀⟩ := Bg.LatticeSum.proof (c / 2) (by positivity)
  set C₁ : ℝ := max C₀ 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  refine ⟨12 * C₁, fun K κ x hK hκ hκc => ?_⟩
  have hK0 : 0 < K := by linarith
  have hsum : ∀ M, Summable (Bg.weight M (c / 2) K) ∧
      ∑' y, Bg.weight M (c / 2) K y ≤ C₁ * Bg.weightSum K M := by
    intro M
    refine ⟨(hC₀ K M hK).1, (hC₀ K M hK).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (weightSum_nonneg hK M)
  have hF : ∀ (a b : ℕ) (y : Fin 2 → ℤ), 0 ≤ Bg.weight a c K (x - y) * Bg.weight b κ K y := by
    intro a b y
    unfold Bg.weight
    positivity
  have htri : ∀ y : Fin 2 → ℤ, 1 + ‖latticePoint x‖ ≤
      (1 + ‖latticePoint (x - y)‖) + (1 + ‖latticePoint y‖) := by
    intro y
    have := latticePoint_sub_norm_le x y
    linarith
  have hA : ∀ z : Fin 2 → ℤ, 1 ≤ 1 + ‖latticePoint z‖ := fun z =>
    le_add_of_nonneg_right (norm_nonneg _)
  have hX : 0 < 1 + ‖latticePoint x‖ := by positivity
  refine ⟨fun a b ha hb => ?_, ?_⟩
  · set E : ℝ := 2 ^ min a b / (1 + ‖latticePoint x‖) ^ min a b with hE
    have hE0 : 0 ≤ E := by positivity
    have hterm := fun y => conv_term (a := a) (b := b) hc hK0 hκ hκc x y hE0
      (N := max a b) (split_denominators (hA _) (hA _) hX (htri y))
    obtain ⟨h1, h2⟩ := tsum_le_of_two x (hF a b)
      (mul_nonneg hE0 (Real.exp_pos (-(κ * ‖latticePoint x‖ / K))).le)
      (hsum (max a b)).1 (hsum (max a b)).2 hterm
    refine ⟨h1, h2.trans ?_⟩
    have h4 : (2 : ℝ) ^ min a b ≤ 4 := by
      calc (2 : ℝ) ^ min a b ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two (by omega)
        _ = 4 := by norm_num
    have hws := weightSum_nonneg hK (max a b)
    have e : E * Real.exp (-(κ * ‖latticePoint x‖ / K)) * (3 * (C₁ * Bg.weightSum K (max a b))) =
        (3 * 2 ^ min a b) * C₁ * Bg.weightSum K (max a b) * Bg.weight (min a b) κ K x := by
      rw [hE]; unfold Bg.weight; ring
    rw [e]
    have hw : 0 ≤ Bg.weight (min a b) κ K x := by unfold Bg.weight; positivity
    gcongr
    linarith
  · have hsplit : ∀ y : Fin 2 → ℤ,
        1 / ((1 + ‖latticePoint (x - y)‖) ^ 1 * (1 + ‖latticePoint y‖) ^ 1) ≤
          1 / 2 * (1 / (1 + ‖latticePoint (x - y)‖) ^ 2 + 1 / (1 + ‖latticePoint y‖) ^ 2) := by
      intro y
      rw [pow_one, pow_one, ← one_div_mul_one_div, ← one_div_pow, ← one_div_pow]
      nlinarith [sq_nonneg (1 / (1 + ‖latticePoint (x - y)‖) - 1 / (1 + ‖latticePoint y‖))]
    have hterm := fun y => conv_term (a := 1) (b := 1) hc hK0 hκ hκc x y
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (N := 2) (hsplit y)
    obtain ⟨_, h2⟩ := tsum_le_of_two x (hF 1 1)
      (mul_nonneg (by norm_num) (Real.exp_pos (-(κ * ‖latticePoint x‖ / K))).le)
      (hsum 2).1 (hsum 2).2 hterm
    refine h2.trans ?_
    have hlog : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
    have e : 1 / 2 * Real.exp (-(κ * ‖latticePoint x‖ / K)) * (3 * (C₁ * Bg.weightSum K 2)) =
        (3 / 2) * C₁ * Real.log (2 * K) * Bg.weight 0 κ K x := by
      change _ * (3 * (C₁ * Real.log (2 * K))) = _
      unfold Bg.weight
      rw [pow_zero, div_one]
      ring
    rw [e]
    have hw : 0 ≤ Bg.weight 0 κ K x := by unfold Bg.weight; positivity
    gcongr
    norm_num

end PlanarDrift
