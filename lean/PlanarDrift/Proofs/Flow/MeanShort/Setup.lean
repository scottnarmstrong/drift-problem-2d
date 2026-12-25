module

public import PlanarDrift.Proofs.Flow.MeanShort.Apply
public import PlanarDrift.Proofs.Flow.MeanDot.Conv

/-! The data for the third bound of Lemma 7.6 for short bonds, and the sums over `ℤ²` which occur
(`docs/mean-resolvent.md`, second part). All constants are below one number `F`. -/

public section

open Filter Topology

namespace PlanarDrift.FlowMeanShort

open FlowBonds FlowMeanDot

/-- A convergent sum with a bound. -/
@[expose] def SumLe (f : (Fin 2 → ℤ) → ℝ) (B : ℝ) : Prop := ∃ S, HasSum f S ∧ S ≤ B

namespace SumLe

variable {f g : (Fin 2 → ℤ) → ℝ} {B B' c : ℝ}

theorem of (h : Summable f ∧ ∑' y, f y ≤ B) : SumLe f B := ⟨_, h.1.hasSum, h.2⟩

theorem add (h : SumLe f B) (h' : SumLe g B') : SumLe (fun y => f y + g y) (B + B') := by
  obtain ⟨S, h1, h2⟩ := h
  obtain ⟨S', h1', h2'⟩ := h'
  exact ⟨_, h1.add h1', add_le_add h2 h2'⟩

theorem mul (h : SumLe f B) (hc : 0 ≤ c) : SumLe (fun y => c * f y) (c * B) := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨_, h1.mul_left c, mul_le_mul_of_nonneg_left h2 hc⟩

theorem le (h : SumLe f B) (hB : B ≤ B') : SumLe f B' := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨S, h1, h2.trans hB⟩

theorem mono (h : SumLe g B) (h0 : ∀ y, 0 ≤ f y) (hf : ∀ y, f y ≤ g y) : SumLe f B := by
  obtain ⟨S, h1, h2⟩ := h
  exact .of (tsum_le_of h0 hf h1.summable (h1.tsum_eq.trans_le h2))

/-- The bound for a sum of data. -/
theorem osc_le {ℓ : ℝ} {p : (Fin 2 → ℤ) → LocalSpace ℓ} {S : LocalSpace ℓ} (h : SumLe f B)
    (hS : HasSum p S) (hp : ∀ y, (p y).osc ≤ f y) : S.osc ≤ B := by
  obtain ⟨s, h1, h2⟩ := h
  exact (osc_hasSum_le hS hp h1).trans h2

end SumLe

/-- The sums over `ℤ²`, with the constant `F`; the exponents are `1/4` at `x - y` and `1/10` at
`y`. -/
structure Sums (F M : ℝ) : Prop where
  s11 : ∀ x, SumLe (fun y => Bg.weight 1 (1 / 4) M (x - y) * Bg.weight 1 (1 / 10) M y)
    (F * M * Bg.weight 1 (1 / 10) M x)
  s12 : ∀ x, SumLe (fun y => Bg.weight 1 (1 / 4) M (x - y) * Bg.weight 2 (1 / 10) M y)
    (F ^ 2 * Bg.weight 1 (1 / 10) M x)
  s21 : ∀ x, SumLe (fun y => Bg.weight 2 (1 / 4) M (x - y) * Bg.weight 1 (1 / 10) M y)
    (F ^ 2 * Bg.weight 1 (1 / 10) M x)
  s10 : ∀ x, SumLe (fun y => Bg.weight 1 (1 / 4) M (x - y) * Bg.weight 0 (1 / 10) M y)
    (F * M * Bg.weight 0 (1 / 10) M x)
  s01 : ∀ x, SumLe (fun y => Bg.weight 0 (1 / 4) M (x - y) * Bg.weight 1 (1 / 10) M y)
    (F * M * Bg.weight 0 (1 / 10) M x)
  g1 : ∀ x, SumLe (fun y => size (x - y) * Bg.weight 0 (1 / 4) M (x - y) *
    Bg.weight 1 (1 / 10) M y) (F * M ^ 2 * Bg.weight 0 (1 / 10) M x)
  g2 : ∀ x, SumLe (fun y => size (x - y) * Bg.weight 0 (1 / 4) M (x - y) *
    Bg.weight 2 (1 / 10) M y) (F ^ 2 * M * Bg.weight 0 (1 / 10) M x)
  sec : ∀ x, SumLe (fun y => Bg.weight 2 (1 / 4) M (x - y) * (size y * Bg.weight 0 (1 / 10) M y))
    ((F ^ 2 * size x + F * M) * Bg.weight 0 (1 / 10) M x)
  crude : ∀ x, SumLe (fun y => Bg.weight 1 (1 / 4) M (x - y) *
    (size y * Bg.weight 0 (1 / 10) M y)) (F * (M * size x + M ^ 2) * Bg.weight 0 (1 / 10) M x)
  t1 : SumLe (Bg.weight 1 (1 / 10) M) (F * M)
  t2 : SumLe (Bg.weight 2 (1 / 10) M) (F ^ 2)

theorem sums_of {C₀ F M : ℝ} (h : SumConst C₀) (hF : C₀ ≤ F) (hM : 1 ≤ M)
    (hl : Real.log (2 * M) ≤ F) : Sums F M := by
  have c0 := h.one_le
  have w := weight_nonneg
  have hM0 : 0 ≤ M := by linarith
  have hF0 : 0 ≤ F := by linarith
  have ws0 : Bg.weightSum M 0 = M ^ 2 := rfl
  have ws1 : Bg.weightSum M 1 = M := rfl
  have ws2 : Bg.weightSum M 2 = Real.log (2 * M) := rfl
  have l0 : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  have cl : C₀ * Real.log (2 * M) ≤ F ^ 2 := by rw [sq]; gcongr
  have cv : ∀ x a b, a ≤ 2 → b ≤ 2 → SumLe (fun y => Bg.weight a (1 / 4) M (x - y) *
      Bg.weight b (1 / 10) M y) (C₀ * Bg.weightSum M (max a b) *
        Bg.weight (min a b) (1 / 10) M x) := fun x a b ha hb =>
    .of ⟨h.conv.summable M x a b hM ha hb, h.conv.le M x a b hM ha hb⟩
  refine ⟨fun x => (cv x 1 1 ?_ ?_).le ?_, fun x => (cv x 1 2 ?_ ?_).le ?_,
    fun x => (cv x 2 1 ?_ ?_).le ?_, fun x => (cv x 1 0 ?_ ?_).le ?_,
    fun x => (cv x 0 1 ?_ ?_).le ?_, fun x => (SumLe.of (h.growth M x 1 hM (by norm_num))).le ?_,
    fun x => (SumLe.of (h.growth M x 2 hM le_rfl)).le ?_, fun x => ?_,
    fun x => (SumLe.of (h.crude M x hM)).le ?_,
    (SumLe.of ⟨h.conv.summable_one M 1 hM, h.conv.sum_le M 1 hM⟩).le ?_,
    (SumLe.of ⟨h.conv.summable_one M 2 hM, h.conv.sum_le M 2 hM⟩).le ?_⟩
  all_goals try norm_num
  · have := w 1 (1 / 10) M x
    rw [ws1]; gcongr
  · have := w 1 (1 / 10) M x
    rw [ws2]; gcongr
  · have := w 1 (1 / 10) M x
    rw [ws2]; gcongr
  · have := w 0 (1 / 10) M x
    rw [ws1]; gcongr
  · have := w 0 (1 / 10) M x
    rw [ws1]; gcongr
  · have := w 0 (1 / 10) M x
    rw [ws1, mul_assoc C₀, ← sq]; gcongr
  · have := w 0 (1 / 10) M x
    rw [ws2]
    refine mul_le_mul_of_nonneg_right ?_ this
    calc _ = C₀ * Real.log (2 * M) * M := by ring
      _ ≤ _ := by gcongr
  · have hx := (size_pos x).le
    refine (((cv x 2 0 le_rfl (by norm_num)).mul hx).add (cv x 1 0 (by norm_num)
      (by norm_num))).le (B' := (F ^ 2 * size x + F * M) * Bg.weight 0 (1 / 10) M x) ?_
      |>.mono (fun y => mul_nonneg (w _ _ _ _) (mul_nonneg (size_pos y).le (w _ _ _ _)))
        fun y => ?_
    · have := w 0 (1 / 10) M x
      norm_num
      rw [ws2, ws1]
      calc _ = (C₀ * Real.log (2 * M) * size x + C₀ * M) * Bg.weight 0 (1 / 10) M x := by ring
        _ ≤ _ := by gcongr
    · have h3 := mul_le_mul_of_nonneg_right (size_le x y)
        (mul_nonneg (w 2 (1 / 4) M (x - y)) (w 0 (1 / 10) M y))
      rw [← size_mul_weight 1 (1 / 4) M (x - y)]
      nlinarith
  · have := w 0 (1 / 10) M x
    have := (size_pos x).le
    gcongr
  · rw [ws1]; gcongr
  · rw [ws2]; exact cl

/-- The data at two lengths. `G = γR`, `N = γ𝖱̄`, and `N = G + U`. -/
structure Data {ℓ : ℝ} (F K M a : ℝ) (I : SourceSpace →L[ℝ] ℝ) (ρ : SourceSpace → SourceSpace)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace)
    (R R' G G' N N' U U' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (α α' β β' : (Fin 2 → ℤ) → Fin 2 → ℝ)
    (Γ Γ' Ξ Ξ' : (Fin 2 → ℤ) → SourceSpace → Fin 2 → ℝ) : Prop extends Corr F a I ρ T where
  K_ge : 1 ≤ K
  M_ge : 1 ≤ M
  M_le : M ≤ F * K
  small : 200 * F ^ 12 * (a * K) ≤ 1
  sums : Sums F M
  pairR : Pair F K M I ρ R R' α α' Γ Γ'
  pairG : Pair F K M I ρ G G' β β' Ξ Ξ'
  N_eq : ∀ z v, N z v = G z v + U z v
  N_eq' : ∀ z v, N' z v = G' z v + U' z v
  eqU : ∀ x u, HasSum (fun y => G (x - y) (T (N y u))) (U x u)
  eqU' : ∀ x u, HasSum (fun y => G' (x - y) (T (N' y u))) (U' x u)
  init : ∃ t₀, 0 ≤ t₀ ∧ ∀ z u, (U z u).osc ≤ t₀ * Bg.weight 1 (1 / 10) M z * ‖u‖ ∧
    (U' z u).osc ≤ t₀ * Bg.weight 1 (1 / 10) M z * ‖u‖

end PlanarDrift.FlowMeanShort
