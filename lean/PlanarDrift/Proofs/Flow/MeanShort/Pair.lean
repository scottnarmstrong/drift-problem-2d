module

public import PlanarDrift.Proofs.Flow.MeanDot.Free

/-! The bounds of a bond at two lengths, with the expansions of the first and of the second order
(`docs/mean-resolvent.md`, second part, "Bonds at a distance"). -/

public section

namespace PlanarDrift.FlowMeanShort

open FlowBonds FlowMeanDot

/-- The linear function with the coefficients `c`, as a datum. -/
@[expose] noncomputable def lin (ℓ : ℝ) (c : Fin 2 → ℝ) : LocalSpace ℓ :=
  ∑ j, c j • LocalSpace.coord ℓ j

theorem lin_smul {ℓ : ℝ} (a : ℝ) (c : Fin 2 → ℝ) : lin ℓ (fun j => a * c j) = a • lin ℓ c := by
  simp only [lin, mul_smul, Finset.smul_sum]

theorem lin_sub {ℓ : ℝ} (c d : Fin 2 → ℝ) : lin ℓ (fun j => c j - d j) = lin ℓ c - lin ℓ d := by
  simp only [lin, sub_smul, Finset.sum_sub_distrib]

theorem lin_neg {ℓ : ℝ} (c : Fin 2 → ℝ) : lin ℓ (fun j => -c j) = -lin ℓ c := by
  simp only [lin, neg_smul, Finset.sum_neg_distrib]

theorem osc_lin_le {ℓ F b : ℝ} (hF : ∀ j, (LocalSpace.coord ℓ j).osc ≤ F) {c : Fin 2 → ℝ}
    (hc : ∀ j, |c j| ≤ b) : (lin ℓ c).osc ≤ 2 * (b * F) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hc 0)
  refine (osc_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => b * F) fun j _ => ?_).trans_eq
    (by simp))
  exact (osc_smul_le _ _).trans (mul_le_mul (hc j) (hF j) (osc_nonneg _) hb)

/-- A bond at two lengths: `Q` at `K` and `Q'` at `K'`; `α`, `α'` are the coefficients of the linear
functions for a general source. -/
structure PairOne {ℓ : ℝ} (F K M : ℝ) (I : SourceSpace →L[ℝ] ℝ)
    (Q Q' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (α α' : (Fin 2 → ℤ) → Fin 2 → ℝ) :
    Prop where
  osc : ∀ z v, (Q z v).osc ≤ F * Bg.weight 1 (1 / 4) M z * ‖v‖
  osc' : ∀ z v, (Q' z v).osc ≤ F * Bg.weight 1 (1 / 4) M z * ‖v‖
  sub : ∀ z v, (Q' z v - Q z v).osc ≤
    F * (K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 4) M z) * ‖v‖
  exp : ∀ z v, (Q z v - I v • lin ℓ (α z)).osc ≤ F * Bg.weight 2 (1 / 4) M z * ‖v‖
  exp' : ∀ z v, (Q' z v - I v • lin ℓ (α' z)).osc ≤ F * Bg.weight 2 (1 / 4) M z * ‖v‖
  sub_exp : ∀ z v, (Q' z v - Q z v - I v • lin ℓ (fun j => α' z j - α z j)).osc ≤
    F * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 4) M z * ‖v‖
  slope : ∀ z j, |α z j| ≤ F * Bg.weight 1 (1 / 4) M z
  slope' : ∀ z j, |α' z j| ≤ F * Bg.weight 1 (1 / 4) M z
  slope_sub : ∀ z j, |α' z j - α z j| ≤ F * (K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 4) M z)
  odd : ∀ z j, α (-z) j = -α z j
  odd' : ∀ z j, α' (-z) j = -α' z j
  shift : ∀ x y : Fin 2 → ℤ, ‖x‖ ≤ ℓ → ∀ j, |α (x - y) j - α (-y) j| ≤ F * (size y)⁻¹ ^ 2
  shift_sub : ∀ x y : Fin 2 → ℤ, ‖x‖ ≤ ℓ → ∀ j,
    |(α' (x - y) j - α (x - y) j) - (α' (-y) j - α (-y) j)| ≤ F * (K ^ 2)⁻¹

/-- The expansion of the second order: `Γ`, `Γ'` are the coefficients of the linear functions for an
odd source; `ρ` is the reflection. -/
structure PairTwo {ℓ : ℝ} (F K : ℝ) (ρ : SourceSpace → SourceSpace)
    (Q Q' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (Γ Γ' : (Fin 2 → ℤ) → SourceSpace → Fin 2 → ℝ) : Prop where
  third : ∀ z q, ρ q = -q → (Q z q - lin ℓ (Γ z q)).osc ≤ F * (size z)⁻¹ ^ 3 * ‖q‖
  third' : ∀ z q, ρ q = -q → (Q' z q - lin ℓ (Γ' z q)).osc ≤ F * (size z)⁻¹ ^ 3 * ‖q‖
  third_sub : ∀ z q, ρ q = -q → (Q' z q - Q z q - lin ℓ (fun j => Γ' z q j - Γ z q j)).osc ≤
    F * (K ^ 2)⁻¹ * (size z)⁻¹ * ‖q‖
  sec : ∀ z q, ρ q = -q → ∀ j, |Γ z q j| ≤ F * (size z)⁻¹ ^ 2 * ‖q‖
  sec' : ∀ z q, ρ q = -q → ∀ j, |Γ' z q j| ≤ F * (size z)⁻¹ ^ 2 * ‖q‖
  sec_sub : ∀ z q, ρ q = -q → ∀ j, |Γ' z q j - Γ z q j| ≤ F * (K ^ 2)⁻¹ * ‖q‖
  sec_even : ∀ z q, ρ q = -q → ∀ j, Γ (-z) q j = Γ z q j
  sec_even' : ∀ z q, ρ q = -q → ∀ j, Γ' (-z) q j = Γ' z q j
  sec_shift : ∀ x y : Fin 2 → ℤ, ‖x‖ ≤ ℓ → ∀ q, ρ q = -q → ∀ j,
    |Γ (x - y) q j - Γ (-y) q j| ≤ F * (size y)⁻¹ ^ 3 * ‖q‖
  sec_shift_sub : ∀ x y : Fin 2 → ℤ, ‖x‖ ≤ ℓ → ∀ q, ρ q = -q → ∀ j,
    |(Γ' (x - y) q j - Γ (x - y) q j) - (Γ' (-y) q j - Γ (-y) q j)| ≤
      F * (K ^ 2)⁻¹ * (size y)⁻¹ * ‖q‖

/-- All bounds of a bond at two lengths. -/
structure Pair {ℓ : ℝ} (F K M : ℝ) (I : SourceSpace →L[ℝ] ℝ) (ρ : SourceSpace → SourceSpace)
    (Q Q' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (α α' : (Fin 2 → ℤ) → Fin 2 → ℝ)
    (Γ Γ' : (Fin 2 → ℤ) → SourceSpace → Fin 2 → ℝ) : Prop
    extends PairOne F K M I Q Q' α α', PairTwo F K ρ Q Q' Γ Γ'

theorem inv_size (z : Fin 2 → ℤ) : 0 < (size z)⁻¹ ∧ (size z)⁻¹ ≤ 1 :=
  ⟨inv_pos.2 (size_pos z), inv_le_one_of_one_le₀ (one_le_size z)⟩

/-- The multiples of a bond, with coefficients which differ by at most `K⁻²`. -/
theorem Pair.smul {ℓ F K M c c' : ℝ} {I : SourceSpace →L[ℝ] ℝ} {ρ : SourceSpace → SourceSpace}
    {Q Q' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {α α' : (Fin 2 → ℤ) → Fin 2 → ℝ}
    {Γ Γ' : (Fin 2 → ℤ) → SourceSpace → Fin 2 → ℝ} (h : Pair F K M I ρ Q Q' α α' Γ Γ')
    (hF : 0 ≤ F) (hM : 0 < M) (hc : |c| ≤ 1) (hc' : |c'| ≤ 1) (hcc : |c' - c| ≤ (K ^ 2)⁻¹) :
    Pair (2 * F) K M I ρ (fun z => c • Q z) (fun z => c' • Q' z) (fun z j => c * α z j)
      (fun z j => c' * α' z j) (fun z q j => c * Γ z q j) (fun z q j => c' * Γ' z q j) := by
  have hk : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have w := weight_nonneg
  have dbl : ∀ {t X Y : ℝ}, t ≤ F * X * Y → 0 ≤ X → 0 ≤ Y → t ≤ 2 * F * X * Y :=
    fun {t X Y} ht hX hY => ht.trans (by
      have : 0 ≤ F * X * Y := by positivity
      linarith)
  have dbl' : ∀ {t X : ℝ}, t ≤ F * X → 0 ≤ X → t ≤ 2 * F * X :=
    fun {t X} ht hX => ht.trans (by
      have : 0 ≤ F * X := by positivity
      linarith)
  have one : ∀ {a : ℝ}, |a| ≤ 1 → ∀ {t b : ℝ}, |t| ≤ b → |a * t| ≤ b := fun {a} ha {t b} ht => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg t) ha).trans ht
  -- the difference of two products
  have two : ∀ {s t b d : ℝ}, |t - s| ≤ b → |s| ≤ d → |c' * t - c * s| ≤ b + (K ^ 2)⁻¹ * d :=
    fun {s t b d} h1 h2 => by
      rw [show c' * t - c * s = c' * (t - s) + (c' - c) * s by ring]
      refine (abs_add_le _ _).trans (add_le_add (one hc' h1) ?_)
      rw [abs_mul]; exact mul_le_mul hcc h2 (abs_nonneg _) hk
  have twoo : ∀ {s t : LocalSpace ℓ} {b d : ℝ}, (t - s).osc ≤ b → s.osc ≤ d →
      (c' • t - c • s).osc ≤ b + (K ^ 2)⁻¹ * d := fun {s t b d} h1 h2 => by
    rw [show c' • t - c • s = c' • (t - s) + (c' - c) • s by module]
    refine (osc_add_le _ _).trans (add_le_add (osc_smul_le_of hc' h1) ?_)
    exact (osc_smul_le _ _).trans (mul_le_mul hcc h2 (osc_nonneg _) hk)
  have w10 : ∀ (a : ℕ) z, Bg.weight a (1 / 4) M z ≤ Bg.weight 0 (1 / 4) M z := fun a z =>
    weight_mono (Nat.zero_le a) (by norm_num) le_rfl hM le_rfl z
  have ws : ∀ (a : ℕ) z, Bg.weight a (1 / 4) M z ≤ size z * Bg.weight 0 (1 / 4) M z := fun a z =>
    (w10 a z).trans (le_mul_of_one_le_left (w _ _ _ _) (one_le_size z))
  have s0 : ∀ z, 0 ≤ (size z)⁻¹ := fun z => (inv_size z).1.le
  have s1 : ∀ z, (size z)⁻¹ ≤ 1 := fun z => (inv_size z).2
  have hs : ∀ z, 0 ≤ size z := fun z => (size_pos z).le
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun z v => dbl (osc_smul_le_of hc (h.osc z v)) (w _ _ _ _) (norm_nonneg v)
  · exact fun z v => dbl (osc_smul_le_of hc' (h.osc' z v)) (w _ _ _ _) (norm_nonneg v)
  · intro z v
    refine (twoo (h.sub z v) (h.osc z v)).trans ?_
    have := ws 1 z
    calc _ ≤ F * (K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 4) M z) * ‖v‖ +
          (K ^ 2)⁻¹ * (F * (size z * Bg.weight 0 (1 / 4) M z) * ‖v‖) := by gcongr
      _ = _ := by ring
  · intro z v
    have e : (c • Q z) v - I v • lin ℓ (fun j => c * α z j) =
        c • (Q z v - I v • lin ℓ (α z)) := by rw [lin_smul, smul_apply]; module
    rw [e]
    exact dbl (osc_smul_le_of hc (h.exp z v)) (w _ _ _ _) (norm_nonneg v)
  · intro z v
    have e : (c' • Q' z) v - I v • lin ℓ (fun j => c' * α' z j) =
        c' • (Q' z v - I v • lin ℓ (α' z)) := by rw [lin_smul, smul_apply]; module
    rw [e]
    exact dbl (osc_smul_le_of hc' (h.exp' z v)) (w _ _ _ _) (norm_nonneg v)
  · intro z v
    have e : (c' • Q' z) v - (c • Q z) v - I v • lin ℓ (fun j => c' * α' z j - c * α z j) =
        c' • (Q' z v - I v • lin ℓ (α' z)) - c • (Q z v - I v • lin ℓ (α z)) := by
      rw [lin_sub, lin_smul, lin_smul, smul_apply, smul_apply]; module
    rw [e]
    have h1 := h.sub_exp z v
    rw [lin_sub, show Q' z v - Q z v - I v • (lin ℓ (α' z) - lin ℓ (α z)) =
      (Q' z v - I v • lin ℓ (α' z)) - (Q z v - I v • lin ℓ (α z)) by module] at h1
    refine (twoo h1 (h.exp z v)).trans ?_
    have := w10 2 z
    calc _ ≤ F * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 4) M z * ‖v‖ +
          (K ^ 2)⁻¹ * (F * Bg.weight 0 (1 / 4) M z * ‖v‖) := by gcongr
      _ = _ := by ring
  · exact fun z j => dbl' (one hc (h.slope z j)) (w _ _ _ _)
  · exact fun z j => dbl' (one hc' (h.slope' z j)) (w _ _ _ _)
  · intro z j
    refine (two (h.slope_sub z j) (h.slope z j)).trans ?_
    have := ws 1 z
    calc _ ≤ F * (K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 4) M z) +
          (K ^ 2)⁻¹ * (F * (size z * Bg.weight 0 (1 / 4) M z)) := by gcongr
      _ = _ := by ring
  · exact fun z j => by rw [h.odd]; ring
  · exact fun z j => by rw [h.odd']; ring
  · intro x y hx j
    rw [← mul_sub]
    exact dbl' (one hc (h.shift x y hx j)) (pow_nonneg (s0 y) 2)
  · intro x y hx j
    have h1 := h.shift_sub x y hx j
    rw [show (α' (x - y) j - α (x - y) j) - (α' (-y) j - α (-y) j) =
      (α' (x - y) j - α' (-y) j) - (α (x - y) j - α (-y) j) by ring] at h1
    rw [show (c' * α' (x - y) j - c * α (x - y) j) - (c' * α' (-y) j - c * α (-y) j) =
      c' * (α' (x - y) j - α' (-y) j) - c * (α (x - y) j - α (-y) j) by ring]
    refine (two h1 (h.shift x y hx j)).trans ?_
    have := pow_le_one₀ (n := 2) (s0 y) (s1 y)
    calc _ ≤ F * (K ^ 2)⁻¹ + (K ^ 2)⁻¹ * (F * 1) := by gcongr
      _ = _ := by ring
  · intro z q hq
    have e : (c • Q z) q - lin ℓ (fun j => c * Γ z q j) = c • (Q z q - lin ℓ (Γ z q)) := by
      rw [lin_smul, smul_apply]; module
    rw [e]
    exact dbl (osc_smul_le_of hc (h.third z q hq)) (pow_nonneg (s0 z) 3) (norm_nonneg q)
  · intro z q hq
    have e : (c' • Q' z) q - lin ℓ (fun j => c' * Γ' z q j) = c' • (Q' z q - lin ℓ (Γ' z q)) := by
      rw [lin_smul, smul_apply]; module
    rw [e]
    exact dbl (osc_smul_le_of hc' (h.third' z q hq)) (pow_nonneg (s0 z) 3) (norm_nonneg q)
  · intro z q hq
    have e : (c' • Q' z) q - (c • Q z) q - lin ℓ (fun j => c' * Γ' z q j - c * Γ z q j) =
        c' • (Q' z q - lin ℓ (Γ' z q)) - c • (Q z q - lin ℓ (Γ z q)) := by
      rw [lin_sub, lin_smul, lin_smul, smul_apply, smul_apply]; module
    rw [e]
    have h1 := h.third_sub z q hq
    rw [lin_sub, show Q' z q - Q z q - (lin ℓ (Γ' z q) - lin ℓ (Γ z q)) =
      (Q' z q - lin ℓ (Γ' z q)) - (Q z q - lin ℓ (Γ z q)) by module] at h1
    refine (twoo h1 (h.third z q hq)).trans ?_
    have h2 := s0 z
    have h3 : (size z)⁻¹ ^ 3 ≤ (size z)⁻¹ := pow_le_of_le_one h2 (s1 z) (by norm_num)
    calc _ ≤ F * (K ^ 2)⁻¹ * (size z)⁻¹ * ‖q‖ + (K ^ 2)⁻¹ * (F * (size z)⁻¹ * ‖q‖) := by gcongr
      _ = _ := by ring
  · exact fun z q hq j => dbl (one hc (h.sec z q hq j)) (pow_nonneg (s0 z) 2) (norm_nonneg q)
  · exact fun z q hq j => dbl (one hc' (h.sec' z q hq j)) (pow_nonneg (s0 z) 2) (norm_nonneg q)
  · intro z q hq j
    refine (two (h.sec_sub z q hq j) (h.sec z q hq j)).trans ?_
    have := pow_le_one₀ (n := 2) (s0 z) (s1 z)
    calc _ ≤ F * (K ^ 2)⁻¹ * ‖q‖ + (K ^ 2)⁻¹ * (F * 1 * ‖q‖) := by gcongr
      _ = _ := by ring
  · exact fun z q hq j => by rw [h.sec_even z q hq]
  · exact fun z q hq j => by rw [h.sec_even' z q hq]
  · intro x y hx q hq j
    rw [← mul_sub]
    exact dbl (one hc (h.sec_shift x y hx q hq j)) (pow_nonneg (s0 y) 3) (norm_nonneg q)
  · intro x y hx q hq j
    have h1 := h.sec_shift_sub x y hx q hq j
    rw [show (Γ' (x - y) q j - Γ (x - y) q j) - (Γ' (-y) q j - Γ (-y) q j) =
      (Γ' (x - y) q j - Γ' (-y) q j) - (Γ (x - y) q j - Γ (-y) q j) by ring] at h1
    rw [show (c' * Γ' (x - y) q j - c * Γ (x - y) q j) - (c' * Γ' (-y) q j - c * Γ (-y) q j) =
      c' * (Γ' (x - y) q j - Γ' (-y) q j) - c * (Γ (x - y) q j - Γ (-y) q j) by ring]
    refine (two h1 (h.sec_shift x y hx q hq j)).trans ?_
    have h2 := s0 y
    have h3 : (size y)⁻¹ ^ 3 ≤ (size y)⁻¹ := pow_le_of_le_one h2 (s1 y) (by norm_num)
    calc _ ≤ F * (K ^ 2)⁻¹ * (size y)⁻¹ * ‖q‖ + (K ^ 2)⁻¹ * (F * (size y)⁻¹ * ‖q‖) := by gcongr
      _ = _ := by ring

end PlanarDrift.FlowMeanShort
