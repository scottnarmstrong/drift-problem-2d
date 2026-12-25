module

public import PlanarDrift.Proofs.Flow.MeanShort.Setup

/-! The correction `U = γ𝖱̄ - γR` and its change between two lengths, to all orders in `T`
(`docs/mean-resolvent.md`, second part). The bounds `osc U(x)u ≤ Λ ε w₁(x)‖u‖` and
`osc (U' - U)(x)u ≤ Λ ε K⁻² (1+|x|+K) w₀(x)‖u‖` follow from `U = G T (G + U)` by absorption: the
series is not expanded. -/

public section

namespace PlanarDrift.FlowMeanShort

open FlowBonds FlowMeanDot

theorem weight_quarter {M : ℝ} (hM : 1 ≤ M) (a : ℕ) (y : Fin 2 → ℤ) :
    Bg.weight a (1 / 4) M y ≤ Bg.weight a (1 / 10) M y :=
  weight_mono le_rfl (by norm_num) (by norm_num) (by linarith) le_rfl y

/-- The bound for `U` at one length. -/
private theorem correct_one {ℓ F M a t₀ : ℝ} {I : SourceSpace →L[ℝ] ℝ}
    {ρ : SourceSpace → SourceSpace} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    {G N U : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {β : (Fin 2 → ℤ) → Fin 2 → ℝ}
    (h : Corr F a I ρ T) (hs : Sums F M) (hM : 1 ≤ M) (hsm : F ^ 2 * a * M ≤ 1 / 2)
    (osc : ∀ z v, (G z v).osc ≤ F * Bg.weight 1 (1 / 4) M z * ‖v‖)
    (exp : ∀ z v, (G z v - I v • lin ℓ (β z)).osc ≤ F * Bg.weight 2 (1 / 4) M z * ‖v‖)
    (slope : ∀ z j, |β z j| ≤ F * Bg.weight 1 (1 / 4) M z)
    (eN : ∀ z v, N z v = G z v + U z v)
    (eU : ∀ x u, HasSum (fun y => G (x - y) (T (N y u))) (U x u)) (ht : 0 ≤ t₀)
    (init : ∀ z u, (U z u).osc ≤ t₀ * Bg.weight 1 (1 / 10) M z * ‖u‖) (x : Fin 2 → ℤ)
    (u : SourceSpace) : (U x u).osc ≤ 6 * F ^ 6 * a * Bg.weight 1 (1 / 10) M x * ‖u‖ := by
  have hF := h.F_ge
  have hF0 : 0 ≤ F := by linarith
  have ha := h.a_nonneg
  have w := weight_nonneg
  have q := weight_quarter hM
  have key := absorb (ι := (Fin 2 → ℤ) × SourceSpace) (f := fun i => (U i.1 i.2).osc)
    (w := fun i => Bg.weight 1 (1 / 10) M i.1 * ‖i.2‖) (a := 3 * F ^ 6 * a) (t₀ := t₀)
    (by positivity) ht (fun i => mul_nonneg (w _ _ _ _) (norm_nonneg _))
    (fun i => (init i.1 i.2).trans_eq (mul_assoc _ _ _)) (fun t ht hstep i => ?_) (x, u)
  · exact key.trans_eq (by ring)
  obtain ⟨x, u⟩ := i
  have hn := norm_nonneg u
  have b : SumLe (fun y => (F ^ 2 * a * ‖u‖) * (Bg.weight 1 (1 / 4) M (x - y) *
      Bg.weight 2 (1 / 10) M y) + (F * a * t * ‖u‖) * (Bg.weight 1 (1 / 4) M (x - y) *
      Bg.weight 1 (1 / 10) M y) + (2 * F ^ 4 * a * ‖u‖) * (Bg.weight 2 (1 / 4) M (x - y) *
      Bg.weight 1 (1 / 10) M y)) _ :=
    (((hs.s12 x).mul (by positivity)).add ((hs.s11 x).mul (by positivity))).add
      ((hs.s21 x).mul (by positivity))
  refine (b.osc_le (eU x u) fun y => ?_).trans ?_
  · have h1 := h.apply_le (Q := G (x - y)) (D := N y u) (c := fun j => I u * β y j)
      (p₀ := F * Bg.weight 1 (1 / 4) M (x - y)) (p₁ := F * Bg.weight 2 (1 / 4) M (x - y))
      (r := (F * Bg.weight 2 (1 / 10) M y + t * Bg.weight 1 (1 / 10) M y) * ‖u‖)
      (b := F * ‖u‖ * (F * Bg.weight 1 (1 / 10) M y)) (mul_nonneg hF0 (w _ _ _ _))
      (mul_nonneg hF0 (w _ _ _ _)) (osc _) (fun v hv => by
        have := exp (x - y) v
        rwa [h.I_odd v hv, zero_smul, sub_zero] at this) ?_ fun j => ?_
    · exact h1.trans_eq (by ring)
    · rw [lin_smul, eN, add_sub_right_comm, add_mul]
      refine (osc_add_le _ _).trans (add_le_add ((exp y u).trans ?_)
        ((hstep (y, u)).trans_eq (by ring)))
      have := q 2 y
      gcongr
    · rw [abs_mul]
      exact mul_le_mul (h.I_le u) ((slope y j).trans (mul_le_mul_of_nonneg_left (q 1 y) hF0))
        (abs_nonneg _) (by positivity)
  · have hw := w 1 (1 / 10) M x
    have e1 : F ^ 4 ≤ F ^ 6 := pow_le_pow_right₀ hF (by norm_num)
    have hp : 0 ≤ Bg.weight 1 (1 / 10) M x * ‖u‖ := by positivity
    calc _ = (F ^ 4 * a + 2 * F ^ 6 * a + t * (F ^ 2 * a * M)) *
          (Bg.weight 1 (1 / 10) M x * ‖u‖) := by ring
      _ ≤ (F ^ 6 * a + 2 * F ^ 6 * a + t * (1 / 2)) * (Bg.weight 1 (1 / 10) M x * ‖u‖) := by
        gcongr
      _ = _ := by ring

variable {ℓ F K M a : ℝ} {I : SourceSpace →L[ℝ] ℝ} {ρ : SourceSpace → SourceSpace}
  {T : LocalSpace ℓ →L[ℝ] SourceSpace}
  {R R' G G' N N' U U' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {α α' β β' : (Fin 2 → ℤ) → Fin 2 → ℝ} {Γ Γ' Ξ Ξ' : (Fin 2 → ℤ) → SourceSpace → Fin 2 → ℝ}

namespace Data

variable (h : Data F K M a I ρ T R R' G G' N N' U U' α α' β β' Γ Γ' Ξ Ξ')
include h

/-- The smallness, with a power of `F`. -/
theorem small_le {n : ℕ} (hn : n ≤ 12) : 200 * (F ^ n * (a * K)) ≤ 1 := by
  have := h.a_nonneg
  have := h.K_ge
  have hp : 0 ≤ a * K := by positivity
  have h1 : F ^ n ≤ F ^ 12 := pow_le_pow_right₀ h.F_ge hn
  nlinarith [h.small, mul_le_mul_of_nonneg_right h1 hp]

theorem small_M {n : ℕ} (hn : n ≤ 11) : 200 * (F ^ n * a * M) ≤ 1 := by
  have := h.a_nonneg
  have := h.F_ge
  have h1 : F ^ n * a * M ≤ F ^ n * a * (F * K) := by gcongr; exact h.M_le
  have h2 := h.small_le (n := n + 1) (by omega)
  rw [pow_succ] at h2
  nlinarith

theorem U_le (z : Fin 2 → ℤ) (u : SourceSpace) :
    (U z u).osc ≤ 14 * F ^ 6 * a * Bg.weight 1 (1 / 10) M z * ‖u‖ ∧
    (U' z u).osc ≤ 14 * F ^ 6 * a * Bg.weight 1 (1 / 10) M z * ‖u‖ := by
  obtain ⟨t₀, ht, hi⟩ := h.init
  have hsm := h.small_M (n := 2) (by norm_num)
  have ha := h.a_nonneg
  have hF : 0 ≤ F := by linarith [h.F_ge]
  have hw := weight_nonneg 1 (1 / 10) M z
  have up : 6 * F ^ 6 * a * Bg.weight 1 (1 / 10) M z * ‖u‖ ≤
      14 * F ^ 6 * a * Bg.weight 1 (1 / 10) M z * ‖u‖ := by gcongr; norm_num
  exact ⟨(correct_one h.toCorr h.sums h.M_ge (by linarith) h.pairG.osc h.pairG.exp h.pairG.slope
      h.N_eq h.eqU ht (fun z u => (hi z u).1) z u).trans up,
    (correct_one h.toCorr h.sums h.M_ge (by linarith) h.pairG.osc' h.pairG.exp' h.pairG.slope'
      h.N_eq' h.eqU' ht (fun z u => (hi z u).2) z u).trans up⟩

/-- The expansion of `N'`. -/
theorem N_exp (y : Fin 2 → ℤ) (u : SourceSpace) :
    (N' y u - lin ℓ (fun j => I u * β' y j)).osc ≤
      (F * Bg.weight 2 (1 / 10) M y + 14 * F ^ 6 * a * Bg.weight 1 (1 / 10) M y) * ‖u‖ := by
  have hF : 0 ≤ F := by linarith [h.F_ge]
  rw [lin_smul, h.N_eq', add_sub_right_comm, add_mul]
  refine (osc_add_le _ _).trans (add_le_add ((h.pairG.exp' y u).trans ?_) (h.U_le y u).2)
  have := weight_quarter h.M_ge 2 y
  gcongr

theorem N_slope (y : Fin 2 → ℤ) (u : SourceSpace) (j : Fin 2) :
    |I u * β' y j| ≤ F * ‖u‖ * (F * Bg.weight 1 (1 / 10) M y) := by
  have hF : 0 ≤ F := by linarith [h.F_ge]
  rw [abs_mul]
  exact mul_le_mul (h.I_le u) ((h.pairG.slope' y j).trans
    (mul_le_mul_of_nonneg_left (weight_quarter h.M_ge 1 y) hF)) (abs_nonneg _) (by positivity)

/-- The expansion of `N' - N`, with a bound for `U' - U`. -/
theorem dN_exp {t : ℝ} {y : Fin 2 → ℤ} {u : SourceSpace}
    (hU : (U' y u - U y u).osc ≤ t * ((K ^ 2)⁻¹ * (size y + K) * Bg.weight 0 (1 / 10) M y) * ‖u‖) :
    (N' y u - N y u - lin ℓ (fun j => I u * (β' y j - β y j))).osc ≤
      (F * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) M y +
        t * ((K ^ 2)⁻¹ * (size y + K) * Bg.weight 0 (1 / 10) M y)) * ‖u‖ := by
  have hF : 0 ≤ F := by linarith [h.F_ge]
  rw [lin_smul, h.N_eq', h.N_eq, show G' y u + U' y u - (G y u + U y u) -
    I u • lin ℓ (fun j => β' y j - β y j) = (G' y u - G y u -
      I u • lin ℓ (fun j => β' y j - β y j)) + (U' y u - U y u) by abel, add_mul]
  refine (osc_add_le _ _).trans (add_le_add ((h.pairG.sub_exp y u).trans ?_) hU)
  have := weight_quarter h.M_ge 0 y
  gcongr

theorem dN_slope (y : Fin 2 → ℤ) (u : SourceSpace) (j : Fin 2) :
    |I u * (β' y j - β y j)| ≤
      F * ‖u‖ * (F * (K ^ 2)⁻¹ * (size y * Bg.weight 0 (1 / 10) M y)) := by
  have hF : 0 ≤ F := by linarith [h.F_ge]
  rw [abs_mul]
  refine mul_le_mul (h.I_le u) ((h.pairG.slope_sub y j).trans ?_) (abs_nonneg _) (by positivity)
  have := weight_quarter h.M_ge 0 y
  have := (size_pos y).le
  gcongr

/-- The bound for the change of `U`. -/
theorem dU_le (x : Fin 2 → ℤ) (u : SourceSpace) : (U' x u - U x u).osc ≤
    14 * F ^ 6 * a * ((K ^ 2)⁻¹ * (size x + K) * Bg.weight 0 (1 / 10) M x) * ‖u‖ := by
  have hF := h.F_ge
  have hF0 : 0 ≤ F := by linarith
  have ha := h.a_nonneg
  have hK := h.K_ge
  have hK0 : 0 < K := by linarith
  have hM := h.M_ge
  have hM0 : 0 < M := by linarith
  have w := weight_nonneg
  have q := weight_quarter hM
  have hs := h.sums
  have hk : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have hsz : ∀ y : Fin 2 → ℤ, 0 ≤ size y := fun y => (size_pos y).le
  obtain ⟨t₀, ht₀, hi⟩ := h.init
  have key := absorb (ι := (Fin 2 → ℤ) × SourceSpace) (f := fun i => (U' i.1 i.2 - U i.1 i.2).osc)
    (w := fun i => ((K ^ 2)⁻¹ * (size i.1 + K) * Bg.weight 0 (1 / 10) M i.1) * ‖i.2‖)
    (a := 7 * F ^ 6 * a) (t₀ := 2 * t₀ * K ^ 2) (by positivity) (by positivity)
    (fun i => by have := w 0 (1 / 10) M i.1; have := hsz i.1; positivity) (fun i => ?_)
    (fun t ht hstep i => ?_) (x, u)
  · exact key.trans_eq (by ring)
  · obtain ⟨x, u⟩ := i
    have h1 := w 0 (1 / 10) M x
    have h1' := w 1 (1 / 10) M x
    have h2 : Bg.weight 1 (1 / 10) M x ≤ Bg.weight 0 (1 / 10) M x :=
      weight_mono zero_le_one (by norm_num) le_rfl hM0 le_rfl x
    have h3 : 1 ≤ size x + K := by linarith [one_le_size x]
    refine (osc_sub_le _ _).trans ((add_le_add (hi x u).2 (hi x u).1).trans ?_)
    calc _ = 2 * t₀ * (1 * Bg.weight 1 (1 / 10) M x) * ‖u‖ := by ring
      _ ≤ 2 * t₀ * ((size x + K) * Bg.weight 0 (1 / 10) M x) * ‖u‖ := by gcongr
      _ = _ := by field_simp
  obtain ⟨x, u⟩ := i
  have hn := norm_nonneg u
  -- the two sums
  have eq := (h.eqU' x u).sub (h.eqU x u)
  have b1 : SumLe (fun y => (F ^ 2 * a * (K ^ 2)⁻¹ * ‖u‖) * (size (x - y) *
      Bg.weight 0 (1 / 4) M (x - y) * Bg.weight 2 (1 / 10) M y) +
      (14 * F ^ 7 * a ^ 2 * (K ^ 2)⁻¹ * ‖u‖) * (size (x - y) * Bg.weight 0 (1 / 4) M (x - y) *
        Bg.weight 1 (1 / 10) M y) + (2 * F ^ 4 * a * (K ^ 2)⁻¹ * ‖u‖) *
      (Bg.weight 0 (1 / 4) M (x - y) * Bg.weight 1 (1 / 10) M y)) _ :=
    (((hs.g2 x).mul (by positivity)).add ((hs.g1 x).mul (by positivity))).add
      ((hs.s01 x).mul (by positivity))
  have b2 : SumLe (fun y => ((F ^ 2 + F * t * K) * a * (K ^ 2)⁻¹ * ‖u‖) *
      (Bg.weight 1 (1 / 4) M (x - y) * Bg.weight 0 (1 / 10) M y) + (F * t * a * (K ^ 2)⁻¹ * ‖u‖) *
      (Bg.weight 1 (1 / 4) M (x - y) * (size y * Bg.weight 0 (1 / 10) M y)) +
      (2 * F ^ 4 * a * (K ^ 2)⁻¹ * ‖u‖) *
      (Bg.weight 2 (1 / 4) M (x - y) * (size y * Bg.weight 0 (1 / 10) M y))) _ :=
    (((hs.s10 x).mul (by positivity)).add ((hs.crude x).mul (by positivity))).add
      ((hs.sec x).mul (by positivity))
  refine ((b1.add b2).osc_le eq fun y => ?_).trans ?_
  · have e : G' (x - y) (T (N' y u)) - G (x - y) (T (N y u)) =
        (G' (x - y) - G (x - y)) (T (N' y u)) + G (x - y) (T (N' y u - N y u)) := by
      simp only [sub_apply, map_sub]; abel
    rw [e]
    refine (osc_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (h.apply_le (Q := G' (x - y) - G (x - y)) (p₁ := F * (K ^ 2)⁻¹ *
        Bg.weight 0 (1 / 4) M (x - y)) ?_ ?_ (h.pairG.sub (x - y)) (fun v hv => ?_)
        (h.N_exp y u) (h.N_slope y u)).trans_eq (by ring)
      · have := w 0 (1 / 4) M (x - y); have := hsz (x - y); positivity
      · have := w 0 (1 / 4) M (x - y); positivity
      · have := h.pairG.sub_exp (x - y) v
        rwa [h.I_odd v hv, zero_smul, sub_zero] at this
    · refine (h.apply_le (Q := G (x - y)) (p₁ := F * Bg.weight 2 (1 / 4) M (x - y))
        (mul_nonneg hF0 (w _ _ _ _)) (mul_nonneg hF0 (w _ _ _ _)) (h.pairG.osc (x - y))
        (fun v hv => ?_) (h.dN_exp (t := t) ((hstep (y, u)).trans_eq (by ring)))
        (h.dN_slope y u)).trans_eq (by ring)
      have := h.pairG.exp (x - y) v
      rwa [h.I_odd v hv, zero_smul, sub_zero] at this
  · have hw := w 0 (1 / 10) M x
    have hx := hsz x
    have hML := h.M_le
    have m1 := h.small_M (n := 9) (by norm_num)
    have m2 := h.small_M (n := 3) (by norm_num)
    have p : ∀ {m n : ℕ}, m ≤ n → F ^ m ≤ F ^ n := fun hmn => pow_le_pow_right₀ hF hmn
    have p5 := p (show 5 ≤ 6 by norm_num)
    have p4 := p (show 4 ≤ 6 by norm_num)
    have aM : a * M ≤ a * (F * K) := by gcongr
    have hP : 0 ≤ (K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) M x * ‖u‖ := by positivity
    -- the coefficients
    have c1 : F ^ 4 * (a * M) ≤ F ^ 6 * a * K := by
      calc _ ≤ F ^ 4 * (a * (F * K)) := by gcongr
        _ = F ^ 5 * a * K := by ring
        _ ≤ _ := by gcongr
    have c2 : 14 * F ^ 8 * a ^ 2 * M ^ 2 ≤ F ^ 6 * a * K := by
      calc _ = 14 * (F ^ 8 * a * M) * (a * M) := by ring
        _ ≤ 1 * (a * (F * K)) := by
          have := h.small_M (n := 8) (by norm_num)
          gcongr
          linarith
        _ = F ^ 1 * a * K := by ring
        _ ≤ _ := by gcongr; norm_num
    have c3 : 2 * F ^ 5 * (a * M) ≤ 2 * F ^ 6 * a * K := by
      calc _ ≤ 2 * F ^ 5 * (a * (F * K)) := by gcongr
        _ = _ := by ring
    have c4 : F ^ 3 * (a * M) ≤ F ^ 6 * a * K := by
      calc _ ≤ F ^ 3 * (a * (F * K)) := by gcongr
        _ = F ^ 4 * a * K := by ring
        _ ≤ _ := by gcongr
    have c5 : F ^ 2 * t * a * M * (K + (size x + M)) ≤ t / 2 * (size x + K) := by
      calc _ ≤ F ^ 2 * t * a * M * (K + (size x + F * K)) := by gcongr
        _ ≤ F ^ 2 * t * a * M * (2 * F * (size x + K)) := by
          gcongr
          nlinarith [mul_nonneg (by linarith : 0 ≤ F - 1) hx,
            mul_nonneg (by linarith : 0 ≤ F - 1) hK0.le]
        _ = 2 * (F ^ 3 * a * M) * (t * (size x + K)) := by ring
        _ ≤ 1 / 2 * (t * (size x + K)) := by gcongr; linarith
        _ = _ := by ring
    have c6 : 2 * F ^ 4 * a * (F ^ 2 * size x + F * M) ≤ 2 * F ^ 6 * a * (size x + K) := by
      calc _ = 2 * F ^ 6 * a * size x + 2 * F ^ 5 * (a * M) := by ring
        _ ≤ 2 * F ^ 6 * a * size x + 2 * F ^ 6 * a * K := by gcongr
        _ = _ := by ring
    have c7 : 0 ≤ F ^ 6 * a * size x := by positivity
    calc _ = (F ^ 4 * (a * M) + 14 * F ^ 8 * a ^ 2 * M ^ 2 + 2 * F ^ 5 * (a * M) +
          F ^ 3 * (a * M) + F ^ 2 * t * a * M * (K + (size x + M)) +
          2 * F ^ 4 * a * (F ^ 2 * size x + F * M)) *
          ((K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) M x * ‖u‖) := by ring
      _ ≤ ((7 * F ^ 6 * a + t / 2) * (size x + K)) *
          ((K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) M x * ‖u‖) := by
        gcongr
        linarith
      _ = _ := by ring

end Data

end PlanarDrift.FlowMeanShort
