module

public import PlanarDrift.Proofs.Flow.MeanShort.Correct

/-! The change of `𝖱̄ - R` between two lengths at the positions `|x| ≤ ℓ`, for an odd and for an
even source (`docs/mean-resolvent.md`, second part, "One factor"). Both are at most
`Λ ε K⁻²`: one factor `T` gives an odd source, and the summand which is odd in the position gives
zero. -/

public section

namespace PlanarDrift.FlowMeanShort

open FlowBonds FlowMeanDot

variable {ℓ F K M a : ℝ} {I : SourceSpace →L[ℝ] ℝ} {ρ : SourceSpace → SourceSpace}
  {T : LocalSpace ℓ →L[ℝ] SourceSpace}
  {R R' G G' N N' U U' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {α α' β β' : (Fin 2 → ℤ) → Fin 2 → ℝ} {Γ Γ' Ξ Ξ' : (Fin 2 → ℤ) → SourceSpace → Fin 2 → ℝ}

theorem weight_eq (b : ℕ) (κ M : ℝ) (y : Fin 2 → ℤ) :
    Bg.weight b κ M y = (size y)⁻¹ ^ b * Bg.weight 0 κ M y := by
  simp only [Bg.weight, pow_zero, div_one, size]
  rw [div_eq_mul_inv, inv_pow, mul_comm]

namespace Data

variable (h : Data F K M a I ρ T R R' G G' N N' U U' α α' β β' Γ Γ' Ξ Ξ')
include h

/-- The last step: the sum over the positions. -/
private theorem finish {c d : ℝ} {n : ℕ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hn : n ≤ 4)
    (hd' : d ≤ 9) {S : LocalSpace ℓ} {u : SourceSpace} {f : (Fin 2 → ℤ) → ℝ}
    (hS : ∀ B, SumLe f B → S.osc ≤ B)
    (hf : ∀ y, f y = c * (a * (K ^ 2)⁻¹ * ‖u‖) * Bg.weight 2 (1 / 10) M y +
      d * (F ^ n * (14 * F ^ 6 * a)) * (a * (K ^ 2)⁻¹ * ‖u‖) *
        (2 * Bg.weight 1 (1 / 10) M y + K * Bg.weight 2 (1 / 10) M y)) :
    S.osc ≤ (c * F ^ 2 + 3) * (a * (K ^ 2)⁻¹ * ‖u‖) := by
  have hF := h.F_ge
  have hF0 : 0 ≤ F := by linarith
  have ha := h.a_nonneg
  have hK := h.K_ge
  have hM := h.M_ge
  rw [funext hf] at hS
  refine (hS _ ((h.sums.t2.mul (by positivity)).add (((h.sums.t1.mul zero_le_two).add
    (h.sums.t2.mul (by positivity))).mul (by positivity)))).trans ?_
  have hP : 0 ≤ a * (K ^ 2)⁻¹ * ‖u‖ := by positivity
  have c1 : d * (F ^ n * (14 * F ^ 6 * a)) * (2 * (F * M) + K * F ^ 2) ≤ 3 := by
    have h1 := h.small_le (n := n + 8) (by omega)
    calc _ ≤ 9 * (F ^ n * (14 * F ^ 6 * a)) * (2 * (F * (F * K)) + K * F ^ 2) := by
          gcongr; exact h.M_le
      _ = 378 * (F ^ (n + 8) * (a * K)) := by ring
      _ ≤ _ := by linarith
  calc _ = (c * F ^ 2 + d * (F ^ n * (14 * F ^ 6 * a)) * (2 * (F * M) + K * F ^ 2)) *
        (a * (K ^ 2)⁻¹ * ‖u‖) := by ring
    _ ≤ _ := by gcongr

/-- An odd source: the equation with the free bond on the right. -/
theorem odd_le {x : Fin 2 → ℤ} {u : SourceSpace} {V V' : LocalSpace ℓ} (hx : Near F M x)
    (hu : ρ u = -u) (hV : HasSum (fun y => N (x - y) (T (R y u))) V)
    (hV' : HasSum (fun y => N' (x - y) (T (R' y u))) V') :
    (V' - V).osc ≤ (6 * F ^ 4 * F ^ 2 + 3) * (a * (K ^ 2)⁻¹ * ‖u‖) := by
  have hF := h.F_ge
  have hF0 : 0 ≤ F := by linarith
  have ha := h.a_nonneg
  have hK := h.K_ge
  have hK0 : 0 < K := by linarith
  have hM := h.M_ge
  have hM0 : 0 < M := by linarith
  have hk : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have hn := norm_nonneg u
  have hI := h.I_odd u hu
  have q := weight_quarter hM
  refine h.finish (c := 6 * F ^ 4) (d := 1) (n := 2) (u := u) (by positivity) zero_le_one
    (by norm_num) (by norm_num) (fun B hB => hB.osc_le (hV'.sub hV) fun y => ?_) fun y => rfl
  have e : N' (x - y) (T (R' y u)) - N (x - y) (T (R y u)) =
      ((G' (x - y) - G (x - y)) (T (R' y u)) + G (x - y) (T (R' y u - R y u))) +
        ((U' (x - y) (T (R' y u)) - U (x - y) (T (R' y u))) +
          U (x - y) (T (R' y u - R y u))) := by
    simp only [h.N_eq, h.N_eq', sub_apply, map_sub]; abel
  rw [e]
  have w0 := weight_nonneg 0 (1 / 10) M y
  have w0' := weight_nonneg 0 (1 / 4) M y
  have w1 := weight_nonneg 1 (1 / 10) M y
  have w2 := weight_nonneg 2 (1 / 10) M y
  have hs := size_pos y
  have hs1 := one_le_size y
  have si := (inv_size y).1.le
  have wo : ∀ b z, Bg.weight b (1 / 10) M z ≤ 1 := fun b z => weight_le_one (by norm_num) hM0 z
  have n4 := fun b hb => hx.weight b (1 / 4) y hb (by norm_num) le_rfl
  have z0 : ∀ v, ρ v = -v → I v = 0 := h.I_odd
  -- the four parts
  have t1 : ((G' (x - y) - G (x - y)) (T (R' y u))).osc ≤
      3 * F ^ 4 * (a * (K ^ 2)⁻¹ * ‖u‖) * Bg.weight 2 (1 / 10) M y := by
    refine (h.apply_le (Q := G' (x - y) - G (x - y)) (c := Γ' y u)
      (p₀ := F * (K ^ 2)⁻¹ * ((F * size y) * (F * Bg.weight 0 (1 / 10) M y)))
      (p₁ := F * (K ^ 2)⁻¹ * (F * Bg.weight 0 (1 / 10) M y)) (by positivity) (by positivity)
      (fun v => (h.pairG.sub (x - y) v).trans ?_) (fun v hv => ?_) (h.pairR.third' y u hu)
      (h.pairR.sec' y u hu)).trans_eq ?_
    · have a1 := hx.size_le y
      have a2 := (n4 0 (by norm_num)).trans (mul_le_mul_of_nonneg_left (q 0 y) hF0)
      have a3 := weight_nonneg 0 (1 / 4) M (x - y)
      gcongr
    · have a2 := (n4 0 (by norm_num)).trans (mul_le_mul_of_nonneg_left (q 0 y) hF0)
      have a4 := h.pairG.sub_exp (x - y) v
      rw [z0 v hv, zero_smul, sub_zero] at a4
      refine a4.trans ?_
      gcongr
    · rw [weight_eq 2]; field_simp; ring
  have t2 : (G (x - y) (T (R' y u - R y u))).osc ≤
      3 * F ^ 4 * (a * (K ^ 2)⁻¹ * ‖u‖) * Bg.weight 2 (1 / 10) M y := by
    refine (h.apply_le (Q := G (x - y)) (c := fun j => Γ' y u j - Γ y u j)
      (p₀ := F * (F * Bg.weight 1 (1 / 10) M y))
      (p₁ := F * (F * Bg.weight 2 (1 / 10) M y)) (by positivity) (by positivity)
      (fun v => (h.pairG.osc (x - y) v).trans ?_) (fun v hv => ?_) (h.pairR.third_sub y u hu)
      (h.pairR.sec_sub y u hu)).trans ?_
    · have a2 := (n4 1 (by norm_num)).trans (mul_le_mul_of_nonneg_left (q 1 y) hF0)
      gcongr
    · have a2 := (n4 2 le_rfl).trans (mul_le_mul_of_nonneg_left (q 2 y) hF0)
      have a4 := h.pairG.exp (x - y) v
      rw [z0 v hv, zero_smul, sub_zero] at a4
      refine a4.trans ?_
      gcongr
    · have a5 : F ^ 3 ≤ F ^ 4 := pow_le_pow_right₀ hF (by norm_num)
      calc _ = (F ^ 3 + 2 * F ^ 4) * (a * (K ^ 2)⁻¹ * ‖u‖) * Bg.weight 2 (1 / 10) M y := by
            rw [weight_eq 1, weight_eq 2]; ring
        _ ≤ (F ^ 4 + 2 * F ^ 4) * (a * (K ^ 2)⁻¹ * ‖u‖) * Bg.weight 2 (1 / 10) M y := by gcongr
        _ = _ := by ring
  have t3 : (U' (x - y) (T (R' y u)) - U (x - y) (T (R' y u))).osc ≤
      F ^ 2 * (14 * F ^ 6 * a) * (a * (K ^ 2)⁻¹ * ‖u‖) *
        (Bg.weight 1 (1 / 10) M y + K * Bg.weight 2 (1 / 10) M y) := by
    have a1 := h.pairR.exp' y u
    rw [hI, zero_smul, sub_zero] at a1
    have a2 : ‖T (R' y u)‖ ≤ a * (F * Bg.weight 2 (1 / 10) M y * ‖u‖) :=
      (h.T_le _).trans (mul_le_mul_of_nonneg_left (a1.trans (by gcongr; exact q 2 y)) ha)
    refine (h.dU_le (x - y) _).trans ?_
    have a3 : size (x - y) + K ≤ F * (size y + K) := by nlinarith [hx.size_le y]
    have a4 := (size_pos (x - y)).le
    have a5 := weight_nonneg 0 (1 / 10) M (x - y)
    calc _ ≤ 14 * F ^ 6 * a * ((K ^ 2)⁻¹ * (F * (size y + K)) * 1) *
          (a * (F * Bg.weight 2 (1 / 10) M y * ‖u‖)) := by gcongr; exact wo 0 _
      _ = _ := by rw [← size_mul_weight 1]; ring
  have t4 : (U (x - y) (T (R' y u - R y u))).osc ≤
      F ^ 2 * (14 * F ^ 6 * a) * (a * (K ^ 2)⁻¹ * ‖u‖) * Bg.weight 1 (1 / 10) M y := by
    have a1 := h.pairR.sub_exp y u
    rw [hI, zero_smul, sub_zero] at a1
    have a2 : ‖T (R' y u - R y u)‖ ≤ a * (F * (K ^ 2)⁻¹ * 1 * ‖u‖) :=
      (h.T_le _).trans (mul_le_mul_of_nonneg_left (a1.trans (by
        gcongr; exact (q 0 y).trans (wo 0 y))) ha)
    refine (h.U_le (x - y) _).1.trans ?_
    calc _ ≤ 14 * F ^ 6 * a * (F * Bg.weight 1 (1 / 10) M y) *
          (a * (F * (K ^ 2)⁻¹ * 1 * ‖u‖)) := by
          gcongr; exact hx.weight 1 (1 / 10) y (by norm_num) (by norm_num) (by norm_num)
      _ = _ := by ring
  refine (osc_add_le _ _).trans ((add_le_add ((osc_add_le _ _).trans (add_le_add t1 t2))
    ((osc_add_le _ _).trans (add_le_add t3 t4))).trans_eq ?_)
  ring

/-- An even source: the equation with the free bond on the left. -/
theorem even_le {x : Fin 2 → ℤ} {u : SourceSpace} {V V' : LocalSpace ℓ} (hxℓ : ‖x‖ ≤ ℓ)
    (hx : Near F M x) (hN : ∀ y, I (T (N (-y) u)) = I (T (N y u)))
    (hN' : ∀ y, I (T (N' (-y) u)) = I (T (N' y u)))
    (hV : HasSum (fun y => R (x - y) (T (N y u))) V)
    (hV' : HasSum (fun y => R' (x - y) (T (N' y u))) V') :
    (V' - V).osc ≤ (18 * F ^ 5 * F ^ 2 + 3) * (a * (K ^ 2)⁻¹ * ‖u‖) := by
  have hF := h.F_ge
  have hF0 : 0 ≤ F := by linarith
  have ha := h.a_nonneg
  have hK := h.K_ge
  have hK0 : 0 < K := by linarith
  have hM := h.M_ge
  have hM0 : 0 < M := by linarith
  have hk : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have hn := norm_nonneg u
  have q := weight_quarter hM
  set X : Fin 2 → SourceSpace := fun j => T (LocalSpace.coord ℓ j) with hX
  set φ : (Fin 2 → ℤ) → LocalSpace ℓ := fun y =>
    (I (T (N' y u)) • lin ℓ (fun j => α' (-y) j - α (-y) j) +
      ∑ j, (I u * β' y j) • lin ℓ (fun i => Γ' (-y) (X j) i - Γ (-y) (X j) i)) +
    (I (T (N' y u - N y u)) • lin ℓ (α (-y)) +
      ∑ j, (I u * (β' y j - β y j)) • lin ℓ (Γ (-y) (X j))) with hφ
  have hodd : ∀ y, φ (-y) = -φ y := fun y => by
    have e1 : ∀ j, Γ (- -y) (X j) = Γ (-y) (X j) := fun j =>
      funext fun i => h.pairR.sec_even (-y) _ (h.T_coord j) i
    have e2 : ∀ j, Γ' (- -y) (X j) = Γ' (-y) (X j) := fun j =>
      funext fun i => h.pairR.sec_even' (-y) _ (h.T_coord j) i
    have e3 : α (- -y) = fun j => -α (-y) j := funext fun j => h.pairR.odd (-y) j
    have e4 : (fun j => α' (- -y) j - α (- -y) j) = fun j => -(α' (-y) j - α (-y) j) :=
      funext fun j => by rw [h.pairR.odd (-y) j, h.pairR.odd' (-y) j]; ring
    simp only [hφ, map_sub, hN, hN', e1, e2, e4]
    simp only [e3, lin_neg, h.pairG.odd, h.pairG.odd',
      Fin.sum_univ_two]
    module
  refine h.finish (c := 18 * F ^ 5) (d := 3) (n := 3) (u := u) (by positivity) (by norm_num)
    (by norm_num) (by norm_num) (fun B hB => ?_) fun y => rfl
  obtain ⟨S, h1, h2⟩ := hB
  refine (osc_hasSum_odd (g := φ) (hV'.sub hV) hodd (fun y => ?_) h1).trans h2
  have w0 := weight_nonneg 0 (1 / 10) M y
  have w1 := weight_nonneg 1 (1 / 10) M y
  have w2 := weight_nonneg 2 (1 / 10) M y
  have hs := size_pos y
  have si := (inv_size y).1.le
  have wq : ∀ b z, Bg.weight b (1 / 4) M z ≤ 1 := fun b z => weight_le_one (by norm_num) hM0 z
  have hF13 : F ≤ F ^ 3 := le_self_pow₀ hF (by norm_num)
  have hF23 : F ^ 2 ≤ F ^ 3 := pow_le_pow_right₀ hF (by norm_num)
  have hF45 : F ^ 4 ≤ F ^ 5 := pow_le_pow_right₀ hF (by norm_num)
  have e : R' (x - y) (T (N' y u)) - R (x - y) (T (N y u)) - φ y =
      ((R' (x - y) - R (x - y)) (T (N' y u)) -
        (I (T (N' y u)) • lin ℓ (fun j => α' (-y) j - α (-y) j) +
          ∑ j, (I u * β' y j) • lin ℓ (fun i => Γ' (-y) (X j) i - Γ (-y) (X j) i))) +
      (R (x - y) (T (N' y u - N y u)) - (I (T (N' y u - N y u)) • lin ℓ (α (-y)) +
        ∑ j, (I u * (β' y j - β y j)) • lin ℓ (Γ (-y) (X j)))) := by
    simp only [hφ, sub_apply, map_sub]; abel
  rw [e]
  have t1 := h.apply_sub_le (Q := R' (x - y) - R (x - y)) (D := N' y u)
    (α := fun j => α' (-y) j - α (-y) j) (Γ := fun v i => Γ' (-y) v i - Γ (-y) v i)
    (e₂ := 3 * F ^ 3 * (K ^ 2)⁻¹) (e₃ := 3 * F ^ 2 * (K ^ 2)⁻¹ * (size y)⁻¹) (by positivity)
    (by positivity) (fun v => ?_) (fun v hv => ?_) (h.N_exp y u) (h.N_slope y u)
  rotate_left
  · have e1 : (R' (x - y) - R (x - y)) v - I v • lin ℓ (fun j => α' (-y) j - α (-y) j) =
        (R' (x - y) v - R (x - y) v - I v • lin ℓ (fun j => α' (x - y) j - α (x - y) j)) +
        I v • lin ℓ (fun j => (α' (x - y) j - α (x - y) j) - (α' (-y) j - α (-y) j)) := by
      rw [lin_sub (fun j => α' (x - y) j - α (x - y) j), sub_apply]; module
    rw [e1]
    refine (osc_add_le _ _).trans ((add_le_add ((h.pairR.sub_exp (x - y) v).trans
      (?_ : _ ≤ F ^ 3 * (K ^ 2)⁻¹ * 1 * ‖v‖)) ((osc_smul_le _ _).trans (mul_le_mul (h.I_le v)
        (osc_lin_le h.coord_le (h.pairR.shift_sub x y hxℓ)) (osc_nonneg _)
        (by positivity)))).trans_eq (by ring))
    have a1 := weight_nonneg 0 (1 / 4) M (x - y)
    gcongr
    exact wq 0 _
  · have e1 : (R' (x - y) - R (x - y)) v - lin ℓ (fun i => Γ' (-y) v i - Γ (-y) v i) =
        (R' (x - y) v - R (x - y) v - lin ℓ (fun j => Γ' (x - y) v j - Γ (x - y) v j)) +
        lin ℓ (fun j => (Γ' (x - y) v j - Γ (x - y) v j) - (Γ' (-y) v j - Γ (-y) v j)) := by
      rw [lin_sub (fun j => Γ' (x - y) v j - Γ (x - y) v j), sub_apply]; abel
    rw [e1]
    refine (osc_add_le _ _).trans ((add_le_add ((h.pairR.third_sub (x - y) v hv).trans
      (?_ : _ ≤ F * (K ^ 2)⁻¹ * (F * (size y)⁻¹) * ‖v‖))
        (osc_lin_le h.coord_le (h.pairR.sec_shift_sub x y hxℓ v hv))).trans_eq (by ring))
    gcongr
    simpa using hx.inv y 1 (by norm_num)
  have t2 := h.apply_sub_le (Q := R (x - y)) (D := N' y u - N y u) (α := α (-y)) (Γ := Γ (-y))
    (e₂ := 3 * F ^ 3 * (size y)⁻¹ ^ 2) (e₃ := 3 * F ^ 2 * (size y)⁻¹ ^ 3) (by positivity)
    (by positivity) (fun v => ?_) (fun v hv => ?_) (h.dN_exp (h.dU_le y u)) (h.dN_slope y u)
  rotate_left
  · have e1 : R (x - y) v - I v • lin ℓ (α (-y)) = (R (x - y) v - I v • lin ℓ (α (x - y))) +
        I v • lin ℓ (fun j => α (x - y) j - α (-y) j) := by rw [lin_sub]; module
    rw [e1]
    refine (osc_add_le _ _).trans ((add_le_add ((h.pairR.exp (x - y) v).trans
      (?_ : _ ≤ F ^ 3 * (size y)⁻¹ ^ 2 * ‖v‖)) ((osc_smul_le _ _).trans (mul_le_mul (h.I_le v)
        (osc_lin_le h.coord_le (h.pairR.shift x y hxℓ)) (osc_nonneg _)
        (by positivity)))).trans_eq (by ring))
    have a1 := hx.weight 2 (1 / 4) y le_rfl (by norm_num) le_rfl
    rw [weight_eq 2 _ _ y] at a1
    calc _ ≤ F * (F * ((size y)⁻¹ ^ 2 * 1)) * ‖v‖ := by
          gcongr; exact a1.trans (by gcongr; exact wq 0 y)
      _ = F ^ 2 * (size y)⁻¹ ^ 2 * ‖v‖ := by ring
      _ ≤ _ := by gcongr
  · have e1 : R (x - y) v - lin ℓ (Γ (-y) v) = (R (x - y) v - lin ℓ (Γ (x - y) v)) +
        lin ℓ (fun j => Γ (x - y) v j - Γ (-y) v j) := by rw [lin_sub]; abel
    rw [e1]
    refine (osc_add_le _ _).trans ((add_le_add ((h.pairR.third (x - y) v hv).trans
      (?_ : _ ≤ F * (F * (size y)⁻¹ ^ 3) * ‖v‖))
        (osc_lin_le h.coord_le (h.pairR.sec_shift x y hxℓ v hv))).trans_eq (by ring))
    gcongr
    exact hx.inv y 3 le_rfl
  refine (osc_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have hP : 0 ≤ a * (K ^ 2)⁻¹ * ‖u‖ := by positivity
  calc _ = (6 * F ^ 4 + 12 * F ^ 5) * (a * (K ^ 2)⁻¹ * ‖u‖) * Bg.weight 2 (1 / 10) M y +
        3 * (F ^ 3 * (14 * F ^ 6 * a)) * (a * (K ^ 2)⁻¹ * ‖u‖) *
          (2 * Bg.weight 1 (1 / 10) M y + K * Bg.weight 2 (1 / 10) M y) := by
        rw [weight_eq 1, weight_eq 2]; field_simp; ring
    _ ≤ (6 * F ^ 5 + 12 * F ^ 5) * (a * (K ^ 2)⁻¹ * ‖u‖) * Bg.weight 2 (1 / 10) M y +
        3 * (F ^ 3 * (14 * F ^ 6 * a)) * (a * (K ^ 2)⁻¹ * ‖u‖) *
          (2 * Bg.weight 1 (1 / 10) M y + K * Bg.weight 2 (1 / 10) M y) := by gcongr
    _ = _ := by ring

end Data

end PlanarDrift.FlowMeanShort
