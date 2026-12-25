module

public import PlanarDrift.Proofs.Flow.MeanDot.Core

/-! The last two rows of the table of `docs/mean-resolvent.md`: the difference of the mean
bonds at two lengths for an even source, with the subtraction for `|x| ≤ K`, and the bound for all
sources. -/

public section

namespace PlanarDrift.FlowMeanDot

open FlowBonds
open PlanarDrift.LatticeBg (weightSum_nonneg)

namespace Dot

variable {ℓ : ℝ} {F K M a : ℝ} {I : SourceSpace →L[ℝ] ℝ} {ρ : SourceSpace → SourceSpace}
  {T : LocalSpace ℓ →L[ℝ] SourceSpace}
  {R R' G H P P' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {α β : Fin 2 → (Fin 2 → ℤ) → ℝ}
  (h : Dot F K M a I ρ T R R' G H P P' α β)
include h

theorem norm_T_P' (y : Fin 2 → ℤ) (u : SourceSpace) :
    ‖T (P' y u)‖ ≤ a * F * ‖u‖ * Bg.weight 1 (1 / 10) M y :=
  (h.T_le _).trans ((mul_le_mul_of_nonneg_left (h.P'_osc y u) h.a_nonneg).trans_eq (by ring))

theorem norm_T_sub {t : ℝ} {y : Fin 2 → ℤ} {u : SourceSpace}
    (ih : ((P' y u - R' y u) - (P y u - R y u)).osc ≤
      t * ((K ^ 2)⁻¹ * (size y * Bg.weight 0 (1 / 10) M y) * ‖u‖)) :
    ‖T (P' y u - P y u)‖ ≤
      a * ((F + t) * (K ^ 2)⁻¹) * ‖u‖ * (size y * Bg.weight 0 (1 / 10) M y) := by
  have q3 : P' y u - P y u = ((P' y u - R' y u) - (P y u - R y u)) + (R' y u - R y u) := by abel
  refine (h.T_le _).trans ?_
  rw [q3]
  refine (mul_le_mul_of_nonneg_left ((osc_add_le _ _).trans (add_le_add ih (h.R_sub y u)))
    h.a_nonneg).trans_eq ?_
  ring

/-- The fourth row: `|x| ≥ K`. No cancellation is needed. -/
theorem even_far {t : ℝ} (ht : 0 ≤ t) {x : Fin 2 → ℤ} (hx : K ≤ ‖latticePoint x‖)
    {u : SourceSpace} {S₁ S₂ : LocalSpace ℓ}
    (hS₁ : HasSum (fun y => H (x - y) (T (P' y u))) S₁)
    (hS₂ : HasSum (fun y => G (x - y) (T (P' y u - P y u))) S₂)
    (ih : ∀ y, ((P' y u - R' y u) - (P y u - R y u)).osc ≤
      t * ((K ^ 2)⁻¹ * (size y * Bg.weight 0 (1 / 10) M y) * ‖u‖)) :
    (S₁ + S₂).osc ≤ (14 * F ^ 6 * (a * K) + 8 * F ^ 5 * (a * K) * t) *
      ((K ^ 2)⁻¹ * (size x * Bg.weight 0 (1 / 10) M x) * ‖u‖) := by
  obtain ⟨C, hCF, hC⟩ := h.sums
  have hF := h.F_pos
  have hF1 := h.F_ge
  have hK := h.K_pos
  have ha := h.a_nonneg
  have hM := h.M_ge
  have hM0 := h.M_pos
  have haK := h.aK_nonneg
  have c0 := hC.one_le
  have w := weight_nonneg
  have hn := norm_nonneg u
  have hw0 := w 0 (1 / 10) M x
  have hsx := size_pos x
  have hB : C * (M * size x + M ^ 2) * Bg.weight 0 (1 / 10) M x ≤
      2 * F ^ 3 * K * (size x * Bg.weight 0 (1 / 10) M x) := by
    have h1 : M * size x + M ^ 2 ≤ 2 * F ^ 2 * K * size x := by
      have h2 : K ≤ size x := by unfold size; linarith
      calc _ ≤ (F * K) * size x + (F * K) ^ 2 := by gcongr <;> exact h.M_le
        _ = F * (K * size x) + F ^ 2 * (K * K) := by ring
        _ ≤ F ^ 2 * (K * size x) + F ^ 2 * (K * size x) := by
          gcongr; nlinarith
        _ = _ := by ring
    calc _ ≤ F * (2 * F ^ 2 * K * size x) * Bg.weight 0 (1 / 10) M x := by gcongr
      _ = _ := by ring
  have k1 := osc_conv (c := F * (K ^ 2)⁻¹) (d := a * F * ‖u‖)
    (p := fun z => size z * Bg.weight 0 (1 / 4) M z) (n := Bg.weight 1 (1 / 10) M)
    (by positivity) (by positivity) (fun z => mul_nonneg (size_pos z).le (w _ _ _ _)) h.H_osc
    (fun y => h.norm_T_P' y u) ⟨(hC.crude' M x hM).1, (hC.crude' M x hM).2.trans hB⟩ hS₁
  have k2 := osc_conv (c := F) (d := a * ((F + t) * (K ^ 2)⁻¹) * ‖u‖)
    (p := Bg.weight 1 (1 / 4) M) (n := fun y => size y * Bg.weight 0 (1 / 10) M y)
    hF.le (by positivity) (w _ _ _) h.G_osc (fun y => h.norm_T_sub (ih y))
    ⟨(hC.crude M x hM).1, (hC.crude M x hM).2.trans hB⟩ hS₂
  refine (osc_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  have e1 : F * (K ^ 2)⁻¹ * (a * F * ‖u‖) * (2 * F ^ 3 * K *
        (size x * Bg.weight 0 (1 / 10) M x)) +
      F * (a * ((F + t) * (K ^ 2)⁻¹) * ‖u‖) * (2 * F ^ 3 * K *
        (size x * Bg.weight 0 (1 / 10) M x)) =
      (4 * (F ^ 5 * (a * K)) + 2 * (F ^ 4 * (a * K)) * t) *
        ((K ^ 2)⁻¹ * (size x * Bg.weight 0 (1 / 10) M x) * ‖u‖) := by ring
  rw [e1]
  have e2 := mul_le_mul_of_nonneg_right (h.F_pow (show 5 ≤ 6 by norm_num)) haK
  have e3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.F_pow (show 4 ≤ 5 by norm_num)) haK) ht
  have e4 : 0 ≤ F ^ 6 * (a * K) := by positivity
  have e5 : 0 ≤ F ^ 5 * (a * K) * t := by positivity
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The last row: `|x| ≤ K`, with the cancellation of `y` and `-y`. -/
theorem even_near {t : ℝ} (ht : 0 ≤ t) {x : Fin 2 → ℤ} (hx : ‖latticePoint x‖ ≤ K)
    {u : SourceSpace} (hu : ρ u = u) {S₁ S₂ : LocalSpace ℓ}
    (hS₁ : HasSum (fun y => H (x - y) (T (P' y u))) S₁)
    (hS₂ : HasSum (fun y => G (x - y) (T (P' y u - P y u))) S₂)
    (ih : ∀ y, ((P' y u - R' y u) - (P y u - R y u)).osc ≤
      t * ((K ^ 2)⁻¹ * (size y * Bg.weight 0 (1 / 10) M y) * ‖u‖)) :
    (S₁ + S₂).osc ≤ (14 * F ^ 6 * (a * K) + 8 * F ^ 5 * (a * K) * t) *
      ((K ^ 2)⁻¹ * (size x * Bg.weight 0 (1 / 10) M x) * ‖u‖) := by
  obtain ⟨C, hCF, hC⟩ := h.sums
  obtain ⟨A, hA⟩ := h.α_bdd
  obtain ⟨A', hA'⟩ := h.β_bdd
  have hF := h.F_pos
  have hF1 := h.F_ge
  have hK := h.K_pos
  have hK1 := h.K_ge
  have ha := h.a_nonneg
  have hM := h.M_ge
  have hM0 := h.M_pos
  have haK := h.aK_nonneg
  have c0 := hC.one_le
  have w := weight_nonneg
  have hn := norm_nonneg u
  have hsx := size_pos x
  have hs1 := one_le_size x
  have hCM : C * M ≤ F ^ 2 * K := by
    calc _ ≤ F * (F * K) := by gcongr; exact h.M_le
      _ = _ := by ring
  -- the weight is at least `1/2`
  have hw : 1 / 2 ≤ Bg.weight 0 (1 / 10) M x := by
    have h1 : 1 / 10 * ‖latticePoint x‖ / M ≤ 1 / 10 := by
      rw [div_le_iff₀ hM0]; linarith [h.K_le]
    have h2 := Real.add_one_le_exp (-(1 / 10 * ‖latticePoint x‖ / M))
    simp only [Bg.weight, pow_zero, div_one]
    linarith
  have s1 := hC.conv.summable M x 0 1 hM (by norm_num) (by norm_num)
  have b1 := hC.conv.le M x 0 1 hM (by norm_num) (by norm_num)
  simp only [show max 0 1 = 1 from rfl, show min 0 1 = 0 from rfl, Bg.weightSum] at b1
  have hwle := weight_le_one (a := 0) (κ := 1 / 10) (by norm_num) hM0 x
  have k1 := osc_conv_near (I := I) (w := LocalSpace.coord ℓ) (F := F) (c := F * (K ^ 2)⁻¹)
    (d := a * F * ‖u‖) (e := F * (K ^ 2)⁻¹ * size x) (p := Bg.weight 0 (1 / 4) M)
    (m := fun _ => 1) (n := Bg.weight 1 (1 / 10) M) (B := F ^ 2 * K) (B' := F ^ 2 * K)
    (by positivity) (by positivity) (by positivity) hF.le (w _ _ _) (fun _ => zero_le_one)
    h.H_exp (fun j y => (h.β_sub x j y).trans_eq (by ring)) h.β_odd hA' h.I_le h.coord_le
    (fun y => h.norm_T_P' y u) (h.even' u hu) (hC.conv.summable_one M 1 hM)
    ⟨s1, b1.trans ((mul_le_of_le_one_right (by positivity) hwle).trans hCM)⟩
    ⟨by simpa using hC.conv.summable_one M 1 hM, by
      simpa using (hC.conv.sum_le M 1 hM).trans hCM⟩ hS₁
  have hB : C * (Real.log (2 * M) * size x + M) ≤ 2 * F ^ 2 * K * size x := by
    have hl : 0 ≤ Real.log (2 * M) := weightSum_nonneg hM 2
    calc _ ≤ F * (F * size x + F * K) := by
          gcongr
          · exact h.log_le
          · exact h.M_le
      _ ≤ F * (F * (K * size x) + F * (K * size x)) := by gcongr <;> nlinarith
      _ = _ := by ring
  have e0 : (fun y => (size (x - y))⁻¹ * (size y)⁻¹ * (size y * Bg.weight 0 (1 / 10) M y)) =
      fun y => (size (x - y))⁻¹ * Bg.weight 0 (1 / 10) M y := by
    ext y
    have := (size_pos y).ne'
    field_simp
  have k2 := osc_conv_near (I := I) (w := LocalSpace.coord ℓ) (F := F) (c := F)
    (d := a * ((F + t) * (K ^ 2)⁻¹) * ‖u‖) (e := F * size x) (p := Bg.weight 2 (1 / 4) M)
    (m := fun y => (size (x - y))⁻¹ * (size y)⁻¹)
    (n := fun y => size y * Bg.weight 0 (1 / 10) M y) (B := 2 * F ^ 2 * K * size x)
    (B' := F ^ 2 * K) hF.le (by positivity) (by positivity) hF.le (w _ _ _)
    (fun z => mul_nonneg (inv_nonneg.2 (size_pos _).le) (inv_nonneg.2 (size_pos _).le))
    h.G_exp (h.α_sub x) h.α_odd hA h.I_le h.coord_le
    (fun y => h.norm_T_sub (ih y))
    (fun y => by simp only [map_sub, h.even u hu y, h.even' u hu y])
    (summable_mul_weight hM 0) ⟨(hC.second M x hM).1, (hC.second M x hM).2.trans hB⟩
    (by
      rw [e0]
      exact ⟨(hC.near M x hM (hx.trans h.K_le)).1,
        (hC.near M x hM (hx.trans h.K_le)).2.trans hCM⟩) hS₂
  refine (osc_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  have e1 : F * (K ^ 2)⁻¹ * (a * F * ‖u‖) * (F ^ 2 * K) +
      2 * F ^ 2 * (F * (K ^ 2)⁻¹ * size x) * (a * F * ‖u‖) * (F ^ 2 * K) +
      (F * (a * ((F + t) * (K ^ 2)⁻¹) * ‖u‖) * (2 * F ^ 2 * K * size x) +
        2 * F ^ 2 * (F * size x) * (a * ((F + t) * (K ^ 2)⁻¹) * ‖u‖) * (F ^ 2 * K)) =
      (F ^ 4 * (a * K) * 1 + (2 * (F ^ 6 * (a * K)) + 2 * (F ^ 4 * (a * K)) +
        2 * (F ^ 3 * (a * K) * t) + 2 * (F ^ 6 * (a * K)) + 2 * (F ^ 5 * (a * K) * t)) * size x) *
        ((K ^ 2)⁻¹ * ‖u‖) := by ring
  rw [e1]
  have e2 := mul_le_mul_of_nonneg_right (h.F_pow (show 4 ≤ 6 by norm_num)) haK
  have e3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.F_pow (show 3 ≤ 5 by norm_num)) haK) ht
  have e4 : 0 ≤ F ^ 6 * (a * K) := by positivity
  have e5 : 0 ≤ F ^ 5 * (a * K) * t := by positivity
  calc _ ≤ (F ^ 6 * (a * K) * size x + (6 * (F ^ 6 * (a * K)) +
          4 * (F ^ 5 * (a * K) * t)) * size x) * ((K ^ 2)⁻¹ * ‖u‖) := by
        have e6 : 2 * (F ^ 6 * (a * K)) + 2 * (F ^ 4 * (a * K)) + 2 * (F ^ 3 * (a * K) * t) +
            2 * (F ^ 6 * (a * K)) + 2 * (F ^ 5 * (a * K) * t) ≤
            6 * (F ^ 6 * (a * K)) + 4 * (F ^ 5 * (a * K) * t) := by linarith
        have e7 := mul_le_mul_of_nonneg_right e6 hsx.le
        have e8 := mul_le_mul_of_nonneg_left hs1 e4
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (14 * F ^ 6 * (a * K) + 8 * F ^ 5 * (a * K) * t) *
          ((K ^ 2)⁻¹ * (size x * (1 / 2)) * ‖u‖) := by ring
    _ ≤ _ := by gcongr

/-- The difference for an even source. -/
theorem even_sub (z : Fin 2 → ℤ) (u : SourceSpace) (hu : ρ u = u) :
    ((P' z u - R' z u) - (P z u - R z u)).osc ≤ 28 * F ^ 6 * (a * K) *
      ((K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 10) M z) * ‖u‖) := by
  have hF := h.F_pos
  have hK := h.K_pos
  have haK := h.aK_nonneg
  have w := weight_nonneg
  have h1 := absorb (f := fun x => ((P' x u - R' x u) - (P x u - R x u)).osc)
    (w := fun x => (K ^ 2)⁻¹ * (size x * Bg.weight 0 (1 / 10) M x) * ‖u‖)
    (a := 14 * F ^ 6 * (a * K)) (t₀ := 3 * F * K ^ 2) (by positivity) (by positivity)
    (fun x => mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (size_pos x).le (w _ _ _ _)))
      (norm_nonneg _)) ?_ ?_ z
  · exact h1.trans_eq (by ring)
  · intro x
    have h2 := h.P'_osc x u
    have h3 := h.P_osc x u
    have h4 := h.R_sub x u
    have hW : 0 ≤ size x * Bg.weight 0 (1 / 10) M x := mul_nonneg (size_pos x).le (w _ _ _ _)
    have h5 : Bg.weight 1 (1 / 10) M x ≤ size x * Bg.weight 0 (1 / 10) M x := by
      refine (weight_mono (show 0 ≤ 1 by norm_num) (by norm_num) le_rfl h.M_pos le_rfl x).trans ?_
      exact le_mul_of_one_le_left (w _ _ _ _) (one_le_size x)
    have h6 : (P' x u - R' x u) - (P x u - R x u) = (P' x u - P x u) - (R' x u - R x u) := by abel
    have h7 : (K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.K_ge)
    have hn := norm_nonneg u
    rw [h6]
    refine (osc_sub_le _ _).trans ((add_le_add_left (osc_sub_le _ _) _).trans ?_)
    have h8 : F * Bg.weight 1 (1 / 10) M x * ‖u‖ ≤
        F * (size x * Bg.weight 0 (1 / 10) M x) * ‖u‖ := by gcongr
    have h9 : F * (K ^ 2)⁻¹ * (size x * Bg.weight 0 (1 / 10) M x) * ‖u‖ ≤
        F * 1 * (size x * Bg.weight 0 (1 / 10) M x) * ‖u‖ := by gcongr
    have h10 : 3 * F * K ^ 2 * ((K ^ 2)⁻¹ * (size x * Bg.weight 0 (1 / 10) M x) * ‖u‖) =
        3 * (F * (size x * Bg.weight 0 (1 / 10) M x) * ‖u‖) := by field_simp
    rw [h10]
    linarith
  · intro t ht ih x
    obtain ⟨S₁, S₂, hS₁, hS₂, e⟩ := h.split x u
    rw [e]
    have h2 : (S₁ + S₂).osc ≤ (14 * F ^ 6 * (a * K) + 8 * F ^ 5 * (a * K) * t) *
        ((K ^ 2)⁻¹ * (size x * Bg.weight 0 (1 / 10) M x) * ‖u‖) := by
      rcases le_total K ‖latticePoint x‖ with hx | hx
      · exact h.even_far ht hx hS₁ hS₂ ih
      · exact h.even_near ht hx hu hS₁ hS₂ ih
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (size_pos x).le (w _ _ _ _))) (norm_nonneg _)))
    linarith [mul_le_mul_of_nonneg_right h.small ht]

/-- The bounds for a general source, the sum of an even and of an odd one. -/
theorem bounds (z : Fin 2 → ℤ) (v w : SourceSpace) (n : ℝ) (hv : ρ v = v) (hw : ρ w = -w)
    (hv' : ‖v‖ ≤ n) (hw' : ‖w‖ ≤ n) :
    ((P' z (v + w) - R' z (v + w)) - (P z (v + w) - R z (v + w))).osc ≤
      38 * F ^ 6 * (a * K) * ((K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 10) M z) * n) := by
  have hF := h.F_pos
  have hK := h.K_pos
  have haK := h.aK_nonneg
  have h0 := weight_nonneg 0 (1 / 10) M z
  have hs := one_le_size z
  have hn : 0 ≤ n := (norm_nonneg v).trans hv'
  have e : (P' z (v + w) - R' z (v + w)) - (P z (v + w) - R z (v + w)) =
      ((P' z v - R' z v) - (P z v - R z v)) + ((P' z w - R' z w) - (P z w - R z w)) := by
    simp only [map_add]; abel
  rw [e]
  refine (osc_add_le _ _).trans ((add_le_add (h.even_sub z v hv) (h.odd_sub z w hw)).trans ?_)
  have h1 : 28 * F ^ 6 * (a * K) * ((K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 10) M z) * ‖v‖) ≤
      28 * F ^ 6 * (a * K) * ((K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 10) M z) * n) := by
    have := size_pos z
    gcongr
  have h2 : 10 * F ^ 5 * (a * K) * ((K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) M z * ‖w‖) ≤
      10 * F ^ 6 * (a * K) * ((K ^ 2)⁻¹ * (size z * Bg.weight 0 (1 / 10) M z) * n) := by
    have h3 := h.F_pow (show 5 ≤ 6 by norm_num)
    have h4 := le_mul_of_one_le_left h0 hs
    gcongr
  linarith

end Dot

end PlanarDrift.FlowMeanDot
