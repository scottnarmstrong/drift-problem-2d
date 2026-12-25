module

public import PlanarDrift.Proofs.Flow.Bonds.SumAlgebra

/-! The sums of the bonds over all positions at two lengths `K ≤ K' ≤ 2K`: the differences, with the
factor `d = K⁻²` (difference V2 for the derivatives `K∂_K` in Lemma 7.6 (iii), (iv)). -/

public section

namespace PlanarDrift.FlowBonds

variable {ℓ : ℕ} {K K' F γ γ' a d : ℝ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
  {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {ρ : SourceSpace →L[ℝ] SourceSpace}
  {I : SourceSpace →L[ℝ] ℝ} {J : Fin 2 → SourceSpace →L[ℝ] ℝ} {m : LocalSpace ℓ →L[ℝ] ℝ}
  {S Sm S' Sm' : SourceSpace →L[ℝ] LocalSpace ℓ}
  {Z Zm Z' Zm' : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ}

/-- The sums at two lengths. -/
structure SumDiff (K K' F γ γ' a d : ℝ) (T : LocalSpace ℓ →L[ℝ] SourceSpace)
    (s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) (ρ : SourceSpace →L[ℝ] SourceSpace)
    (I : SourceSpace →L[ℝ] ℝ) (J : Fin 2 → SourceSpace →L[ℝ] ℝ) (m : LocalSpace ℓ →L[ℝ] ℝ)
    (S Sm S' Sm' : SourceSpace →L[ℝ] LocalSpace ℓ)
    (Z Zm Z' Zm' : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ) : Prop where
  frame : SumFrame a T s ρ I J m
  pair : SumPair K F γ T s ρ I m S Sm Z Zm
  pair' : SumPair K' F γ' T s ρ I m S' Sm' Z' Zm'
  small : F * a ≤ 1 / 2
  d_nonneg : 0 ≤ d
  gamma : |γ' - γ| ≤ d
  error : ∀ u, ‖freeError K' I S' u - freeError K I S u‖ ≤ F * d * ‖u‖
  first : ∀ i u, ρ u = -u → (Z' i u - Z i u).osc ≤ F * d * ‖u‖

namespace SumDiff

variable (h : SumDiff K K' F γ γ' a d T s ρ I J m S Sm S' Sm' Z Zm Z' Zm')
include h

theorem fad (u : SourceSpace) : F * a * (d * ‖u‖) ≤ 1 / 2 * (d * ‖u‖) :=
  mul_le_mul_of_nonneg_right h.small (mul_nonneg h.d_nonneg (norm_nonneg u))

theorem norm_x_le (u : SourceSpace) : ‖T (Sm' u)‖ ≤ ‖u‖ := by
  refine (h.pair'.norm_T_Sm_le h.frame h.small u).trans ?_
  nlinarith [h.small, norm_nonneg u]

theorem norm_gamma_smul_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) :
    ‖(γ' - γ) • x‖ ≤ d * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h.gamma (norm_nonneg x)

theorem norm_smul_le' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) :
    ‖γ • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.pair.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg x) h.pair.le_one

theorem T_sub (u : SourceSpace) : T (Sm' u) - T (Sm u) =
    T (bounded K' γ' T I Sm' u - bounded K γ T I Sm u) := by
  rw [map_sub, ← SumPair.T_bounded h.frame, ← SumPair.T_bounded h.frame]

/-- The bounded parts of the sums at the two lengths. -/
theorem bounded_sub_le (u : SourceSpace) :
    ‖bounded K' γ' T I Sm' u - bounded K γ T I Sm u‖ ≤ 6 * F * d * ‖u‖ := by
  have hF := h.pair.F_nonneg
  have hd := h.d_nonneg
  have ha := h.frame.a_nonneg
  set D := bounded K' γ' T I Sm' u - bounded K γ T I Sm u with hD
  set x' := T (Sm' u) with hx'
  have hx : T (Sm u) = x' - T D := by rw [hD, ← h.T_sub]; abel
  have e : D = (freeError K' I S' u - freeError K I S u) + ((γ' - γ) • freeError K' I S' x' +
      (γ • (freeError K' I S' x' - freeError K I S x') + γ • freeError K I S (T D))) := by
    obtain ⟨t, ht⟩ : ∃ t, t = T D := ⟨_, rfl⟩
    rw [← ht] at hx ⊢
    rw [hD, h.pair'.bounded_eq h.frame, h.pair.bounded_eq h.frame, ← SumPair.T_bounded h.frame,
      ← SumPair.T_bounded h.frame, ← hx', hx, map_sub]
    module
  have h1 := h.error u
  have h2 := (h.norm_gamma_smul_le (freeError K' I S' x')).trans
    (mul_le_mul_of_nonneg_left ((h.pair'.norm_freeError_le x').trans
      (mul_le_mul_of_nonneg_left (h.norm_x_le u) hF)) hd)
  have h3 := ((h.norm_smul_le' (freeError K' I S' x' - freeError K I S x')).trans
    (h.error x')).trans (mul_le_mul_of_nonneg_left (h.norm_x_le u) (by positivity))
  have h4 : ‖γ • freeError K I S (T D)‖ ≤ 1 / 2 * ‖D‖ :=
    calc _ ≤ F * (a * ‖D‖) := (h.norm_smul_le' _).trans ((h.pair.norm_freeError_le _).trans
          (by gcongr; exact h.frame.T_norm_le _))
      _ = F * a * ‖D‖ := by ring
      _ ≤ _ := by gcongr; exact h.small
  have h5 : ‖D‖ ≤ F * d * ‖u‖ + (d * (F * ‖u‖) + (F * d * ‖u‖ + 1 / 2 * ‖D‖)) := by
    conv_lhs => rw [e]
    exact (norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans
      (add_le_add h2 ((norm_add_le _ _).trans (add_le_add h3 h4)))))
  linarith

theorem norm_x_sub_le (u : SourceSpace) : ‖T (Sm' u) - T (Sm u)‖ ≤ 6 * (F * a) * d * ‖u‖ := by
  rw [h.T_sub]
  calc _ ≤ a * (6 * F * d * ‖u‖) := (h.frame.T_norm_le _).trans
        (mul_le_mul_of_nonneg_left (h.bounded_sub_le u) h.frame.a_nonneg)
    _ = _ := by ring

theorem abs_psi_sub_le (u : SourceSpace) :
    |psi γ' T I Sm' u - psi γ T I Sm u| ≤ 72 * F * a * d * ‖u‖ := by
  have hd := h.d_nonneg
  have e : psi γ' T I Sm' u - psi γ T I Sm u =
      (γ' - γ) • I (T (Sm' u)) + γ • I (T (Sm' u) - T (Sm u)) := by
    rw [psi_apply, psi_apply, map_sub, smul_eq_mul, smul_eq_mul]; ring
  rw [e]
  have h1 := h.norm_gamma_smul_le (I (T (Sm' u)))
  have h2 := h.norm_smul_le' (I (T (Sm' u) - T (Sm u)))
  have h3 := h.frame.I_le (T (Sm' u))
  have h4 := h.frame.I_le (T (Sm' u) - T (Sm u))
  have h5 := h.pair'.norm_T_Sm_le h.frame h.small u
  have h6 := h.norm_x_sub_le u
  have h7 := norm_add_le ((γ' - γ) • I (T (Sm' u))) (γ • I (T (Sm' u) - T (Sm u)))
  simp only [Real.norm_eq_abs] at h1 h2 h7
  have h8 : d * |I (T (Sm' u))| ≤ d * (9 * (2 * (F * a) * ‖u‖)) := by gcongr; linarith
  linarith

/-- The first moments at the two lengths. -/
theorem first_sub_le (i : Fin 2) {u : SourceSpace} (hu : ρ u = -u) :
    (Zm' i u - Zm i u).osc ≤ 20 * F * d * ‖u‖ := by
  have hF := h.pair.F_nonneg
  have hF1 := h.pair.one_le
  have hd := h.d_nonneg
  have ha := h.frame.a_nonneg
  have hn := norm_nonneg u
  set D := Zm' i u - Zm i u with hD
  set x' := T (Sm' u) with hx'
  set x := T (Sm u) with hx
  set y' := T (Zm' i u) with hy'
  have hxo' : ρ x' = -x' := h.pair'.T_Sm_odd h.frame hu
  have hxo : ρ x = -x := h.pair.T_Sm_odd h.frame hu
  have hy : T (Zm i u) = y' - T D := by rw [hD, map_sub]; abel
  have e : D = (Z' i u - Z i u) + ((γ' - γ) • (Z' i x' + S' y') + γ • ((Z' i x' - Z i x') +
      (Z i (x' - x) + ((S' y' - S y') + S (T D))))) := by
    obtain ⟨t, ht⟩ : ∃ t, t = T D := ⟨_, rfl⟩
    rw [← ht] at hy ⊢
    rw [hD, h.pair'.eq_Z, h.pair.eq_Z, ← hx', ← hx, ← hy', hy, map_sub, map_sub]
    module
  have hyn : ‖y'‖ ≤ 2 * ‖u‖ := by
    calc ‖y'‖ ≤ a * (4 * F * ‖u‖) := (h.frame.T_le _).trans
          (by gcongr; exact h.pair'.first_le h.frame h.small i hu)
      _ = 4 * (F * a) * ‖u‖ := by ring
      _ ≤ _ := by nlinarith [h.small]
  have hxn : ‖x' - x‖ ≤ 3 * (d * ‖u‖) := by
    have := h.norm_x_sub_le u
    have := h.fad u
    linarith
  have h1 := h.first i u hu
  have h2 : ((γ' - γ) • (Z' i x' + S' y')).osc ≤ d * (3 * F * ‖u‖) := by
    refine (osc_smul_le _ _).trans (mul_le_mul h.gamma ((osc_add_le _ _).trans ?_)
      (osc_nonneg _) hd)
    have h3 := (h.pair'.first i x' hxo').trans (mul_le_mul_of_nonneg_left (h.norm_x_le u) hF)
    have h4 := (h.pair'.osc_S_le y').trans (mul_le_mul_of_nonneg_left hyn hF)
    linarith
  have h3 := (h.first i x' hxo').trans
    (mul_le_mul_of_nonneg_left (h.norm_x_le u) (mul_nonneg hF hd))
  have h4 := (h.pair.first i (x' - x) (by rw [map_sub, hxo', hxo]; abel)).trans
    (mul_le_mul_of_nonneg_left hxn hF)
  have h5 : (S' y' - S y').osc ≤ F * d * (2 * ‖u‖) := by
    have e2 : S' y' - S y' = (freeError K' I S' y' - freeError K I S y') +
        (K' ^ 2 * I y' - K ^ 2 * I y') • LocalSpace.one ℓ := by
      rw [freeError_apply, freeError_apply]; module
    rw [e2, osc_add_const]
    exact (osc_le_norm _).trans ((h.error y').trans (by gcongr))
  have h6 : (S (T D)).osc ≤ 1 / 2 * D.osc :=
    calc _ ≤ F * (a * D.osc) := (h.pair.osc_S_le _).trans (by gcongr; exact h.frame.T_le _)
      _ = F * a * D.osc := by ring
      _ ≤ _ := by have := osc_nonneg D; gcongr; exact h.small
  have h7 : (γ • ((Z' i x' - Z i x') + (Z i (x' - x) + ((S' y' - S y') + S (T D))))).osc ≤
      F * d * ‖u‖ + (F * (3 * (d * ‖u‖)) + (F * d * (2 * ‖u‖) + 1 / 2 * D.osc)) := by
    refine (osc_smul_le _ _).trans ?_
    rw [abs_of_nonneg h.pair.nonneg]
    refine (mul_le_of_le_one_left (osc_nonneg _) h.pair.le_one).trans ?_
    exact (osc_add_le _ _).trans (add_le_add h3 ((osc_add_le _ _).trans
      (add_le_add h4 ((osc_add_le _ _).trans (add_le_add h5 h6)))))
  have h8 : D.osc ≤ F * d * ‖u‖ + (d * (3 * F * ‖u‖) + (F * d * ‖u‖ + (F * (3 * (d * ‖u‖)) +
      (F * d * (2 * ‖u‖) + 1 / 2 * D.osc)))) := by
    conv_lhs => rw [e]
    exact (osc_add_le _ _).trans (add_le_add h1 ((osc_add_le _ _).trans (add_le_add h2 h7)))
  linarith

theorem abs_I_T_sub_le (i : Fin 2) (u : SourceSpace) :
    |I (T (Zm' i u - Zm i u))| ≤ 180 * F * a * d * ‖u‖ := by
  have hF := h.pair.F_nonneg
  have hd := h.d_nonneg
  have h1 := h.frame.abs_I_T_le (W := Zm' i - Zm i) (c := 20 * F * d) (by positivity)
    (fun u => by simp only [sub_apply, h.pair.Zm_ρ, h.pair'.Zm_ρ, map_sub]; abel)
    (fun u hu => h.first_sub_le i hu) u
  exact h1.trans_eq (by ring)

/-- The functionals `Ψ_i` at the two lengths. -/
theorem abs_moment_sub_le (i : Fin 2) (u : SourceSpace) :
    |γ' * (J i (T (Sm' u)) + I (T (Zm' i u))) - γ * (J i (T (Sm u)) + I (T (Zm i u)))| ≤
      288 * F * a * d * ‖u‖ := by
  have hd := h.d_nonneg
  have e : γ' * (J i (T (Sm' u)) + I (T (Zm' i u))) - γ * (J i (T (Sm u)) + I (T (Zm i u))) =
      (γ' - γ) • (J i (T (Sm' u)) + I (T (Zm' i u))) +
        γ • (J i (T (Sm' u) - T (Sm u)) + I (T (Zm' i u - Zm i u))) := by
    simp only [map_sub, smul_eq_mul]; ring
  rw [e]
  have h1 := h.norm_gamma_smul_le (J i (T (Sm' u)) + I (T (Zm' i u)))
  have h2 := h.norm_smul_le' (J i (T (Sm' u) - T (Sm u)) + I (T (Zm' i u - Zm i u)))
  have h7 := norm_add_le ((γ' - γ) • (J i (T (Sm' u)) + I (T (Zm' i u))))
    (γ • (J i (T (Sm' u) - T (Sm u)) + I (T (Zm' i u - Zm i u))))
  simp only [Real.norm_eq_abs] at h1 h2 h7
  have h3 := h.frame.J_le i (T (Sm' u))
  have h4 := h.frame.J_le i (T (Sm' u) - T (Sm u))
  have h5 := h.pair'.norm_T_Sm_le h.frame h.small u
  have h6 := h.norm_x_sub_le u
  have h8 := h.pair'.abs_I_T_Zm_le h.frame h.small i u
  have h9 := h.abs_I_T_sub_le i u
  have h10 := abs_add_le (J i (T (Sm' u))) (I (T (Zm' i u)))
  have h11 := abs_add_le (J i (T (Sm' u) - T (Sm u))) (I (T (Zm' i u - Zm i u)))
  have h12 : d * |J i (T (Sm' u)) + I (T (Zm' i u))| ≤ d * (54 * (F * a) * ‖u‖) := by
    gcongr; linarith
  linarith

end SumDiff

end PlanarDrift.FlowBonds
