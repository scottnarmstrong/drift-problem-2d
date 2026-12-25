module

public import PlanarDrift.Proofs.Flow.Bonds.Reflect

/-! The sums of the bonds over all positions, Lemma 7.5 and Lemma 7.6 (iii), (iv), §7.3:
the algebra. `S`, `Z i` stand for `∑ R x`, `∑ x_i R x` with the free bond, `Sm`, `Zm i` for the same
sums with the mean bond. All bounds come from the two equations in `SumPair`. -/

public section

namespace PlanarDrift.FlowBonds

/-- The functionals and the reflections, with their relations. -/
structure SumFrame {ℓ : ℕ} (a : ℝ) (T : LocalSpace ℓ →L[ℝ] SourceSpace)
    (s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) (ρ : SourceSpace →L[ℝ] SourceSpace)
    (I : SourceSpace →L[ℝ] ℝ) (J : Fin 2 → SourceSpace →L[ℝ] ℝ) (m : LocalSpace ℓ →L[ℝ] ℝ) :
    Prop where
  a_nonneg : 0 ≤ a
  T_le : ∀ w, ‖T w‖ ≤ a * w.osc
  T_one : T (LocalSpace.one ℓ) = 0
  T_s : ∀ w, T (s w) = ρ (T w)
  s_one : s (LocalSpace.one ℓ) = LocalSpace.one ℓ
  norm_ρ : ∀ u, ‖ρ u‖ = ‖u‖
  ρ_ρ : ∀ u, ρ (ρ u) = u
  I_ρ : ∀ u, I (ρ u) = I u
  I_le : ∀ u, |I u| ≤ 9 * ‖u‖
  J_le : ∀ i u, |J i u| ≤ 9 * ‖u‖
  m_one : m (LocalSpace.one ℓ) = 1

/-- The sums of the free bond and of the mean bond at the length `K`. -/
structure SumPair {ℓ : ℕ} (K F γ : ℝ) (T : LocalSpace ℓ →L[ℝ] SourceSpace)
    (s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) (ρ : SourceSpace →L[ℝ] SourceSpace)
    (I : SourceSpace →L[ℝ] ℝ) (m : LocalSpace ℓ →L[ℝ] ℝ)
    (S Sm : SourceSpace →L[ℝ] LocalSpace ℓ) (Z Zm : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ) :
    Prop where
  one_le : 1 ≤ F
  nonneg : 0 ≤ γ
  le_one : γ ≤ 1
  error : ∀ u, ‖S u - (K ^ 2 * I u) • LocalSpace.one ℓ‖ ≤ F * ‖u‖
  first : ∀ i u, ρ u = -u → (Z i u).osc ≤ F * ‖u‖
  mean : ∀ u, m (S u) = K ^ 2 * I u
  S_ρ : ∀ u, S (ρ u) = s (S u)
  Z_ρ : ∀ i u, Z i (ρ u) = -s (Z i u)
  Sm_ρ : ∀ u, Sm (ρ u) = s (Sm u)
  Zm_ρ : ∀ i u, Zm i (ρ u) = -s (Zm i u)
  eq_S : ∀ u, Sm u = S u + γ • S (T (Sm u))
  eq_Z : ∀ i u, Zm i u = Z i u + γ • (Z i (T (Sm u)) + S (T (Zm i u)))

variable {ℓ : ℕ} {K F γ a : ℝ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
  {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {ρ : SourceSpace →L[ℝ] SourceSpace}
  {I : SourceSpace →L[ℝ] ℝ} {J : Fin 2 → SourceSpace →L[ℝ] ℝ} {m : LocalSpace ℓ →L[ℝ] ℝ}
  {S Sm : SourceSpace →L[ℝ] LocalSpace ℓ} {Z Zm : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ}

/-- The functional `Ψ` of Lemma 7.6 (iv). -/
@[expose] noncomputable def psi (γ : ℝ) (T : LocalSpace ℓ →L[ℝ] SourceSpace)
    (I : SourceSpace →L[ℝ] ℝ)
    (Sm : SourceSpace →L[ℝ] LocalSpace ℓ) : SourceSpace →L[ℝ] ℝ :=
  I + γ • I.comp (T.comp Sm)

/-- The bounded part of `∑ R̄ x`. -/
@[expose] noncomputable def bounded (K γ : ℝ) (T : LocalSpace ℓ →L[ℝ] SourceSpace)
    (I : SourceSpace →L[ℝ] ℝ) (Sm : SourceSpace →L[ℝ] LocalSpace ℓ) :
    SourceSpace →L[ℝ] LocalSpace ℓ :=
  Sm - (K ^ 2 • psi γ T I Sm).smulRight (LocalSpace.one ℓ)

/-- The bounded part of `∑ R x`. -/
@[expose] noncomputable def freeError (K : ℝ) (I : SourceSpace →L[ℝ] ℝ)
    (S : SourceSpace →L[ℝ] LocalSpace ℓ) : SourceSpace →L[ℝ] LocalSpace ℓ :=
  S - (K ^ 2 • I).smulRight (LocalSpace.one ℓ)

theorem psi_apply (u : SourceSpace) : psi γ T I Sm u = I u + γ * I (T (Sm u)) := by simp [psi]

theorem bounded_apply (u : SourceSpace) : bounded K γ T I Sm u =
    Sm u - (K ^ 2 * psi γ T I Sm u) • LocalSpace.one ℓ := by simp [bounded]

theorem freeError_apply (u : SourceSpace) : freeError K I S u =
    S u - (K ^ 2 * I u) • LocalSpace.one ℓ := by simp [freeError]

theorem S_eq (u : SourceSpace) : S u =
    freeError K I S u + (K ^ 2 * I u) • LocalSpace.one ℓ := by rw [freeError_apply]; abel

theorem osc_S (u : SourceSpace) : (S u).osc = (freeError K I S u).osc := by
  rw [S_eq (K := K) (I := I) (S := S) u, osc_add_const]

namespace SumFrame

variable (h : SumFrame a T s ρ I J m)
include h

theorem T_norm_le (w : LocalSpace ℓ) : ‖T w‖ ≤ a * ‖w‖ :=
  (h.T_le w).trans (mul_le_mul_of_nonneg_left (osc_le_norm w) h.a_nonneg)

theorem T_add_const (w : LocalSpace ℓ) (c : ℝ) : T (w + c • LocalSpace.one ℓ) = T w := by
  rw [map_add, map_smul, h.T_one, smul_zero, add_zero]

/-- The odd part of a source. -/
theorem exists_odd (u : SourceSpace) : ∃ v w : SourceSpace, u = v + w ∧ ρ v = -v ∧ ρ w = w ∧
    ‖v‖ ≤ ‖u‖ ∧ ‖w‖ ≤ ‖u‖ := by
  have h2 := h.norm_ρ u
  refine ⟨(1 / 2 : ℝ) • (u - ρ u), (1 / 2 : ℝ) • (u + ρ u), by module, ?_, ?_, ?_, ?_⟩
  · rw [map_smul, map_sub, h.ρ_ρ]; module
  · rw [map_smul, map_add, h.ρ_ρ]; module
  · rw [norm_smul]
    have := norm_sub_le u (ρ u)
    norm_num; linarith
  · rw [norm_smul]
    have := norm_add_le u (ρ u)
    norm_num; linarith

/-- An operator which maps even sources to odd data does not contribute to the integral. -/
theorem abs_I_T_le {W : SourceSpace →L[ℝ] LocalSpace ℓ} {c : ℝ} (hc : 0 ≤ c)
    (hW : ∀ u, W (ρ u) = -s (W u)) (ho : ∀ u, ρ u = -u → (W u).osc ≤ c * ‖u‖) (u : SourceSpace) :
    |I (T (W u))| ≤ 9 * a * c * ‖u‖ := by
  obtain ⟨v, w, rfl, hv, hw, hv', -⟩ := h.exists_odd u
  have h1 : I (T (W w)) = 0 := by
    have h2 := hW w
    rw [hw] at h2
    have h3 : I (T (W w)) = -I (T (W w)) := by
      conv_lhs => rw [h2, map_neg, h.T_s, map_neg, h.I_ρ]
    linarith
  rw [map_add, map_add, map_add, h1, add_zero]
  have ha := h.a_nonneg
  calc |I (T (W v))| ≤ 9 * ‖T (W v)‖ := h.I_le _
    _ ≤ 9 * (a * (c * ‖v‖)) := by
      gcongr; exact (h.T_le _).trans (by gcongr; exact ho v hv)
    _ ≤ 9 * (a * (c * ‖v + w‖)) := by gcongr
    _ = _ := by ring

end SumFrame

namespace SumPair

variable (hf : SumFrame a T s ρ I J m) (h : SumPair K F γ T s ρ I m S Sm Z Zm)
include hf h

omit hf in
theorem F_nonneg : 0 ≤ F := by linarith [h.one_le]

omit hf in
theorem norm_freeError_le (u : SourceSpace) : ‖freeError K I S u‖ ≤ F * ‖u‖ := by
  rw [freeError_apply]; exact h.error u

omit hf in
theorem osc_S_le (u : SourceSpace) : (S u).osc ≤ F * ‖u‖ := by
  rw [osc_S (K := K) (I := I)]
  exact (osc_le_norm _).trans (h.norm_freeError_le u)

omit h in
theorem T_bounded (u : SourceSpace) : T (Sm u) = T (bounded K γ T I Sm u) := by
  rw [bounded_apply, sub_eq_add_neg, ← neg_smul, hf.T_add_const]

/-- The equation of the bounded part. -/
theorem bounded_eq (u : SourceSpace) : bounded K γ T I Sm u =
    freeError K I S u + γ • freeError K I S (T (bounded K γ T I Sm u)) := by
  have e := h.eq_S u
  rw [← T_bounded hf, bounded_apply, psi_apply, freeError_apply, freeError_apply]
  generalize T (Sm u) = x at *
  rw [e]
  module

theorem bounded_le (hs : F * a ≤ 1 / 2) (u : SourceSpace) :
    ‖bounded K γ T I Sm u‖ ≤ 2 * F * ‖u‖ := by
  have hF := h.F_nonneg
  have h1 := norm_add_le (freeError K I S u) (γ • freeError K I S (T (bounded K γ T I Sm u)))
  rw [← h.bounded_eq hf, norm_smul, Real.norm_eq_abs, abs_of_nonneg h.nonneg] at h1
  have h2 := mul_le_of_le_one_left (norm_nonneg (freeError K I S (T (bounded K γ T I Sm u))))
    h.le_one
  have h3 : ‖freeError K I S (T (bounded K γ T I Sm u))‖ ≤ 1 / 2 * ‖bounded K γ T I Sm u‖ :=
    calc _ ≤ F * (a * ‖bounded K γ T I Sm u‖) :=
          (h.norm_freeError_le _).trans (by gcongr; exact hf.T_norm_le _)
      _ = F * a * ‖bounded K γ T I Sm u‖ := by ring
      _ ≤ _ := by gcongr
  linarith [h.norm_freeError_le u]

/-- `T ∑ R̄ x u` is bounded. -/
theorem norm_T_Sm_le (hs : F * a ≤ 1 / 2) (u : SourceSpace) :
    ‖T (Sm u)‖ ≤ 2 * (F * a) * ‖u‖ := by
  rw [T_bounded (K := K) (γ := γ) hf]
  calc _ ≤ a * (2 * F * ‖u‖) := (hf.T_norm_le _).trans (by
        have := hf.a_nonneg; gcongr; exact h.bounded_le hf hs u)
    _ = _ := by ring

omit hf in
theorem mean_Sm (u : SourceSpace) : m (Sm u) = K ^ 2 * psi γ T I Sm u := by
  rw [h.eq_S u, map_add, map_smul, h.mean, h.mean, psi_apply, smul_eq_mul]
  ring

theorem psi_ρ (u : SourceSpace) : psi γ T I Sm (ρ u) = psi γ T I Sm u := by
  rw [psi_apply, psi_apply, h.Sm_ρ, hf.T_s, hf.I_ρ, hf.I_ρ]

theorem psi_odd {u : SourceSpace} (hu : ρ u = -u) : psi γ T I Sm u = 0 := by
  have h1 := h.psi_ρ hf u
  rw [hu, map_neg] at h1
  linarith

theorem bounded_odd {u : SourceSpace} (hu : ρ u = -u) : bounded K γ T I Sm u = Sm u := by
  rw [bounded_apply, h.psi_odd hf hu]; simp

theorem T_Sm_odd {u : SourceSpace} (hu : ρ u = -u) : ρ (T (Sm u)) = -T (Sm u) := by
  rw [← hf.T_s, ← h.Sm_ρ, hu, map_neg, map_neg]

theorem abs_psi_sub_le (hs : F * a ≤ 1 / 2) (u : SourceSpace) :
    |psi γ T I Sm u - I u| ≤ 18 * F * a * ‖u‖ := by
  rw [psi_apply, add_sub_cancel_left, abs_mul, abs_of_nonneg h.nonneg]
  have h1 := h.norm_T_Sm_le hf hs u
  have h2 := hf.I_le (T (Sm u))
  have h3 := mul_le_of_le_one_left (abs_nonneg (I (T (Sm u)))) h.le_one
  nlinarith

/-- The first moments of an odd source, up to constants. -/
theorem first_le (hs : F * a ≤ 1 / 2) (i : Fin 2) {u : SourceSpace} (hu : ρ u = -u) :
    (Zm i u).osc ≤ 4 * F * ‖u‖ := by
  have hF := h.F_nonneg
  have ha := hf.a_nonneg
  have h1 := osc_add_le (Z i u) (γ • (Z i (T (Sm u)) + S (T (Zm i u))))
  rw [← h.eq_Z] at h1
  have h2 := osc_smul_le γ (Z i (T (Sm u)) + S (T (Zm i u)))
  rw [abs_of_nonneg h.nonneg] at h2
  have h3 := mul_le_of_le_one_left (osc_nonneg (Z i (T (Sm u)) + S (T (Zm i u)))) h.le_one
  have h4 := osc_add_le (Z i (T (Sm u))) (S (T (Zm i u)))
  have h5 : (Z i (T (Sm u))).osc ≤ F * ‖u‖ :=
    (h.first i _ (h.T_Sm_odd hf hu)).trans (by
      gcongr
      refine (h.norm_T_Sm_le hf hs u).trans ?_
      nlinarith [norm_nonneg u])
  have h6 : (S (T (Zm i u))).osc ≤ 1 / 2 * (Zm i u).osc :=
    calc _ ≤ F * (a * (Zm i u).osc) := (h.osc_S_le _).trans (by gcongr; exact hf.T_le _)
      _ = F * a * (Zm i u).osc := by ring
      _ ≤ _ := by have := osc_nonneg (Zm i u); gcongr
  linarith [h.first i u hu]

theorem abs_I_T_Zm_le (hs : F * a ≤ 1 / 2) (i : Fin 2) (u : SourceSpace) :
    |I (T (Zm i u))| ≤ 36 * F * a * ‖u‖ := by
  have hF := h.F_nonneg
  refine (hf.abs_I_T_le (c := 4 * F) (by positivity) (h.Zm_ρ i)
    (fun u hu => h.first_le hf hs i hu) u).trans_eq (by ring)

end SumPair

end PlanarDrift.FlowBonds
