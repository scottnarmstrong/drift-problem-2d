module

public import PlanarDrift.Proofs.Flow.Bonds.SumDiff
public import PlanarDrift.Proofs.Flow.Bonds.SumSeries

/-! The corrections of the coordinates and of `|x|²` (`u.s7.xhat`, §7.5) in terms of the sums
`∑ R̄ x` and `∑ x_i R̄ x`, and their bounds at one length and at two lengths. -/

public section

namespace PlanarDrift.FlowBonds

/-- The term `γ 𝖱̄ 𝖣̄ |x|²` near `0`; `w = 𝖣̄ |x|²` and `v i = 𝖣̄ x_i`. -/
@[expose] noncomputable def hatTerm {ℓ : ℕ} (γ : ℝ) (Sm : SourceSpace →L[ℝ] LocalSpace ℓ)
    (Zm : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ) (w : SourceSpace) (v : Fin 2 → SourceSpace) :
    LocalSpace ℓ := γ • Sm w - (2 : ℝ) • (γ • Zm 0 (v 0) + γ • Zm 1 (v 1))

variable {ℓ : ℕ} {K K' F γ γ' a d : ℝ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
  {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {ρ : SourceSpace →L[ℝ] SourceSpace}
  {I : SourceSpace →L[ℝ] ℝ} {J : Fin 2 → SourceSpace →L[ℝ] ℝ} {m : LocalSpace ℓ →L[ℝ] ℝ}
  {S Sm S' Sm' : SourceSpace →L[ℝ] LocalSpace ℓ}
  {Z Zm Z' Zm' : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ}

theorem osc_hat_le {p x y : LocalSpace ℓ} {A B : ℝ} (hp : p.osc ≤ A) (hx : x.osc ≤ B)
    (hy : y.osc ≤ B) : (p - (2 : ℝ) • (x + y)).osc ≤ A + 4 * B := by
  have h1 := osc_sub_le p ((2 : ℝ) • (x + y))
  have h2 := osc_smul_le 2 (x + y)
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
  linarith [osc_add_le x y]

namespace SumPair

variable (hf : SumFrame a T s ρ I J m) (h : SumPair K F γ T s ρ I m S Sm Z Zm)
include hf h

omit hf in
theorem osc_smul_le' (w : LocalSpace ℓ) : (γ • w).osc ≤ w.osc := by
  refine (osc_smul_le γ w).trans ?_
  rw [abs_of_nonneg h.nonneg]
  exact mul_le_of_le_one_left (osc_nonneg w) h.le_one

theorem osc_Sm_le (hs : F * a ≤ 1 / 2) (u : SourceSpace) : (Sm u).osc ≤ 2 * F * ‖u‖ := by
  have e : Sm u = bounded K γ T I Sm u + (K ^ 2 * psi γ T I Sm u) • LocalSpace.one ℓ := by
    rw [bounded_apply]; abel
  rw [e, osc_add_const]
  exact (osc_le_norm _).trans (h.bounded_le hf hs u)

theorem hatTerm_le (hs : F * a ≤ 1 / 2) {w : SourceSpace} {v : Fin 2 → SourceSpace} {q : ℝ}
    (hw : ‖w‖ ≤ q) (hv : ∀ i, ‖v i‖ ≤ q) (ho : ∀ i, ρ (v i) = -v i) :
    (hatTerm γ Sm Zm w v).osc ≤ 18 * F * q := by
  have hF := h.F_nonneg
  have h1 : (γ • Sm w).osc ≤ 2 * F * q :=
    (h.osc_smul_le' _).trans ((h.osc_Sm_le hf hs w).trans (by gcongr))
  have h2 : ∀ i, (γ • Zm i (v i)).osc ≤ 4 * F * q := fun i =>
    (h.osc_smul_le' _).trans ((h.first_le hf hs i (ho i)).trans (by gcongr; exact hv i))
  exact (osc_hat_le h1 (h2 0) (h2 1)).trans_eq (by ring)

end SumPair

namespace SumDiff

variable (h : SumDiff K K' F γ γ' a d T s ρ I J m S Sm S' Sm' Z Zm Z' Zm')
include h

/-- The bounded parts, with the factors `γ`. -/
theorem smul_bounded_sub_le (u : SourceSpace) :
    ‖γ' • bounded K' γ' T I Sm' u - γ • bounded K γ T I Sm u‖ ≤ 8 * F * d * ‖u‖ := by
  have hd := h.d_nonneg
  have e : γ' • bounded K' γ' T I Sm' u - γ • bounded K γ T I Sm u =
      (γ' - γ) • bounded K' γ' T I Sm' u +
        γ • (bounded K' γ' T I Sm' u - bounded K γ T I Sm u) := by module
  rw [e]
  have h1 := (h.norm_gamma_smul_le (bounded K' γ' T I Sm' u)).trans
    (mul_le_mul_of_nonneg_left (h.pair'.bounded_le h.frame h.small u) hd)
  have h2 := (h.norm_smul_le' (bounded K' γ' T I Sm' u - bounded K γ T I Sm u)).trans
    (h.bounded_sub_le u)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem osc_smul_Sm_sub_le (u : SourceSpace) :
    (γ' • Sm' u - γ • Sm u).osc ≤ 8 * F * d * ‖u‖ := by
  have e : γ' • Sm' u - γ • Sm u =
      (γ' • bounded K' γ' T I Sm' u - γ • bounded K γ T I Sm u) +
        (γ' * (K' ^ 2 * psi γ' T I Sm' u) - γ * (K ^ 2 * psi γ T I Sm u)) •
          LocalSpace.one ℓ := by
    rw [bounded_apply, bounded_apply]; module
  rw [e, osc_add_const]
  exact (osc_le_norm _).trans (h.smul_bounded_sub_le u)

theorem osc_smul_Zm_sub_le (i : Fin 2) {u : SourceSpace} (hu : ρ u = -u) :
    (γ' • Zm' i u - γ • Zm i u).osc ≤ 24 * F * d * ‖u‖ := by
  have hd := h.d_nonneg
  have e : γ' • Zm' i u - γ • Zm i u = (γ' - γ) • Zm' i u + γ • (Zm' i u - Zm i u) := by module
  rw [e]
  have h1 : ((γ' - γ) • Zm' i u).osc ≤ d * (4 * F * ‖u‖) := (osc_smul_le _ _).trans
    (mul_le_mul h.gamma (h.pair'.first_le h.frame h.small i hu) (osc_nonneg _) hd)
  have h2 := (h.pair.osc_smul_le' (Zm' i u - Zm i u)).trans (h.first_sub_le i hu)
  exact (osc_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem hatTerm_sub_le {w : SourceSpace} {v : Fin 2 → SourceSpace} {q : ℝ}
    (hw : ‖w‖ ≤ q) (hv : ∀ i, ‖v i‖ ≤ q) (ho : ∀ i, ρ (v i) = -v i) :
    (hatTerm γ' Sm' Zm' w v - hatTerm γ Sm Zm w v).osc ≤ 104 * F * d * q := by
  have hF := h.pair.F_nonneg
  have hd := h.d_nonneg
  have e : hatTerm γ' Sm' Zm' w v - hatTerm γ Sm Zm w v = (γ' • Sm' w - γ • Sm w) -
      (2 : ℝ) • ((γ' • Zm' 0 (v 0) - γ • Zm 0 (v 0)) + (γ' • Zm' 1 (v 1) - γ • Zm 1 (v 1))) := by
    rw [hatTerm, hatTerm]; module
  rw [e]
  have h1 : (γ' • Sm' w - γ • Sm w).osc ≤ 8 * F * d * q :=
    (h.osc_smul_Sm_sub_le w).trans (by gcongr)
  have h2 : ∀ i, (γ' • Zm' i (v i) - γ • Zm i (v i)).osc ≤ 24 * F * d * q := fun i =>
    (h.osc_smul_Zm_sub_le i (ho i)).trans (by gcongr; exact hv i)
  exact (osc_hat_le h1 (h2 0) (h2 1)).trans_eq (by ring)

end SumDiff

variable {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

theorem linearHat_eq (h : IsSummableBond R) (T : LocalSpace ℓ →L[ℝ] SourceSpace) (i : Fin 2) :
    linearHat K R T i = LocalSpace.coord ℓ i +
      (1 - (K ^ 2)⁻¹) • sumBond R (T (LocalSpace.coord ℓ i)) := by
  rw [linearHat, ((Equiv.neg _).hasSum_iff.2 (h.hasSum (T (LocalSpace.coord ℓ i)))).tsum_eq.symm]
  rfl

theorem squareHat_eq (h : IsSummableBond R) (T : LocalSpace ℓ →L[ℝ] SourceSpace) :
    squareHat K R T = LocalSpace.sq ℓ + hatTerm (1 - (K ^ 2)⁻¹) (sumBond R) (firstBond R)
      (T (LocalSpace.sq ℓ)) fun i => T (LocalSpace.coord ℓ i) := by
  have h1 := (h.hasSum (T (LocalSpace.sq ℓ))).sub
    (((h.hasSum_first 0 (T (LocalSpace.coord ℓ 0))).add
      (h.hasSum_first 1 (T (LocalSpace.coord ℓ 1)))).const_smul (2 : ℝ))
  have h2 : HasSum (fun z : Fin 2 → ℤ =>
      R (-z) (T (LocalSpace.sq ℓ + ∑ i, (2 * (z i : ℝ)) • LocalSpace.coord ℓ i))) _ :=
    hasSum_congr' ((Equiv.neg _).hasSum_iff.2 h1) fun z => by
      simp only [Fin.sum_univ_two, map_add, map_smul, Function.comp_apply, Equiv.neg_apply,
        Pi.neg_apply, Int.cast_neg]
      module
  rw [squareHat, h2.tsum_eq, hatTerm]
  module

/-! ### The functionals -/

theorem meanFunctional_eq (h : IsSummableBond R) (hm : ∀ w, m w = w.mean) (u : SourceSpace) :
    meanFunctional K R u = (K ^ 2)⁻¹ * m (sumBond R u) := by
  rw [meanFunctional, ← ((h.hasSum u).mapL m).tsum_eq]
  simp only [hm]

theorem momentFunctional_eq (h : IsSummableBond R) (hm : ∀ w, m w = w.mean) {i : Fin 2}
    {n : LocalSpace ℓ →L[ℝ] ℝ} (hn : ∀ w, n w = w.moment i) (u : SourceSpace) :
    momentFunctional K R i u = (K ^ 2)⁻¹ * (m (firstBond R i u) + n (sumBond R u)) := by
  rw [momentFunctional, ← (((h.hasSum_first i u).mapL m).add ((h.hasSum u).mapL n)).tsum_eq]
  simp only [hm, hn]
  simp only [← hm]
  simp

end PlanarDrift.FlowBonds
