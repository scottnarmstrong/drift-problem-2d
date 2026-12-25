module

public import PlanarDrift.Proofs.Flow.Variance.CellProduct
public import PlanarDrift.Proofs.Bg.Lattice.Sum

/-! `Flow.BondProduct.Stmt`, §7.10: the series over the cells which defines `bondProduct`
converges absolutely, it is a bounded bilinear form of the sources, and its norm is at most
`B B' M²`, up to a power of `ℓ`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace BondProduct

theorem weight_pos (M : ℝ) (y : Fin 2 → ℤ) : 0 < Bg.weight 0 (1 / 10) M y := by
  unfold Bg.weight; positivity

theorem weight_le_one {M : ℝ} (hM : 0 ≤ M) (y : Fin 2 → ℤ) : Bg.weight 0 (1 / 10) M y ≤ 1 := by
  unfold Bg.weight
  rw [pow_zero, div_one, Real.exp_le_one_iff, neg_nonpos]
  positivity

end BondProduct

open BondProduct in
/-- `Flow.BondProduct`: `bondProduct` is a bounded bilinear form, for two bonds with the bounds of
Lemma 7.6 (i). -/
theorem Flow.BondProduct.proof : Flow.BondProduct.Stmt := by
  obtain ⟨C₀, hC₀⟩ := Bg.LatticeSum.proof (1 / 10) (by norm_num)
  refine ⟨max 2 ⌈C₀⌉₊, fun ℓ M B B' R R' hℓ hM hR hR' x => ?_⟩
  obtain ⟨F₀, hF₀, hF₀n⟩ := Flow.CellProduct.proof ℓ hℓ
  have hl : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hB : 0 ≤ B :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hR.norm_le 0)) (weight_pos M 0)
  have hB' : 0 ≤ B' :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hR'.norm_le 0)) (weight_pos M 0)
  obtain ⟨hs, hsum⟩ := hC₀ M 0 hM
  have hterm (u u' : SourceSpace) (y : Fin 2 → ℤ) :
      ‖cellProduct (R y u) (R' (y - x) u')‖ ≤
        (ℓ : ℝ) ^ 2 * B * B' * ‖u‖ * ‖u'‖ * Bg.weight 0 (1 / 10) M y := by
    have h1 : ‖R y u‖ ≤ B * Bg.weight 0 (1 / 10) M y * ‖u‖ :=
      (R y).le_of_opNorm_le (hR.norm_le y) u
    have h2 : ‖R' (y - x) u'‖ ≤ B' * 1 * ‖u'‖ :=
      (R' (y - x)).le_of_opNorm_le ((hR'.norm_le (y - x)).trans
        (mul_le_mul_of_nonneg_left (weight_le_one hM0 _) hB')) u'
    rw [← hF₀]
    refine (F₀.le_of_opNorm₂_le_of_le hF₀n h1 h2).trans_eq ?_
    ring
  have hsummable (u u' : SourceSpace) :
      Summable fun y => cellProduct (R y u) (R' (y - x) u') :=
    Summable.of_norm_bounded (hs.mul_left _) (hterm u u')
  refine ⟨hsummable, ?_⟩
  have hsF (u u' : SourceSpace) : Summable fun y => F₀ (R y u) (R' (y - x) u') := by
    simpa only [hF₀] using hsummable u u'
  have hbond (u u' : SourceSpace) :
      bondProduct R R' x u u' = ∑' y, F₀ (R y u) (R' (y - x) u') := by
    simp only [bondProduct, hF₀]
  let G : SourceSpace →ₗ[ℝ] SourceSpace →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u u' => bondProduct R R' x u u')
      (fun u v u' => by
        simp only [hbond]
        rw [← (hsF u u').tsum_add (hsF v u')]
        exact tsum_congr fun y => by rw [map_add, map_add, add_apply])
      (fun a u u' => by
        simp only [hbond]
        rw [← tsum_const_smul'' a]
        exact tsum_congr fun y => by rw [map_smul, map_smul, smul_apply])
      (fun u u' v' => by
        simp only [hbond]
        rw [← (hsF u u').tsum_add (hsF u v')]
        exact tsum_congr fun y => by rw [map_add, map_add])
      (fun a u u' => by
        simp only [hbond]
        rw [← tsum_const_smul'' a]
        exact tsum_congr fun y => by rw [map_smul, map_smul])
  set C : ℕ := max 2 ⌈C₀⌉₊ with hC
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC₀C : C₀ ≤ (C : ℝ) :=
    (Nat.le_ceil C₀).trans (by exact_mod_cast le_max_right 2 ⌈C₀⌉₊)
  have hG (u u' : SourceSpace) :
      ‖G u u'‖ ≤ (C : ℝ) * (ℓ : ℝ) ^ C * (B * B' * M ^ 2) * ‖u‖ * ‖u'‖ := by
    have h : ‖G u u'‖ ≤
        (ℓ : ℝ) ^ 2 * B * B' * ‖u‖ * ‖u'‖ * ∑' y, Bg.weight 0 (1 / 10) M y :=
      tsum_of_norm_bounded (hs.hasSum.mul_left _) (hterm u u')
    have hw : ∑' y, Bg.weight 0 (1 / 10) M y ≤ (C : ℝ) * M ^ 2 :=
      hsum.trans (mul_le_mul_of_nonneg_right hC₀C (sq_nonneg M))
    have hpow : (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ C := pow_le_pow_right₀ hl hC2
    calc ‖G u u'‖ ≤ (ℓ : ℝ) ^ 2 * B * B' * ‖u‖ * ‖u'‖ * ((C : ℝ) * M ^ 2) :=
          h.trans (mul_le_mul_of_nonneg_left hw (by positivity))
      _ ≤ (ℓ : ℝ) ^ C * B * B' * ‖u‖ * ‖u'‖ * ((C : ℝ) * M ^ 2) := by gcongr
      _ = _ := by ring
  exact ⟨G.mkContinuous₂ _ hG, fun u u' => rfl,
    LinearMap.mkContinuous₂_norm_le _ (by positivity) _⟩

end PlanarDrift
