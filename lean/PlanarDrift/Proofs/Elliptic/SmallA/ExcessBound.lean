module

public import PlanarDrift.Proofs.Bg.Spaces.Rot
public import PlanarDrift.Proofs.Elliptic.CoarseBasic
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells
public import PlanarDrift.Statements.Elliptic.Small
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `BC.ExcessBound` (Lemma 5.1 (iii), §5.1, proof §5.1): the constant competitors in
(3.9) bound the defect of every cell. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace SmallA

/-- The integrand of (3.9) for the constant competitors, §5.1. -/
theorem competitor_eq {σ ρ k t : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (ht : t = 1 ∨ t = -1) {e : Plane}
    (he : ‖e‖ = 1) :
    ρ * ‖(√σ)⁻¹ • e‖ ^ 2 + ρ⁻¹ * ‖(t * √σ) • e + k • rot ((√σ)⁻¹ • e)‖ ^ 2 =
      2 + ((ρ - σ) ^ 2 + k ^ 2) / (ρ * σ) := by
  have ht2 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
  have hs : 0 < √σ := Real.sqrt_pos.2 hσ
  have hs2 : √σ ^ 2 = σ := Real.sq_sqrt hσ.le
  have h1 : ⟪e, rot e⟫ = 0 := by rw [real_inner_comm, Spaces.inner_rot_self]
  rw [Spaces.rot_smul, smul_smul, norm_add_sq_real, norm_smul, norm_smul, norm_smul,
    Spaces.norm_rot, he, real_inner_smul_left, real_inner_smul_right, h1]
  simp only [mul_one, mul_zero, add_zero, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, ht2, hs2]
  field_simp
  ring

theorem defect_le {V : Set Plane} {ρ k : Plane → ℝ} {σ B : ℝ} (hV0 : volume V ≠ 0)
    (hVt : volume V ≠ ∞) (hσ : 3 / 4 ≤ σ) (hB : 0 ≤ B)
    (h : ∀ᵐ x ∂volume.restrict V, 3 / 4 ≤ ρ x ∧ (ρ x - σ) ^ 2 + k x ^ 2 ≤ B ^ 2) :
    defect V ρ k σ ≤ ENNReal.ofReal (2 * B) := by
  have hσ0 : 0 < σ := by linarith
  refine iSup₂_le fun e he => iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal ?_
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h0 : ∀ᵐ x ∂volume.restrict V, 0 ≤ ρ x := h.mono fun x hx => by linarith [hx.1]
  have h1 := Coarse.coarseForm_le h0 k ((√σ)⁻¹ • e)
    ((t * √σ) • e)
  have h2 : ⨍ x in V, (ρ x * ‖(√σ)⁻¹ • e‖ ^ 2 +
      (ρ x)⁻¹ * ‖(t * √σ) • e + k x • rot ((√σ)⁻¹ • e)‖ ^ 2) ≤ ⨍ _ in V, (2 + (2 * B) ^ 2) := by
    rw [setAverage_eq, setAverage_eq]
    refine smul_le_smul_of_nonneg_left (integral_mono_of_nonneg ?_ ?_ ?_) (by positivity)
    · filter_upwards [h] with x hx
      have : 0 ≤ ρ x := by linarith [hx.1]
      simp only [Pi.zero_apply]
      positivity
    · exact integrableOn_const hVt
    · filter_upwards [h] with x hx
      have h3 : 0 < ρ x := by linarith [hx.1]
      rw [competitor_eq hσ0 h3 ht he]
      have h4 : (1 / 2 : ℝ) ≤ ρ x * σ := by nlinarith [hx.1]
      have h5 : ((ρ x - σ) ^ 2 + k x ^ 2) / (ρ x * σ) ≤ (2 * B) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hx.2, sq_nonneg B, mul_le_mul_of_nonneg_left h4 (sq_nonneg B)]
      linarith
  rw [setAverage_const hV0 hVt] at h2
  linarith

end SmallA

theorem BC.ExcessBound.proof : BC.ExcessBound.Stmt := by
  intro z l σ B ρ k hl _ hσ hB h
  refine iSup₂_le fun i K => ?_
  have hc := NormsGrid.cell_subset (z := z) hl K
  have hv : volume (cell z l i K) = ENNReal.ofReal (l / 3 ^ i) ^ 2 :=
    Hoelder.volume_openSquare _ _
  have hp := NormsGrid.side_pos hl i
  have h1 := SmallA.defect_le (V := cell z l i K)
    (by rw [hv]; exact pow_ne_zero _ (ENNReal.ofReal_pos.2 hp).ne')
    (by rw [hv]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hσ hB
    (ae_restrict_of_ae_restrict_of_subset hc h)
  have h2 : (3 : ℝ) ^ (-(i : ℝ) / 96) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have : (0 : ℝ) ≤ i := i.cast_nonneg
      linarith)
  calc _ ≤ 1 * defect (cell z l i K) ρ k σ :=
        mul_le_mul_left (ENNReal.ofReal_le_one.2 h2) _
    _ ≤ _ := by rw [one_mul]; exact h1

end PlanarDrift
