module

public import PlanarDrift.Proofs.Elliptic.Coarse.Cover
public import PlanarDrift.Proofs.Flow.Square.Cells
public import PlanarDrift.Proofs.Flow.Comparison.Gauge
import PlanarDrift.Proofs.Residual.Tests.HaloNorm
public import PlanarDrift.Proofs.Closing.Model1

/-! `Flow.CellSquare.Stmt` (`x.s7.cells`, §7.1): the excess and the residual in a square of
good cells. The bounds of `ρ`, `ρ⁻¹`, `k` which `IsCoeff` asks for are `Gauge.Density.Stmt` and
`Gauge.Residual.Stmt`. -/

public section

open MeasureTheory Set
open scoped ENNReal
open PlanarDrift.FlowComparison (isCoeff_one)

namespace PlanarDrift

namespace FlowSquare

variable {a : ℝ} {b : Plane → Plane}

/-- The residual in the cells of a square of good cells. -/
theorem holderNorm_cell {σ δ : ℝ} {z : Plane} {ℓ : ℕ} (h : IsGoodCells a b σ δ z ℓ)
    (k : Fin 2 → Fin ℓ) :
    holderNorm (1 / 8) (subCentre z ℓ ℓ k) 1 (residual a b 1) ≤ ENNReal.ofReal δ := by
  simpa using (h k).residual

/-- The excess of the cells of a square of good cells. -/
theorem excess_cell {σ δ : ℝ} {z : Plane} {ℓ : ℕ} (h : IsGoodCells a b σ δ z ℓ)
    (k : Fin 2 → Fin ℓ) :
    excess (subCentre z ℓ ℓ k) 1 (density a b 1) (stream a b 1) σ ≤ ENNReal.ofReal δ := by
  have h0 : latticePoint 0 = 0 := by ext i; simp [latticePoint]
  have := (h k).excess 0 (by
    rw [h0, smul_zero, add_zero, inter_self]
    exact ⟨subCentre z ℓ ℓ k, fun i => by simp⟩)
  rwa [h0, smul_zero, add_zero] at this

/-- The residual in a square of good cells, at the points. -/
theorem residual_bounds (hR : Gauge.Residual.Stmt) (ha : 0 ≤ a) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {σ δ : ℝ} (hδ : 0 ≤ δ) {z : Plane} {ℓ : ℕ}
    (h : IsGoodCells a b σ δ z ℓ) :
    (∀ x ∈ openSquare z ℓ, ‖residual a b 1 x‖ ≤ δ) ∧
      ∀ x ∈ openSquare z ℓ, ∀ y ∈ openSquare z ℓ,
        ‖residual a b 1 x - residual a b 1 y‖ ≤ 4 * δ * ‖x - y‖ ^ (1 / 8 : ℝ) := by
  obtain ⟨C', h'⟩ := hR a
  have hc := (h' a 1 b ha one_pos (by simp) hb hb1).1.continuous
  exact holder_of_cells hc hδ (holderNorm_cell h)

end FlowSquare

open FlowSquare

/-- `x.s7.cells`, §7.1. -/
theorem Flow.CellSquare.proof : Flow.CellSquare.Stmt := by
  have hD := Gauge.Density.proof
  have hR := Gauge.Residual.proof
  obtain ⟨C, hC, hS⟩ := TK.SquaresCover.proof
  refine ⟨C + 5, by positivity, fun a σ δ b z ℓ ha hb hb1 hσ hδ hℓ h => ⟨fun y s hs hsub => ?_, ?_⟩⟩
  · have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    have e1 : (ℓ : ℝ) / ℓ = 1 := div_self hℓ'.ne'
    have hd := Triadic.pairwise_disjoint_subSquare z hℓ'.le ℓ
    have h0 := Triadic.volume_subSquares_compl z hℓ' (N := ℓ) hℓ
    simp only [e1] at hd h0
    classical
    refine (hS y s 1 σ δ _ _ (Finset.univ.image (subCentre z ℓ ℓ)) (by linarith) one_pos
      (by linarith [hσ.1]) (isCoeff_one hD hR ha hb hb1 _) ?_ ?_ ?_).trans ?_
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hne
      exact hd fun hk => hne (by rw [hk])
    · refine measure_mono_null (fun x hx => (mem_sdiff _).2 ⟨hsub hx.1, fun hx' => hx.2 ?_⟩) h0
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
      exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k), hk⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨k, rfl⟩
      exact excess_cell h k
    · rw [max_eq_left (by rw [div_le_one (by linarith)]; exact hs), Real.one_rpow, mul_one]
      gcongr
      linarith
  · have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    obtain ⟨h1, h2⟩ := residual_bounds hR ha hb hb1 hδ h
    refine (ResidualTests.holderNorm_le_of_bounds (by norm_num) (by linarith) (by positivity) h1
        h2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h3 : (ℓ : ℝ) ^ (1 / 8 : ℝ) ≤ ℓ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hℓ' (by norm_num : (1 / 8 : ℝ) ≤ 1)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 4 * δ)
    have h5 := mul_le_mul_of_nonneg_right hℓ' hδ
    have h6 : 0 ≤ C * (ℓ * δ) := by positivity
    linarith

end PlanarDrift

end
