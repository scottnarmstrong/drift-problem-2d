module

public import PlanarDrift.Proofs.Flow.Comparison.Regular
public import PlanarDrift.Proofs.Flow.Square.Cells
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Flow.Regular.Stmt` (7.29), §7.7: the norm of order `9/10` in a square is bounded
by the norms in the unit cells. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.FlowSquare (setIntegral_eq_sum_cells)

namespace PlanarDrift.FlowComparison

open Norms

theorem posNorm_le_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) (z : Plane)
    (l : ℝ) (Ψ : Plane → E) : posNorm s z l Ψ ≤ avgNorm 2 z l Ψ + fracSemi s z l Ψ := by
  have h := ENNReal.rpow_add_le_add_rpow (avgNorm 2 z l Ψ ^ 2) (fracSq s z l Ψ)
    (p := 1 / 2) (by norm_num) (by norm_num)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_natCast] at h

/-- The norm of order `-1/10` in a square of `ℓ²` cells. -/
theorem exists_negNorm_cells : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (ℓ : ℕ) (G : Plane → Plane) (M : ℝ),
    1 ≤ ℓ → 0 ≤ M → MemLp G 2 (volume.restrict (openSquare z ℓ)) →
    (∀ k : Fin 2 → Fin ℓ, negNorm (1 / 10) (subCentre z ℓ ℓ k) 1 G ≤ ENNReal.ofReal M) →
    negNorm (1 / 10) z ℓ G ≤ ENNReal.ofReal (C * ℓ * M) := by
  obtain ⟨C, hC, h⟩ := TK.Scaling.proof (1 / 10) (by norm_num) (by norm_num)
  refine ⟨1 + C, by positivity, fun z ℓ G M hℓ hM hG hk => ?_⟩
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  rw [negNorm_le_iff (by positivity)]
  intro Ψ hΨ hΨ1
  have hsub : ∀ k : Fin 2 → Fin ℓ, openSquare (subCentre z ℓ ℓ k) 1 ⊆ openSquare z ℓ := fun k => by
    simpa [div_self hℓ0.ne'] using Triadic.subSquare_subset z hℓ0.le k
  have hpos : ∀ k : Fin 2 → Fin ℓ, posNorm (1 / 10) (subCentre z ℓ ℓ k) 1 Ψ ≤
      ENNReal.ofReal ((1 + C) * ℓ) := fun k => by
    refine (posNorm_le_add (1 / 10) _ 1 Ψ).trans ?_
    have h1 := avgNorm_restrict hℓ0 one_pos (hsub k) Ψ
    have h2 := h Plane z (subCentre z ℓ ℓ k) ℓ 1 hℓ0 one_pos (hsub k) Ψ
    have h3 := (avgNorm_le_posNorm (1 / 10) Ψ).trans hΨ1
    have h4 := (fracSemi_le_posNorm (1 / 10) Ψ).trans hΨ1
    rw [ENNReal.ofReal_one, one_mul] at h2
    have h5 : C * ℓ * (1 / ℓ : ℝ) ^ (1 / 10 : ℝ) ≤ C * ℓ :=
      mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one (by positivity) (by rw [div_le_one hℓ0]; exact hℓ1) (by norm_num))
    calc _ ≤ ENNReal.ofReal (ℓ / 1) * 1 + ENNReal.ofReal (C * ℓ) * 1 :=
          add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
      _ = _ := by
          rw [mul_one, mul_one, div_one, ← ENNReal.ofReal_add hℓ0.le (by positivity)]
          congr 1; ring
  have hcell : ∀ k : Fin 2 → Fin ℓ, ∫ x in openSquare (subCentre z ℓ ℓ k) 1, ⟪G x, Ψ x⟫ ≤
      M * ((1 + C) * ℓ) := fun k => by
    have h1 := pairing_le (z := subCentre z ℓ ℓ k) (G := G) (Ψ := Ψ) one_pos (1 / 10)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hpos k))
    have h2 := h1.trans (mul_le_mul' (hk k) (hpos k))
    rw [← ENNReal.ofReal_mul hM, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rwa [setAverage_eq_integral, squareMeasure_one] at h2
  rw [setAverage_eq, Hoelder.volume_real_openSquare z hℓ0.le,
    setIntegral_eq_sum_cells hℓ (integrable_inner hG hΨ), smul_eq_mul]
  have h1 := Finset.sum_le_sum fun (k : Fin 2 → Fin ℓ) (_ : k ∈ Finset.univ) => hcell k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul] at h1
  push_cast at h1
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

end PlanarDrift.FlowComparison

open PlanarDrift.FlowComparison PlanarDrift.Norms

namespace PlanarDrift

/-- (7.29), §7.7. -/
theorem Flow.Regular.proof_of (hP : TK.Primal.Stmt) (hL : Excess.LocalGauge.Stmt)
    (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt) (hC : Flow.CellSquare.Stmt) :
    Flow.Regular.Stmt := by
  obtain ⟨δ₀, C₁, hδ₀, hC₁, h1⟩ := exists_regular_cell hP hL hD hR hC
  obtain ⟨C₂, hC₂, h2⟩ := exists_negNorm_cells
  obtain ⟨C₃, hC₃, h3⟩ := restrict_funNorm TK.GridChange.proof (s := 1 / 10) (m := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hC₃0 : 0 ≤ C₃ := by linarith
  set K := 1 + C₂ * (C₃ * C₁) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨δ₀, max 2 ⌈K⌉₊, hδ₀, fun a σ θ B b z ℓ ha hb hb1 hσ hθ _ hℓ hg N u p hN hB hu hs => ?_⟩
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB z fun i => by
    simp only [sub_self, abs_zero]; positivity)
  have hsub : openSquare z ℓ ⊆ openSquare z (ℓ + 2) := Hoelder.openSquare_mono z (by linarith)
  set U := (eLpNorm u 2 (volume.restrict (openSquare z (ℓ + 2)))).toReal with hU
  have hUe : eLpNorm u 2 (volume.restrict (openSquare z (ℓ + 2))) = ENNReal.ofReal U :=
    (ENNReal.ofReal_toReal hu.memLp.ne).symm
  have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
  have hcell : ∀ k : Fin 2 → Fin ℓ, negNorm (1 / 10) (subCentre z ℓ ℓ k) 1 p ≤
      ENNReal.ofReal (C₃ * (C₁ * (U + B))) := fun k => by
    set y := subCentre z ℓ ℓ k with hy
    have hyi : ∀ i, y i = z i - ℓ / 2 + (k i + 1 / 2) := fun i => by
      simp [hy, subCentre, div_self hℓ0.ne']
    have hs3 : openSquare y 3 ⊆ openSquare z (ℓ + 2) := fun x hx i => by
      have h := abs_lt.1 (hx i)
      have h1 : (k i : ℝ) + 1 ≤ ℓ := by exact_mod_cast (k i).2
      have h2 : (0 : ℝ) ≤ k i := by positivity
      have := hyi i
      rw [abs_lt]
      constructor <;> linarith [h.1, h.2]
    have hg3 : IsGoodCells a b σ δ₀ y 3 :=
      hg.sub (fun i => k i) (fun i => by have := (k i).2; omega) fun i => by
        rw [hyi i]; push_cast; ring
    have c1 := h1 a σ θ B b y ha hb hb1 hσ hθ hg3 N u p hN (fun x hx => hB x (hs3 hx))
      (hu.mono (isOpen_openSquare _ _) hs3) (by
        intro φ hφ
        have := hs φ (hφ.mono hs3)
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (isOpen_openSquare _ _).measurableSet hs3 (fun x hx => by
            rw [hφ.gradient_eq_zero_of_notMem hx.2, hφ.eq_zero_of_notMem hx.2]; simp),
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (isOpen_openSquare _ _).measurableSet hs3 (fun x hx => by
            rw [hφ.eq_zero_of_notMem hx.2]; simp)] at this
        exact this)
    have c2 := h3 y y 2 1 one_pos (by norm_num) (by norm_num)
        (Hoelder.openSquare_mono y (by norm_num))
      u p
    have c3 : negNorm (1 / 10) y 1 p ≤ funNorm (1 / 10) y 1 u p := by
      unfold funNorm; simp
    refine c3.trans (c2.trans ?_)
    rw [ENNReal.ofReal_mul hC₃0, ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_add hU0 hB0, ← hUe]
    gcongr
    refine c1.trans ?_
    gcongr
  have hu' := hu.mono (isOpen_openSquare _ _) hsub
  have c4 := h2 z ℓ p _ (by omega) (by positivity) hu'.gradMemLp hcell
  have c5 : avgNorm 2 z ℓ u ≤ ENNReal.ofReal U := (avgNorm_le_eLpNorm u hℓ1 z).trans
    ((eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans hUe.le)
  rw [hUe, ← ENNReal.ofReal_add hU0 hB0, ← ENNReal.ofReal_mul (by positivity)]
  unfold funNorm
  refine (add_le_add c5 (mul_le_mul_right c4 _)).trans ?_
  rw [← ENNReal.ofReal_mul hℓ0.le, ← ENNReal.ofReal_add hU0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ (max 2 ⌈K⌉₊) := pow_le_pow_right₀ hℓ1 (le_max_left _ _)
  have e2 : K ≤ ((max 2 ⌈K⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil K).trans (by exact_mod_cast le_max_right _ _)
  have e3 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := one_le_pow₀ hℓ1
  calc U + ℓ * (C₂ * ℓ * (C₃ * (C₁ * (U + B))))
      ≤ ℓ ^ 2 * (U + B) + ℓ ^ 2 * (C₂ * (C₃ * C₁) * (U + B)) := by
        have : 1 * U ≤ ℓ ^ 2 * (U + B) := by gcongr; linarith
        nlinarith
    _ = K * (ℓ : ℝ) ^ 2 * (U + B) := by rw [hK]; ring
    _ ≤ _ := by gcongr

end PlanarDrift

end
