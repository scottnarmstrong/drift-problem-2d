module

public import PlanarDrift.Statements.Flow.Coupling
public import PlanarDrift.Proofs.Flow.Bonds.FreeBond
public import PlanarDrift.Proofs.Flow.Space.Maps
public import PlanarDrift.Proofs.Flow.CouplingB.Osc

/-! Proof of `Flow.LongBond.Stmt` ((7.20), §7.6) from the statements about the free and
the mean bond: at a distance the free bond is a linear function up to a constant and an error of the
second order (`Flow.FreeBond.Stmt`), and the mean bond is close to the free bond
(`Flow.MeanBond.Stmt`, `Flow.MeanDot.Stmt`). -/

public section

open MeasureTheory Set
open PlanarDrift.FlowBonds (osc_add_le)

namespace PlanarDrift

open CouplingB in
/-- (7.20), §7.6. -/
theorem Flow.LongBond.proof_of (hM : Flow.MeanBond.Stmt) (hD : Flow.MeanDot.Stmt) :
    Flow.LongBond.Stmt := by
  intro L
  obtain ⟨C₀, h0⟩ := Flow.FreeBond.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof
  obtain ⟨C₁, g₁, hg₁, h1⟩ := hM L
  obtain ⟨C₂, g₂, hg₂, h2⟩ := hD L
  set C := C₁ + C₂ + L * C₀ + 1 + C₀ * L ^ C₀ * 3 with hC
  refine ⟨C, min g₁ g₂, lt_min hg₁ hg₂, fun g σ K K' A ℓ R R' T hg hT hTm x u hx => ?_⟩
  have hr := hT.range
  have hg01 := hr.g_mem
  have hK := hr.length_mem
  have hK0 : 0 < K := by linarith [hK.1]
  have hK0' : 0 < K' := hK0.trans_le hT.le
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hε : 0 ≤ g ^ (49 / 100 : ℝ) := Real.rpow_nonneg hg01.1.le _
  have hlam := one_le_lam hg01
  obtain ⟨-, -, -, -, -, m1⟩ := h1 g σ K A ℓ R T (hg.trans (min_le_left _ _)) hr hT.free hTm
  have m2 := (h2 g σ K K' A ℓ R R' T (hg.trans (min_le_right _ _)) hT hTm x u).2
  obtain ⟨-, f1, f2⟩ := (h0 σ K ℓ hr.sigma_mem hK.1 hr.three_le).2 R hT.free
  have f1 := f1 x u hx
  have f2 := (f2 K' R' hT.le hT.le_two hT.free' x u).2 hx
  have hside := side_pow_le hr.side_le C₀
  have b1 : C₀ * (ℓ : ℝ) ^ C₀ * (3 * lam g) ≤ logs C g := by
    calc _ ≤ C₀ * ((L : ℝ) ^ C₀ * lam g ^ (L * C₀)) * (3 * lam g) := by gcongr
      _ = (C₀ * L ^ C₀ * 3 : ℕ) * lam g ^ (L * C₀ + 1) := by push_cast; ring
      _ ≤ _ := le_logs hg01 (by exact_mod_cast (by omega)) (by omega)
  have b0 : C₀ * (ℓ : ℝ) ^ C₀ ≤ logs C g :=
    (le_mul_of_one_le_right (by positivity) (by linarith)).trans b1
  have b2 : C₀ * (ℓ : ℝ) ^ C₀ * (1 + Real.log K) ≤ logs C g :=
    (mul_le_mul_of_nonneg_left (log_le_lam hg01 hK) (by positivity)).trans b1
  have b3 : logs C₁ g ≤ logs C g := logs_mono hg01 (by omega)
  have b4 : logs C₂ g ≤ logs C g := logs_mono hg01 (by omega)
  have hw : Bg.weight 2 (1 / 4) (K + ℓ) x ≤ Bg.weight 2 (1 / 10) (K + ℓ) x :=
    weight_mono 2 (by norm_num) (by norm_num) (by positivity) le_rfl x
  have hw' : Bg.weight 0 (1 / 4) (K' + ℓ) x ≤ Bg.weight 0 (1 / 10) (K' + ℓ) x :=
    weight_mono 0 (by norm_num) (by norm_num) (by positivity) le_rfl x
  have p0 : 0 ≤ logs C g := (by positivity : 0 ≤ C₀ * (ℓ : ℝ) ^ C₀).trans b0
  have w0 := weight_nonneg 1 (1 / 10) (K + ℓ) x
  have w1 := weight_nonneg 2 (1 / 4) (K + ℓ) x
  have w2 := weight_nonneg 0 (1 / 4) (K' + ℓ) x
  have w3 := weight_nonneg 0 (1 / 10) (K' + ℓ) x
  constructor
  · rw [← sub_add_sub_cancel _ (R x u)]
    refine (osc_add_le _ _).trans ?_
    calc _ ≤ logs C₁ g * (g ^ (49 / 100 : ℝ) * K) * Bg.weight 1 (1 / 10) (K + ℓ) x * ‖u‖ +
          C₀ * (ℓ : ℝ) ^ C₀ * Bg.weight 2 (1 / 4) (K + ℓ) x * ‖u‖ := add_le_add (m1.osc_le x u) f1
      _ ≤ logs C g * (g ^ (49 / 100 : ℝ) * K) * Bg.weight 1 (1 / 10) (K + ℓ) x * ‖u‖ +
          logs C g * Bg.weight 2 (1 / 10) (K + ℓ) x * ‖u‖ := by gcongr
      _ = _ := by ring
  · have e : ∀ a b c d v : LocalSpace ℓ, a - b - v = (a - c - (b - d)) + (c - d - v) := by
      intros; abel
    rw [e _ _ (R' x u) (R x u)]
    refine (osc_add_le _ _).trans ?_
    calc _ ≤ logs C₂ g * (g ^ (49 / 100 : ℝ) * K) * (K ^ 2)⁻¹ *
            ((1 + ‖latticePoint x‖) * Bg.weight 0 (1 / 10) (K' + ℓ) x) * ‖u‖ +
          C₀ * (ℓ : ℝ) ^ C₀ * (1 + Real.log K) * (K ^ 2)⁻¹ *
            Bg.weight 0 (1 / 4) (K' + ℓ) x * ‖u‖ := add_le_add m2 f2
      _ ≤ logs C g * (g ^ (49 / 100 : ℝ) * K) * (K ^ 2)⁻¹ *
            ((1 + ‖latticePoint x‖) * Bg.weight 0 (1 / 10) (K' + ℓ) x) * ‖u‖ +
          logs C g * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) x * ‖u‖ := by gcongr
      _ = _ := by ring

end PlanarDrift
