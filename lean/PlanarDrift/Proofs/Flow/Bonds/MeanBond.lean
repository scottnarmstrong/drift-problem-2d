module

public import PlanarDrift.Proofs.Flow.Bonds.FreeBond
public import PlanarDrift.Proofs.Flow.Bonds.Setup
public import PlanarDrift.Proofs.Flow.Space.Maps

/-! `Flow.MeanBond.Stmt` (`x.s7.meanres`, Lemma 7.6 (i), (ii); §7.3): the series
of the mean resolvent, its two equations and its bounds. -/

public section

namespace PlanarDrift

open FlowBonds

theorem Flow.MeanBond.proof_of (hF : Flow.FreeBond.Stmt) : Flow.MeanBond.Stmt := by
  obtain ⟨n, C₀, hS⟩ := exists_small hF
  intro L
  obtain ⟨C, g₀, Z, hg₀, h⟩ := hS L 0 (2 * n + 4)
  refine ⟨C, g₀, hg₀, fun g σ K A ℓ R T hg hr hR hT => ?_⟩
  obtain ⟨hZ, hC, h1, -, h3⟩ := h g σ K A ℓ hg hr
  have s := h3 R T hR hT
  have hZ2 := hZ.two_le
  have hZ1 : 1 ≤ Z g := by linarith
  have hK : 0 < K := by linarith [hr.length_mem.1]
  have hε : 0 < g ^ (49 / 100 : ℝ) := Real.rpow_pos_of_pos hr.g_mem.1 _
  refine ⟨s.summable_inner, s.summable_born, s.equation_left, s.equation_right,
    isBond_mono s.isBond_mean ?_, isBond_mono s.isBond_mean_sub ?_⟩
  · calc _ ≤ Z g * Z g ^ n := by gcongr
      _ = Z g ^ (n + 1) := by ring
      _ ≤ _ := (pow_le_pow_right₀ hZ1 (by omega)).trans h1
  · have h4 := hZ.step_le hC s.C_pos.le hr.size_nonneg hK.le n
    calc _ ≤ Z g * Z g ^ n * (Z g ^ (n + 3) * (g ^ (49 / 100 : ℝ) * K)) := by
          gcongr
          exact s.q_nonneg
      _ = Z g ^ (2 * n + 4) * (g ^ (49 / 100 : ℝ) * K) := by ring
      _ ≤ _ := by gcongr

theorem Flow.MeanBond.proof : Flow.MeanBond.Stmt :=
  Flow.MeanBond.proof_of (Flow.FreeBond.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof)

end PlanarDrift
