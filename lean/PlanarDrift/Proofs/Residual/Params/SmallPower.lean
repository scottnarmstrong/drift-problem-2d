module

public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Statements.Residual.Params

/-! `Residual.SmallPower`, §11.4: a power of `log g⁻¹` times a constant is smaller than any
negative power of `g`, if `η` is small. -/

public section

open Filter Topology Set Real

namespace PlanarDrift

theorem Residual.SmallPower.proof : Residual.SmallPower.Stmt := by
  intro Q a L k hQ ha
  have h : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ),
      0 < g ∧ L ≤ log g⁻¹ ∧ L * log g⁻¹ ^ k * g ^ a ≤ 1 := by
    refine eventually_pos.and ((eventually_le_log_inv L).and ?_)
    refine (eventually_log_pow_mul_rpow_le L k ha).mono fun g h => ?_
    rwa [rpow_zero] at h
  exact exists_eta_of_eventually h hQ

end PlanarDrift
