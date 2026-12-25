module

public import PlanarDrift.Statements.Process.Resolvent
public import PlanarDrift.Statements.Model.Resolvent
public import PlanarDrift.Proofs.Process.Particle.Generator

/-! Target `Process.ResolventLaw` (§1.1, §1.4): what the particle needs from the resolvent
of part Model. It follows from `Resolvent.Law` (probability measure, measurability),
`Resolvent.Poly` (the equation for test functions) and `Resolvent.Solves` (continuity). -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace ZeroAtInfty

namespace PlanarDrift

/-- `(1+r²𝓛)⁻¹` is a probability measure, it inverts `1+r²𝓛` on test functions, and it maps
`C₀(ℝ²)` to continuous functions, §1.4. -/
theorem Process.ResolventLaw.proof_of (hL : Resolvent.Law.Stmt) (hS : Resolvent.Solves.Stmt)
    (hP : Resolvent.Poly.Stmt) : Process.ResolventLaw.Stmt := by
  intro η r β hη hr hβ hβ1
  obtain ⟨_, _, _, h⟩ := hL (η * r)
  obtain ⟨hm, hp⟩ := h η r β hη.le hr le_rfl hβ hβ1
  refine ⟨hm, fun x => ⟨(hp x).1, ?_⟩, fun f => ?_⟩
  · have := (hp x).1
    refine ⟨inferInstance, fun φ hφ => ?_⟩
    obtain ⟨C, -, hC⟩ := Particle.exists_bound hφ
    obtain ⟨i1, i2, e⟩ := (hP η r β hη.le hr hβ hβ1).1 φ (C + C + C) 0
      (hφ.contDiff.of_le (by simp)) (fun y => by
        rw [pow_zero, mul_one]
        exact add_le_add (add_le_add (hC y).1 (hC y).2.1) (hC y).2.2) x
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul, integral_dirac, e]
    ring
  · obtain ⟨C, c, hc, h⟩ := hS (η * r)
    have hle : ∀ x : Plane, |f x| ≤ ‖f‖ * Real.exp (c * ‖x - 0‖ / r) := fun x => by
      have h1 : |f x| ≤ ‖f‖ := f.toBCF.norm_coe_le_norm x
      exact h1.trans (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity)))
    exact (h η r β hη.le hr le_rfl hβ hβ1 f 0 ‖f‖ f.continuous.aestronglyMeasurable
      (.of_forall hle)).2.1.continuous

end PlanarDrift
