module

public import PlanarDrift.Statements.Elliptic.SecondOrder
import PlanarDrift.Proofs.Elliptic.Dipole.Main

/-! Proof of `BC.SmallLengths.Stmt` (§7.9) from `BC.SecondOrder.Stmt` and `BC.Dipole`. -/

public section

open MeasureTheory

namespace PlanarDrift

/-- `BC.SmallLengths` (§7.9), from `BC.SecondOrder`. -/
theorem BC.SmallLengths.proof_of (h : BC.SecondOrder.Stmt) : BC.SmallLengths.Stmt := by
  obtain ⟨C, c, hC, hc, h1⟩ := h
  obtain ⟨D, h2⟩ := BC.Dipole.proof
  refine ⟨C + |D|, c, by positivity, hc, fun μ _ Q η r hμ hη hr hηr => ?_⟩
  have a1 := abs_le.1 (h1 μ Q η r hμ hη hr hηr)
  have a2 : |(η * r) ^ 2 / 2 * dipole μ r| ≤ |D| * η ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (η * r) ^ 2 / 2 * (|D| * (r ^ 2)⁻¹) := by
          gcongr
          exact (h2 μ Q r hμ hr).trans (by gcongr; exact le_abs_self D)
      _ = |D| * η ^ 2 / 2 := by field_simp
      _ ≤ |D| * η ^ 2 := half_le_self (by positivity)
  have a3 := abs_le.1 a2
  have a4 : 0 ≤ C * η ^ 2 := by positivity
  have a5 : 0 ≤ |D| * (η * r) ^ 3 := by positivity
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a3.1, a3.2]

end PlanarDrift
