module

public import PlanarDrift.Statements.Bg.Lattice

/-! Proof of `Bg.Neumann.Stmt` (node `b.s7.neumann`; §7.3, §7.4): the inverse of
`T - D` by its Neumann series around the inverse of `T`, and the difference of two inverses. -/

public section

namespace PlanarDrift

/-- `b.s7.neumann`: the Neumann series and the difference of two inverses. -/
theorem Bg.Neumann.proof : Bg.Neumann.Stmt := by
  intro A _ _ T R hTR hRT
  refine ⟨fun D hD => ?_, fun D D' S S' hS hS' => ?_⟩
  · have hsum : Summable fun n : ℕ => (D * R) ^ n := summable_geometric_of_norm_lt_one hD
    have hterm : ∀ n : ℕ, ‖R * (D * R) ^ n‖ ≤ ‖R‖ * ‖D * R‖ ^ n := by
      intro n
      cases n with
      | zero => simp
      | succ m =>
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_pow_le' _ m.succ_pos) (norm_nonneg _))
    have hgeo := (hasSum_geometric_of_lt_one (norm_nonneg (D * R)) hD).mul_left ‖R‖
    have h1 : (T - D) * R = 1 - D * R := by rw [sub_mul, hTR]
    have h2 : T - D = (1 - D * R) * T := by rw [sub_mul, one_mul, mul_assoc, hRT, mul_one]
    refine ⟨R * ∑' n : ℕ, (D * R) ^ n, hsum.hasSum.mul_left R, ?_, ?_, ?_⟩
    · rw [← mul_assoc, h1, mul_neg_geom_series _ hD]
    · rw [h2, mul_assoc, ← mul_assoc (∑' n : ℕ, (D * R) ^ n), geom_series_mul_neg _ hD,
        one_mul, hRT]
    · rw [← hsum.tsum_mul_left, div_eq_mul_inv]
      exact tsum_of_norm_bounded hgeo hterm
  · have e : S - S' = S' * (D - D') * S := by
      calc S - S' = (S' * (T - D')) * S - S' * ((T - D) * S) := by rw [hS', hS, one_mul, mul_one]
        _ = S' * (D - D') * S := by noncomm_ring
    calc S * D - S' * D' = (S - S') * D + S' * (D - D') := by noncomm_ring
      _ = S' * (D - D') * (1 + S * D) := by rw [e]; noncomm_ring

end PlanarDrift
