module

public import PlanarDrift.Statements.Flow.ThreeShort
public import PlanarDrift.Proofs.Flow.Bonds.FreeBond
public import PlanarDrift.Proofs.Flow.Space.Injective
public import PlanarDrift.Proofs.Flow.ShortBond.Datum
public import PlanarDrift.Proofs.Flow.ShortBond.Profile

/-! `Flow.ShortBond.Stmt` (Lemma 7.12, Lemma "Short bonds", §7.6). With `θ = k⁻²`,
`γ = 1-θ`, the bond is `γ R u = γ u + γ² G u`. The combination `three` of `γ` is constant. The
gradient of the kernel of `γ² G` is `-(2πσ|x|²)⁻¹ x · profile (|x|²/(4σ)) k`, and `three` of the
profile changes by `O(K⁻⁴ (1 + log K))` between `K` and `K'`, for all `K ≥ 4`: the case `K ≤ 20ℓ`
is not separate, because the expansion of the profile holds for all arguments. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient

namespace PlanarDrift.FlowShort

open FlowBonds

/-- The six lengths. -/
private noncomputable def len (K K' : ℝ) : Fin 6 → ℝ := ![K', K' / 2, K' / 4, K, K / 2, K / 4]

/-- The six coefficients. -/
private noncomputable def cof : Fin 6 → ℝ := ![1, -(1 / 2), 1 / 16, -1, 1 / 2, -(1 / 16)]

private theorem three_sub_three {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E)
    (K K' : ℝ) : three f K' - three f K = ∑ i, cof i • f (len K K' i) := by
  simp only [three, cof, len, Fin.sum_univ_six, Matrix.cons_val]
  module

private theorem one_le_len {K K' : ℝ} (hK : 4 ≤ K) (hKK : K ≤ K') (i : Fin 6) :
    1 ≤ len K K' i := by
  fin_cases i <;> simp [len] <;> linarith

private theorem sum_gamma {K K' : ℝ} (hK : 4 ≤ K) (hKK : K ≤ K') :
    ∑ i, cof i * (1 - (len K K' i ^ 2)⁻¹) = 0 := by
  have h := three_sub_three (fun k : ℝ => 1 - (k ^ 2)⁻¹) K K'
  simp only [smul_eq_mul] at h
  have h1 : 0 < K := by linarith
  have h2 : 0 < K' := by linarith
  rw [← h, three, three]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem norm_latticePoint {x : Fin 2 → ℤ} {ℓ : ℕ} (hx : ‖x‖ ≤ ℓ) :
    ‖latticePoint x‖ ≤ 2 * ℓ := by
  have h : ∀ i, ‖latticePoint x i‖ ≤ ℓ := fun i => by
    have h1 := (norm_le_pi_norm x i).trans hx
    simpa [latticePoint, Int.norm_eq_abs] using h1
  have h0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have a0 := pow_le_pow_left₀ (norm_nonneg _) (h 0) 2
  have a1 := pow_le_pow_left₀ (norm_nonneg _) (h 1) 2
  nlinarith

/-- The kernel of the combination of the six bonds. -/
private theorem sum_gradient {σ K K' : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 4 ≤ K)
    (hKK : K ≤ K') {z : Plane} (hz : z ≠ 0) :
    ∑ i, (cof i * (1 - (len K K' i ^ 2)⁻¹) ^ 2 * σ⁻¹) • ∇ (yukawa (mass σ (len K K' i))) z =
      (-(2 * Real.pi * ‖z‖ ^ 2)⁻¹ * σ⁻¹ * (three (profile (‖z‖ ^ 2 / (4 * σ))) K' -
        three (profile (‖z‖ ^ 2 / (4 * σ))) K)) • z := by
  have hs : 0 < σ := by linarith [hσ.1]
  rw [three_sub_three, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : mass σ (len K K' i) * (‖z‖ ^ 2 / 4) = ‖z‖ ^ 2 / (4 * σ) * (len K K' i ^ 2)⁻¹ := by
    rw [mass]; field_simp
  rw [gradient_yukawa_eq (mass_pos hσ (one_le_len hK hKK i)) hz, smul_smul, e, profile,
    smul_eq_mul]
  congr 1
  ring

end PlanarDrift.FlowShort

namespace PlanarDrift

open FlowBonds FlowShort

theorem Flow.ShortBond.proof : Flow.ShortBond.Stmt := by
  obtain ⟨c, hc, h⟩ := exists_datum_sum Flow.SpaceBasic.proof
  obtain ⟨D, hD, hp⟩ := exists_three_profile
  obtain ⟨C, -, hC⟩ := exists_nat_power (c * (D * 9 ^ 3)) 9
  refine ⟨C, fun σ K K' ℓ R hσ hK hKK hK2 hℓ hR x u hx => ?_⟩
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hs : 0 < σ := by linarith [hσ.1]
  have hl0 := Real.log_nonneg (by linarith : 1 ≤ K)
  have hn := norm_nonneg u
  have hk1 := one_le_len hK hKK
  set Q := (1 + Real.log K) * (K ^ 4)⁻¹ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  rw [three_sub_three]
  have h1 := h (Fin 6) ℓ (fun i => mass σ (len K K' i))
    (fun i => cof i * (1 - (len K K' i ^ 2)⁻¹) ^ 2 * σ⁻¹) (D * (9 * (ℓ : ℝ) ^ 2) ^ 3 * Q)
    (latticePoint x) u (∑ i, cof i • ((1 - (len K K' i ^ 2)⁻¹) • R (len K K' i) x u))
    (fun i => mass_pos hσ (hk1 i)) hℓ (by positivity) (fun z hz hz0 => ?_) ?_
  · calc _ ≤ _ := h1
      _ = c * (D * 9 ^ 3) * (ℓ : ℝ) ^ 9 * (Q * ‖u‖) := by ring
      _ ≤ C * (ℓ : ℝ) ^ C * (Q * ‖u‖) := by
        exact mul_le_mul_of_nonneg_right (hC C le_rfl ℓ (by omega)) (by positivity)
      _ = _ := by rw [hQ]; ring
  · have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hpi := Real.two_le_pi
    have hz1 : ‖z‖ ≤ 4 * ℓ := by
      have g1 := norm_square_le hz
      have g2 := norm_sub_norm_le z (latticePoint x)
      have g3 := norm_latticePoint hx
      linarith
    have hb : 1 + ‖z‖ ^ 2 / (4 * σ) ≤ 9 * (ℓ : ℝ) ^ 2 := by
      have g1 : ‖z‖ ^ 2 / (4 * σ) ≤ 8 * (ℓ : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have g2 : ‖z‖ ^ 2 ≤ (4 * ℓ) ^ 2 := by gcongr
        nlinarith [hσ.1, sq_nonneg (ℓ : ℝ)]
      nlinarith
    have hs1 : (2 * Real.pi * σ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [hσ.1])
    have g1 := hp (‖z‖ ^ 2 / (4 * σ)) K K' (by positivity) hK hKK hK2
    rw [sum_gradient hσ hK hKK hz0, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < (2 * Real.pi * ‖z‖ ^ 2)⁻¹), abs_of_pos (inv_pos.2 hs)]
    calc _ = (2 * Real.pi * σ)⁻¹ * |three (profile (‖z‖ ^ 2 / (4 * σ))) K' -
          three (profile (‖z‖ ^ 2 / (4 * σ))) K| * ‖z‖⁻¹ := by field_simp
      _ ≤ 1 * (D * (9 * (ℓ : ℝ) ^ 2) ^ 3 * (1 + Real.log K) * (K ^ 4)⁻¹) * ‖z‖⁻¹ := by
        gcongr
        exact g1.trans (by gcongr)
      _ = _ := by rw [hQ]; ring
  · filter_upwards [fn_sum Finset.univ
      fun i => cof i • ((1 - (len K K' i ^ 2)⁻¹) • R (len K K' i) x u),
      ae_all_iff.2 fun i => fn_smul (cof i) ((1 - (len K K' i ^ 2)⁻¹) • R (len K K' i) x u),
      ae_all_iff.2 fun i => fn_smul (1 - (len K K' i ^ 2)⁻¹) (R (len K K' i) x u),
      ae_all_iff.2 fun i => free_fn (hR _ (hk1 i)) x u] with y g1 g2 g3 g4 hy
    rw [g1]
    have e : ∀ i, (cof i • ((1 - (len K K' i ^ 2)⁻¹) • R (len K K' i) x u)).fn y =
        cof i * (1 - (len K K' i ^ 2)⁻¹) * u.fn (y + latticePoint x) +
          cof i * (1 - (len K K' i ^ 2)⁻¹) ^ 2 * σ⁻¹ *
            yconv (mass σ (len K K' i)) u.fn (latticePoint x) y := fun i => by
      rw [g2 i, g3 i, g4 i hy]; ring
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_gamma hK hKK, zero_mul, zero_add]

end PlanarDrift
