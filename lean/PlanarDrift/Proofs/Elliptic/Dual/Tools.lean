module

public import PlanarDrift.Defs.Excess
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Frac
public import PlanarDrift.Proofs.Elliptic.SourceApi

/-! Tools for `TK.OneScale` and `TK.DualField` (Steps 2 and 3 of Proposition 6.4, §6.3): the
subtraction of the average (§6.3), the pairing with absolute values, the inequality of
Cauchy–Schwarz for the energy, and the units of the energy. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.DualAux

open Norms

variable {z : Plane} {l : ℝ} {ρ k : Plane → ℝ}

section Norms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The seminorm controls the norm of the difference to the average. -/
theorem posNorm_sub_average_le (hl : 0 < l) (s : ℝ) {g : Plane → E}
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    posNorm s z l (fun x => g x - ⨍ y in openSquare z l, g y) ≤ 2 * fracSemi s z l g := by
  refine NormsGrid.le_of_sq_le ?_
  rw [NormsGrid.posNorm_sq, NormsGrid.fracSq_sub_const hl s _ hg, mul_pow, NormsGrid.fracSemi_sq]
  have h0 : avgNorm 2 z l (fun x => g x - ⨍ y in openSquare z l, g y) ^ 2 ≤ fracSq s z l g := by
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
    rw [avgNorm_congr (g := fun x => g x - cellMean z l 0 g x)]
    · simp
    · filter_upwards [ae_restrict_mem (isOpen_openSquare z l).measurableSet] with x hx
      rw [NormsGrid.cellMean_zero_of_mem hl g hx]
  calc _ ≤ fracSq s z l g + fracSq s z l g := add_le_add h0 le_rfl
    _ = 2 * fracSq s z l g := (two_mul _).symm
    _ ≤ 2 ^ 2 * fracSq s z l g := mul_le_mul' (by norm_num) le_rfl

omit [CompleteSpace E] in
/-- The duality of `P_s` and `N_s` with absolute values. -/
theorem abs_pairing_le (hl : 0 < l) (s : ℝ) {G Ψ : Plane → E} (hΨ : posNorm s z l Ψ ≠ ∞) :
    ENNReal.ofReal |⨍ x in openSquare z l, ⟪G x, Ψ x⟫| ≤
      negNorm s z l G * posNorm s z l Ψ := by
  rcases abs_choice (⨍ x in openSquare z l, ⟪G x, Ψ x⟫) with h | h
  · rw [h]; exact pairing_le hl s hΨ
  · have e : posNorm s z l (fun x => (-1 : ℝ) • Ψ x) = posNorm s z l Ψ := by
      rw [posNorm_const_smul]; simp
    have := pairing_le hl s (G := G) (Ψ := fun x => (-1 : ℝ) • Ψ x) (by rwa [e])
    rw [e] at this
    refine le_trans (le_of_eq ?_) this
    rw [h, setAverage_eq, setAverage_eq]
    simp only [inner_smul_right, neg_one_mul, integral_neg, smul_neg]

end Norms

/-! ### The energy -/

lemma avgEnergy_nonneg (V : Set Plane) (ρ : Plane → ℝ) (p : Plane → Plane) :
    0 ≤ avgEnergy V ρ p := Real.sqrt_nonneg _

lemma ae_rho_nonneg {V : Set Plane} (hc : IsCoeff V ρ k) : ∀ᵐ x ∂volume.restrict V, 0 ≤ ρ x := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  exact hb.mono fun x hx => (inv_pos.2 hM).le.trans hx.1

lemma average_nonneg {V : Set Plane} {f : Plane → ℝ} (h : ∀ᵐ x ∂volume.restrict V, 0 ≤ f x) :
    0 ≤ ⨍ x in V, f x := by
  rw [setAverage_eq]
  exact smul_nonneg (by positivity) (integral_nonneg_of_ae h)

lemma avgEnergy_sq {V : Set Plane} (hc : IsCoeff V ρ k) (p : Plane → Plane) :
    avgEnergy V ρ p ^ 2 = ⨍ x in V, ρ x * ‖p x‖ ^ 2 :=
  Real.sq_sqrt (average_nonneg ((ae_rho_nonneg hc).mono fun _ hx => by positivity))

/-- In two dimensions the energy is `l` times the square root of the average. -/
lemma energyNorm_eq (hl : 0 < l) (p : Plane → Plane) :
    energyNorm (openSquare z l) ρ p = l * avgEnergy (openSquare z l) ρ p := by
  rw [energyNorm, avgEnergy, setAverage_eq_integral, NormsGrid.integral_squareMeasure z hl,
    smul_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hl.le,
    mul_inv_cancel_left₀ hl.ne']

lemma integrable_rho_inner (hc : IsCoeff (openSquare z l) ρ k) {p q : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict (openSquare z l)))
    (hq : MemLp q 2 (volume.restrict (openSquare z l))) :
    Integrable (fun x => ρ x * ⟪p x, q x⟫) (volume.restrict (openSquare z l)) := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  have h := memLp_mul_of_bound (M := M) hc.aestronglyMeasurable_rho (hb.mono fun x hx =>
    abs_le.2 ⟨by linarith [inv_pos.2 hM], hx.2.1⟩) hp
  exact (integrable_inner h hq).congr (.of_forall fun x => by simp [real_inner_smul_left])

/-- The inequality of Cauchy and Schwarz for the energy. -/
theorem abs_average_rho_inner_le (hc : IsCoeff (openSquare z l) ρ k) {p q : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict (openSquare z l)))
    (hq : MemLp q 2 (volume.restrict (openSquare z l))) :
    |⨍ x in openSquare z l, ρ x * ⟪p x, q x⟫| ≤
      avgEnergy (openSquare z l) ρ p * avgEnergy (openSquare z l) ρ q := by
  set V := openSquare z l
  have hpp := integrable_rho_inner hc hp hp
  have hpq := integrable_rho_inner hc hp hq
  have hqq := integrable_rho_inner hc hq hq
  have key : ∀ t : ℝ, 0 ≤ (⨍ x in V, ρ x * ⟪p x, p x⟫) * (t * t) +
      2 * (⨍ x in V, ρ x * ⟪p x, q x⟫) * t + ⨍ x in V, ρ x * ⟪q x, q x⟫ := fun t => by
    have h : 0 ≤ ⨍ x in V, ρ x * ‖t • p x + q x‖ ^ 2 :=
      average_nonneg ((ae_rho_nonneg hc).mono fun _ hx => by positivity)
    refine h.trans (le_of_eq ?_)
    have e : ∀ x, ρ x * ‖t • p x + q x‖ ^ 2 = (t * t) * (ρ x * ⟪p x, p x⟫) +
        (2 * t) * (ρ x * ⟪p x, q x⟫) + ρ x * ⟪q x, q x⟫ := fun x => by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (p x) (q x)]
      ring
    simp only [e]
    rw [average_add' (f := fun x => t * t * (ρ x * ⟪p x, p x⟫) + 2 * t * (ρ x * ⟪p x, q x⟫))
      ((hpp.const_mul _).add (hpq.const_mul _)) hqq,
      average_add' (hpp.const_mul _) (hpq.const_mul _)]
    simp only [setAverage_eq, integral_const_mul, smul_eq_mul]
    ring
  have hd := discrim_le_zero key
  have e1 := avgEnergy_sq hc p
  have e2 := avgEnergy_sq hc q
  simp only [real_inner_self_eq_norm_sq] at hd
  rw [discrim, ← e1, ← e2] at hd
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (avgEnergy_nonneg _ _ _) (avgEnergy_nonneg _ _ _))
  nlinarith

/-- The norm of a vector from its products with unit vectors. -/
lemma ofReal_mul_norm_le {B : ℝ≥0∞} (x : Plane)
    (h : ∀ P : Plane, ‖P‖ = 1 → ENNReal.ofReal (l * |⟪P, x⟫|) ≤ B) :
    ENNReal.ofReal (l * ‖x‖) ≤ B := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have := h (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0])
  rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, inv_mul_cancel_left₀ h0,
    abs_norm] at this

end PlanarDrift.DualAux
