module

public import PlanarDrift.Statements.Flow.FourStep
public import PlanarDrift.Proofs.Flow.Diffusivity.SquarePairs
public import PlanarDrift.Proofs.Flow.FourReturn.Kit

/-! For `Flow.FourReturn.Stmt` (§7.6): in `ABBA` the pair `B` enters the leading part only
through the integrals of the sources `𝖬 x_j`, `𝖬 = ∑_y 𝔼[𝖣'_0 𝖱̄(-y) 𝖣'_y]`, and these vanish,
because `𝖬 x_j` is odd. So the sum of the leading part over the distance of the two points of `B` is
zero. -/

public section

open MeasureTheory Set

namespace PlanarDrift.FourReturn

open CouplingB (slopeBond)
open FlowDiff (Oper OscBd Cor Level Refl momOp pairOp refl)
open FourKit

theorem integral_of_isOdd {u : SourceSpace} (h : u.IsOdd) : u.integral = 0 := by
  have h1 : ∫ x, u.fn (-x) = ∫ x, u.fn x := integral_neg_eq_self _ _
  rw [integral_congr_ae h, integral_neg] at h1
  rw [SourceSpace.integral]
  linarith

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}

/-- The sources `𝖬 x_i` are odd, §7.6. -/
theorem isOdd_coord {Q : ℝ} (hμ : IsDriftLaw μ Q) (hD : IsCorrection ℓ A D)
    (hc : Cor μ ℓ A D) (hS : Flow.SpaceBasic.Stmt) (hℓ : 3 ≤ ℓ)
    {Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {Ss : SourceSpace →L[ℝ] SourceSpace} (h : Refl Sd Ss)
    {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    (hR : ∀ x, (Rm x).comp Ss = Sd.comp (Rm (-x)))
    (hT : (∫ d, D d ∂μ).comp Sd = Ss.comp (∫ d, D d ∂μ)) (i : Fin 2) :
    (momOp (pairOp μ D Rm) 1 (LocalSpace.coord ℓ i)).IsOdd := by
  have b4 (y : Fin 2 → ℤ) : (pairOp μ D Rm y).comp Sd = Ss.comp (pairOp μ D Rm (-y)) :=
    FlowDiff.pair_refl hμ hc (FlowDiff.centred_refl hS h hD hT) (hR (-y)) y
  refine FlowDiff.isOdd_of_neg h ?_
  rw [← FlowDiff.momOp_refl b4, FlowDiff.refl_coord hS hℓ h i, map_neg]

/-! ### The expectation of `ABBA` -/

/-- The points of `ABBA`: the letters `A` at `0`, `a`, and the letters `B` at `s`, `s + e`. -/
@[expose] def pts (s a e : Fin 2 → ℤ) : Fin 4 → Fin 2 → ℤ := ![0, s, s + e, a]

/-- The expectation of a pair at the points `0`, `a` with a fixed operator between them. -/
@[expose] noncomputable def outer (μ : Measure Drift) (D : Drift → Oper ℓ) (a : Fin 2 → ℤ)
    (X : SourceSpace →L[ℝ] LocalSpace ℓ) : Oper ℓ :=
  ∫ b, ((centredAt μ D b 0).comp X).comp (centredAt μ D b a) ∂μ

omit [IsProbabilityMeasure μ] in
theorem letters_abba (b b' : Drift) (s a e : Fin 2 → ℤ) :
    (fun j => pairedAt μ D b b' pairABBA j (pts s a e j)) =
      ![centredAt μ D b 0, centredAt μ D b' s, centredAt μ D b' (s + e), centredAt μ D b a] := by
  funext j
  fin_cases j <;> rfl

theorem chain_abba (x₀ x₁ x₂ x₃ : Oper ℓ) (Y X Z : SourceSpace →L[ℝ] LocalSpace ℓ) :
    chain 3 ![x₀, x₁, x₂, x₃] ![Y, X, Z] =
      ((x₀.comp Y).comp ((x₁.comp X).comp x₂)).comp (Z.comp x₃) := rfl

/-- `ABBA`: the expectation in the pair `B`, and then that in the pair `A`. -/
theorem pairedChain_abba (hc : Cor μ ℓ A D) (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (Y Z : SourceSpace →L[ℝ] LocalSpace ℓ) (s a e : Fin 2 → ℤ) :
    pairedChain μ D pairABBA (pts s a e) ![Y, Rm (-e), Z] =
      outer μ D a (Y.comp ((pairOp μ D Rm e).comp Z)) := by
  have h1 : ∫ b', ((centredAt μ D b' s).comp (Rm (-e))).comp (centredAt μ D b' (s + e)) ∂μ =
      pairOp μ D Rm e := by
    have h2 := hc.integral_pair_shift (Rm (-e)) 0 e s
    rwa [zero_add, add_comm e s] at h2
  rw [pairedChain, integral_prod _ (integrable_pairedChain hc _ _ _), outer]
  refine integral_congr_ae (.of_forall fun b => ?_)
  have h4 := FlowDiff.integral_pair_mid hc ((centredAt μ D b 0).comp Y) (Rm (-e))
    (Z.comp (centredAt μ D b a)) s (s + e)
  rw [h1] at h4
  refine Eq.trans (integral_congr_ae (.of_forall fun b' => ?_)) h4
  change chain 3 (fun j => pairedAt μ D b b' pairABBA j (pts s a e j)) _ = _
  rw [letters_abba, chain_abba]

omit [IsProbabilityMeasure μ] in
theorem outer_far (hc : Cor μ ℓ A D) {a : Fin 2 → ℤ} (h : ¬‖a‖ ≤ ℓ)
    (X : SourceSpace →L[ℝ] LocalSpace ℓ) : outer μ D a X = 0 :=
  hc.integral_pair X (by simpa using h)

omit [IsProbabilityMeasure μ] in
theorem outer_zero (a : Fin 2 → ℤ) : outer μ D a 0 = 0 := by
  simp [outer]

theorem outer_sum (hc : Cor μ ℓ A D) (a : Fin 2 → ℤ) {ι : Type*} (t : Finset ι)
    (X : ι → SourceSpace →L[ℝ] LocalSpace ℓ) :
    ∑ i ∈ t, outer μ D a (X i) = outer μ D a (∑ i ∈ t, X i) := by
  unfold outer
  rw [← integral_finsetSum _ fun i _ => hc.integrable_pair (X i) 0 a]
  refine integral_congr_ae (.of_forall fun b => ?_)
  ext1 f
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, map_sum]

/-- The expectation vanishes unless the two points of each letter are close. -/
theorem abba_far (hc : Cor μ ℓ A D) (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (Y Z : SourceSpace →L[ℝ] LocalSpace ℓ) (s : Fin 2 → ℤ) {a e : Fin 2 → ℤ}
    (h : ¬(‖a‖ ≤ ℓ ∧ ‖e‖ ≤ ℓ)) :
    pairedChain μ D pairABBA (pts s a e) ![Y, Rm (-e), Z] = 0 := by
  rw [pairedChain_abba hc]
  rcases not_and_or.1 h with h | h
  · exact outer_far hc h _
  · rw [FlowDiff.pairOp_eq_zero hc h, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
      outer_zero]

/-- The sum of the leading part over the distance of the two points of `B` is zero. -/
theorem sum_lead_eq_zero (hc : Cor μ ℓ A D)
    {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {I : SourceSpace →L[ℝ] ℝ}
    (hI : ∀ u, I u = u.integral)
    (hodd : ∀ i, (momOp (pairOp μ D Rm) 1 (LocalSpace.coord ℓ i)).IsOdd) (t t' : Fin 2 → ℝ)
    (s a : Fin 2 → ℤ) : ∑ e ∈ FlowDiff.box ℓ, pairedChain μ D pairABBA (pts s a e)
      ![slopeBond ℓ I t, Rm (-e), slopeBond ℓ I t'] = 0 := by
  simp only [pairedChain_abba hc]
  rw [outer_sum hc]
  have h0 : ∑ e ∈ FlowDiff.box ℓ, (slopeBond ℓ I t).comp ((pairOp μ D Rm e).comp
      (slopeBond ℓ I t')) = 0 := by
    ext1 u
    have h1 : (∑ e ∈ FlowDiff.box ℓ, (slopeBond ℓ I t).comp ((pairOp μ D Rm e).comp
        (slopeBond ℓ I t'))) u =
        slopeBond ℓ I t (momOp (pairOp μ D Rm) 1 (slopeBond ℓ I t' u)) := by
      simp only [momOp, Pi.one_apply, one_smul, _root_.sum_apply, map_sum,
        ContinuousLinearMap.comp_apply]
    have h2 : I (momOp (pairOp μ D Rm) 1 (slopeBond ℓ I t' u)) = 0 := by
      rw [CouplingB.slopeBond_apply]
      simp only [map_smul, map_sum]
      simp only [hI, integral_of_isOdd (hodd _), smul_zero, Finset.sum_const_zero]
    rw [h1, CouplingB.slopeBond_apply, h2, zero_smul]
    rfl
  rw [h0, outer_zero]

end PlanarDrift.FourReturn
