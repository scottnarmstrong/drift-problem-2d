module

public import PlanarDrift.Proofs.Flow.Variance.SquareObservablesBasic
public import PlanarDrift.Statements.Flow.Variance

/-! Target `Flow.VarianceSplit.Stmt` (Proposition 7.14, §7.10): for each drift and starting point
the
second moment about the starting point is the square of the mean displacement plus the variance.
The integrals are finite, and integration gives `meanSquare + meanVariance = 4 r² ā_r`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.VarianceSplit

open SquareObservables

variable {η r : ℝ}

/-- The quenched variance. -/
private noncomputable def var (η r : ℝ) (b : Drift) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ‖y - resolventMean η b r (fun y => y) x‖ₑ ^ 2 ∂(resolventLaw η b r x)

/-- The identity of Pythagoras for the law of `X_{T_r}`. -/
private theorem square_add_var (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (x : Plane) :
    ‖resolventMean η b r (fun y => y) x - x‖ₑ ^ 2 + var η r b x =
      FlowUnits.secondMom η b r x := by
  have hL := Resolvent.Law.proof
  have := FlowUnits.isProb_law hL hη hr b x
  have hm := FlowUnits.memLp_id hL hη hr b x
  set m := resolventMean η b r (fun y => y) x with hmdef
  have hi : Integrable (fun y : Plane => y) (resolventLaw η b r x) := hm.integrable one_le_two
  have hsq (c : Plane) : Integrable (fun y : Plane => ‖y - c‖ ^ 2) (resolventLaw η b r x) :=
    (hm.sub (memLp_const c)).integrable_norm_pow two_ne_zero
  have hof (c : Plane) : ∫⁻ y, ‖y - c‖ₑ ^ 2 ∂(resolventLaw η b r x) =
      ENNReal.ofReal (∫ y, ‖y - c‖ ^ 2 ∂(resolventLaw η b r x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hsq c) (.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcross : Integrable (fun y : Plane => 2 * inner ℝ (m - x) (y - m))
      (resolventLaw η b r x) :=
    ((hi.sub (integrable_const m)).const_inner (m - x)).const_mul 2
  have h0 : ∫ y, (y - m) ∂(resolventLaw η b r x) = 0 := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self m
  have hexp : ∫ y, ‖y - x‖ ^ 2 ∂(resolventLaw η b r x) =
      ‖m - x‖ ^ 2 + ∫ y, ‖y - m‖ ^ 2 ∂(resolventLaw η b r x) := by
    have h1 (y : Plane) : ‖y - x‖ ^ 2 =
        ‖y - m‖ ^ 2 + 2 * inner ℝ (m - x) (y - m) + ‖m - x‖ ^ 2 := by
      have h := norm_add_sq_real (y - m) (m - x)
      rw [sub_add_sub_cancel, real_inner_comm] at h
      exact h
    have h2 : Integrable (fun y : Plane => ‖y - m‖ ^ 2 + 2 * inner ℝ (m - x) (y - m))
        (resolventLaw η b r x) := (hsq m).add hcross
    rw [integral_congr_ae (.of_forall h1), integral_add h2 (integrable_const _),
      integral_add (hsq m) hcross, integral_const_mul,
      show ∫ y, inner ℝ (m - x) (y - m) ∂(resolventLaw η b r x) = 0 by
        rw [integral_inner (f := fun y => y - m) (hi.sub (integrable_const m)), h0,
          inner_zero_right],
      mul_zero, add_zero, integral_const, probReal_univ, one_smul, add_comm]
  rw [var, ← hmdef, FlowUnits.secondMom, hof, hof, hexp,
    ENNReal.ofReal_add (by positivity) (integral_nonneg fun y => by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem measurable_square (hη : 0 ≤ η) (hr : 0 < r) :
    Measurable fun q : Drift × Plane =>
      ‖resolventMean η q.1 r (fun y => y) q.2 - q.2‖ₑ ^ 2 :=
  (((measurable_mean hη hr measurable_id').sub measurable_snd).enorm).pow_const 2

private theorem measurable_var (hη : 0 ≤ η) (hr : 0 < r) :
    Measurable fun q : Drift × Plane => var η r q.1 q.2 := by
  have := isMarkov_lawKernel hη hr
  have h1 : Measurable (Function.uncurry fun (q : Drift × Plane) (y : Plane) =>
      ‖y - resolventMean η q.1 r (fun y => y) q.2‖ₑ ^ 2) :=
    ((measurable_snd.sub
      ((measurable_mean hη hr measurable_id').comp measurable_fst)).enorm).pow_const 2
  exact h1.lintegral_kernel_prod_right (κ := lawKernel η hr)

end VarianceSplit

open SquareObservables VarianceSplit in
/-- **Target `Flow.VarianceSplit`** (§7.10). -/
theorem Flow.VarianceSplit.proof : Flow.VarianceSplit.Stmt := by
  intro μ _ η r hη hr
  obtain ⟨A, hA⟩ := FlowUnits.secondMom_le Resolvent.Law.proof hη hr
  have hle (b : Drift) (x : Plane) :
      ‖resolventMean η b r (fun y => y) x - x‖ₑ ^ 2 ≤ ENNReal.ofReal A ∧
        var η r b x ≤ ENNReal.ofReal A := by
    have h := (square_add_var hη hr b x).trans_le (hA b x)
    exact ⟨le_self_add.trans h, le_add_self.trans h⟩
  have hS : ∫⁻ b : Drift, (∫⁻ x in unitCell,
      ‖resolventMean η b r (fun y => y) x - x‖ₑ ^ 2) ∂μ ≠ ∞ :=
    lintegral_cell_ne_top ENNReal.ofReal_ne_top fun b x => (hle b x).1
  have hV : ∫⁻ b : Drift, (∫⁻ x in unitCell, var η r b x) ∂μ ≠ ∞ :=
    lintegral_cell_ne_top ENNReal.ofReal_ne_top fun b x => (hle b x).2
  have hsum : ∫⁻ b : Drift, (∫⁻ x in unitCell,
        ‖resolventMean η b r (fun y => y) x - x‖ₑ ^ 2) ∂μ +
      ∫⁻ b : Drift, (∫⁻ x in unitCell, var η r b x) ∂μ =
      ∫⁻ b : Drift, (∫⁻ x in unitCell, ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x)) ∂μ := by
    have h1 : Measurable fun b : Drift => ∫⁻ x in unitCell,
        ‖resolventMean η b r (fun y => y) x - x‖ₑ ^ 2 :=
      Measurable.lintegral_prod_right' (ν := volume.restrict unitCell)
        (measurable_square hη hr)
    rw [← lintegral_add_left h1]
    refine lintegral_congr fun b => ?_
    have h2 : Measurable fun x => ‖resolventMean η b r (fun y => y) x - x‖ₑ ^ 2 := by
      have h := (measurable_square hη hr).comp (measurable_prodMk_left (x := b) (β := Plane))
      simp only [Function.comp_def] at h
      exact h
    rw [← lintegral_add_left h2]
    exact lintegral_congr fun x => square_add_var hη hr b x
  refine ⟨hV, ?_⟩
  have h4 : (4 : ℝ) * r ^ 2 ≠ 0 := by positivity
  rw [runningDiffusivity, mul_div_cancel₀ _ h4, ← hsum, ENNReal.toReal_add hS hV, meanSquare,
    meanVariance]
  rfl

end PlanarDrift
