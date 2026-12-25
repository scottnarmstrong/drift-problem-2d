module

public import PlanarDrift.Proofs.Flow.Units.Covariances
public import PlanarDrift.Proofs.Model.Resolvent.Poly
public import PlanarDrift.Statements.Flow.Units

/-! Target `Flow.Observables.Stmt`, (7.13), §7.4, from the first moment of
`X_{T_r}` (`Resolvent.Poly`) and the integrals over the unit squares. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift

open FlowUnits in
/-- **(7.13)**, §7.4. -/
theorem Flow.Observables.proof_of (hM : Model.Measurable.Stmt.{0})
    (hP : Covariance.Pointwise.Stmt) : Flow.Observables.Stmt := by
  have hL := Resolvent.Law.proof
  intro μ _ Q hμ a K ha hK
  refine ⟨fun b y i => ?_, hasSum_cov hL hM hP hμ ha hK, ?_⟩
  · have := isProb_law hL ha hK b y
    have h1 := (Resolvent.Poly.proof a K b ha hK b.measurable_coe b.norm_value_le).2.1 y 0
    simp only [sub_zero] at h1
    have h2 : resolventMean a b K (fun x => x i) y =
        y i - K ^ 2 * a * resolventMean a b K b y i := by
      have h3 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
        ((memLp_id hL ha hK b y).integrable one_le_two)
      refine h3.trans ?_
      rw [h1]
      simp
    rw [h2]
    field_simp
    ring
  · simp only [expand hL ha hK]
    exact moment_square Resolvent.Affine.proof hL hM hμ ha hK

end PlanarDrift
