module

public import PlanarDrift.Proofs.Flow.Steps.Fields
public import PlanarDrift.Proofs.Model.Resolvent.Solves
public import PlanarDrift.Statements.Elliptic.Small
public import PlanarDrift.Statements.Flow.Steps

/-! Target `Flow.LengthOne.Stmt` (`u.s7.lengthone`, §7.8, Step 1 in the proof of Proposition 4.3).
The
first bound is Lemma 5.1 (ii), `BC.Diffusivity.Stmt`. For the second one the strength at the
length one is the integral of the covariances of `b₀ - η b·∇(𝖯_1 b₀)`, and all terms of its
expansion except the first one, which is `Q`, have a factor `η`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

open FlowOne

/-- The first component of `𝖯_1 b`. -/
private theorem resolventMean_coord (hS : Resolvent.Solves.Stmt) {η : ℝ} (h0 : 0 ≤ η) (b : Drift)
    (x : Plane) : resolventMean η b 1 b x 0 = mean η b x := by
  obtain ⟨C, c, hc, hS⟩ := hS η
  have h1 := (hS η 1 b h0 one_pos (by simp) b.measurable_coe b.norm_value_le (fun _ => 1) 0 1
    aestronglyMeasurable_const (.of_forall fun x => by
      rw [abs_one, one_mul]
      exact Real.one_le_exp (by positivity))).1 x
  have hf : IsFiniteMeasure (resolventLaw η b 1 x) :=
    (integrable_const_iff.1 h1).resolve_left one_ne_zero
  have h2 : Integrable (fun y => b y) (resolventLaw η b 1 x) :=
    Integrable.of_bound b.measurable_coe.aestronglyMeasurable 1 (.of_forall b.norm_value_le)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm h2).symm

/-- **Step 1** in the proof of Proposition 4.3, §7.8. -/
theorem Flow.LengthOne.proof_of (hB : BC.Diffusivity.Stmt) (hU : Resolvent.Unique.Stmt)
    (hL : Gauge.Local.Stmt) (hC : Model.Continuous.Stmt) : Flow.LengthOne.Stmt := by
  have hS := Resolvent.Solves.proof
  intro μ _ Q hμ
  obtain ⟨C₁, c₁, hC₁, hc₁, hB⟩ := hB
  obtain ⟨C₂, -, hM⟩ := exists_meanBounds hS
  obtain ⟨K, c, hc, hF⟩ := exists_localField hS hL hC Resolvent.Affine.proof
  set J := ∫ z : Plane, 8 * K ^ 2 * Real.exp (c / 2) * Real.exp (-(c / 2 * ‖z‖)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun z => by positivity
  refine ⟨C₁ + 3 * J, min 1 c₁, by positivity, fun η hη => ?_⟩
  have h0 : 0 < η := hη.1
  have h1 : η ≤ 1 := hη.2.trans (min_le_left _ _)
  constructor
  · have h2 := hB μ Q η 1 hμ h0 one_pos (by rw [mul_one]; exact hη.2.trans (min_le_right _ _))
    rw [mul_one] at h2
    refine h2.trans ?_
    gcongr
    linarith
  · obtain ⟨f1, f2⟩ := hF η h0.le h1
    have e1 : runningStrength μ η 1 =
        covInt μ (fun b y => b y 0 - η * transport η b y)
          (fun b y => b y 0 - η * transport η b y) := by
      rw [← LocalField.covInt_conv hμ hc (f1.sub_mul f2 h0.le h1)]
      simp only [runningStrength, covIntegral, covInt, resolventMean_coord hS h0.le,
        mean_eq hM hU h0.le h1 (Drift.measurable_coe _) (Drift.norm_value_le _)]
      rfl
    have e2 : covInt μ (fun b y => b y 0) (fun b y => b y 0) = Q := by
      have := hμ.covariance 0 0
      rwa [ite_eq_left rfl] at this
    have e3 : 4 * Real.pi * coupling η Q 1 = η ^ 2 * Q := by
      simp only [coupling, idealCoupling, max_self, Real.log_one, add_zero, inv_inv]
      field_simp
    have a1 := LocalField.abs_covInt_le hμ hc f1 f2
    have a2 := LocalField.abs_covInt_le hμ hc f2 f1
    have a3 := LocalField.abs_covInt_le hμ hc f2 f2
    rw [← hJ] at a1 a2 a3
    rw [e1, LocalField.covInt_sub_mul hμ hc f1 f2, e2, e3]
    set u := covInt μ (fun b y => b y 0) fun b y => transport η b y
    set v := covInt μ (fun b y => transport η b y) fun b y => b y 0
    set w := covInt μ (fun b y => transport η b y) fun b y => transport η b y
    have a4 : |η * w| ≤ 1 * J := by
      rw [abs_mul, abs_of_pos h0]
      exact mul_le_mul h1 a3 (abs_nonneg _) zero_le_one
    have a5 : |-u - v + η * w| ≤ C₁ + 3 * J := by
      rw [abs_le] at a1 a2 a4 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a4.1, a4.2]
    calc |η ^ 2 * (Q - η * u - η * v + η ^ 2 * w) - η ^ 2 * Q|
        = |η ^ 3 * (-u - v + η * w)| := by congr 1; ring
      _ = η ^ 3 * |-u - v + η * w| := by rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ η ^ 3 * (C₁ + 3 * J) := by gcongr
      _ = _ := mul_comm _ _

end PlanarDrift
