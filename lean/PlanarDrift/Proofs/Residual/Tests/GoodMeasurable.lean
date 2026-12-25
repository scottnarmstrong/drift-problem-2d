module

public import PlanarDrift.Proofs.Residual.Tests.Completion
public import PlanarDrift.Proofs.Density.AssemblyMoments

/-! `Residual.GoodMeasurable` (§11.2, §1.8): the event `𝒢(□)` is a measurable set of drifts,
and "locally good" is determined by the drift in the halo. The norms of the residual and the excess
are measurable by `Gauge.NormsMeasurable`, the norms of `L⁴` by `Model.Continuous` and Tonelli. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace ResidualTests

/-- The normalized norms of `L⁴` of a jointly measurable family are measurable. -/
theorem measurable_avgNorm_four {l : ℝ} (hl : 0 < l) (z : Plane) {f : Drift → Plane → ℝ}
    (hf : Measurable fun x : Drift × Plane => f x.1 x.2) :
    Measurable fun b => avgNorm 4 z l (f b) := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  have h : ∀ b, AEStronglyMeasurable (f b) (squareMeasure z l) := fun b =>
    (hf.comp measurable_prodMk_left).aestronglyMeasurable
  have e : (fun b => avgNorm 4 z l (f b)) =
      fun b => (∫⁻ y, ‖f b y‖ₑ ^ (4 : ℝ) ∂squareMeasure z l) ^ (1 / 4 : ℝ) := by
    funext b
    rw [h4, ← avgNorm_rpow (by norm_num) (h b), ← ENNReal.rpow_mul]
    norm_num
  rw [e]
  exact ((hf.enorm.pow_const 4).lintegral_prod_right').pow_const _

theorem measurableSet_goodHalo (hN : Gauge.NormsMeasurable.Stmt) (hC : Model.Continuous.Stmt)
    (μ : Measure Drift) (Q : ℝ) {η : ℝ} (P δ : ℝ) {s : ℝ} (N : ℕ) (x : Plane) (hη : 0 < η)
    (hs : 0 < s) : MeasurableSet (goodHalo μ Q η P N δ s x) := by
  have e : goodHalo μ Q η P N δ s x =
      {b : Drift | ENNReal.ofReal (N * s) * holderNorm (99 / 100) x (N * s) (residual η b s) ≤
          ENNReal.ofReal δ} ∩
        (⋂ K : Fin 2 → Fin N, {b : Drift | gaugeExcess μ η s (subCentre x (N * s) N K) s b ≤
          ENNReal.ofReal δ}) ∩
        {b : Drift | avgNorm 4 x (N * s) (density η b s) +
          avgNorm 4 x (N * s) (fun y => (density η b s y)⁻¹) ≤
            ENNReal.ofReal (coupling η Q s ^ (-P))} := by
    ext b
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.3⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  have h2 : ∀ K : Fin 2 → Fin N, MeasurableSet
      {b : Drift | gaugeExcess μ η s (subCentre x (N * s) N K) s b ≤ ENNReal.ofReal δ} := fun K =>
    measurableSet_le ((hN η s hη.le hs _ s hs).2.2.2 _).2 measurable_const
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · have hem : openSquare x (((0 : ℕ) : ℝ) * s) = ∅ := by
      ext y
      simp only [openSquare, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact ⟨0, by simp⟩
    refine (MeasurableSet.inter ?_ (.iInter h2)).inter ?_
    · simp only [holderNorm, hem]; simp
    · have h0 : squareMeasure x (((0 : ℕ) : ℝ) * s) = 0 := by
        rw [squareMeasure, hem]; simp
      simp only [avgNorm, h0, eLpNorm_measure_zero]
      exact .const _
  · have hl : 0 < N * s := by positivity
    have c := (hC η s hη.le hs).1.measurable
    exact ((measurableSet_le (((hN η s hη.le hs x _ hl).1 _).const_mul _) measurable_const).inter
      (.iInter h2)).inter (measurableSet_le ((measurable_avgNorm_four hl x c).add
        (measurable_avgNorm_four hl x c.inv)) measurable_const)

end ResidualTests

open ResidualTests

theorem Residual.GoodMeasurable.proof_of (hN : Gauge.NormsMeasurable.Stmt)
    (hC : Model.Continuous.Stmt) : Residual.GoodMeasurable.Stmt := by
  intro μ _ Q η P δ s N x hη hs
  have hG := measurableSet_goodHalo hN hC μ Q P δ N x hη hs
  refine ⟨hG, ?_⟩
  have h1 : MeasurableSet {c : Drift | ENNReal.ofReal (1 - coupling η Q s ^ 2) ≤
      Drift.condLaw μ (halo N s x) c (goodHalo μ Q η P N δ s x)} :=
    measurableSet_le measurable_const (Kernel.measurable_coe _ hG)
  exact ⟨_, h1, rfl⟩

end PlanarDrift
