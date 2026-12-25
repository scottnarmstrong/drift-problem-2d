module

public import PlanarDrift.Proofs.Flow.Bonds.FreeBond
public import PlanarDrift.Proofs.Flow.Bonds.MeanBond
public import PlanarDrift.Proofs.Flow.Clusters.Isolated
public import PlanarDrift.Proofs.Flow.Clusters.Sums
public import PlanarDrift.Proofs.Flow.Series.SeriesMean
public import PlanarDrift.Proofs.Flow.Space.Injective
public import PlanarDrift.Proofs.Flow.Space.Maps
public import PlanarDrift.Proofs.Flow.Space.MeanCorrection
public import PlanarDrift.Proofs.Flow.Variance.CellProduct
public import PlanarDrift.Proofs.Flow.Variance.SquareUnfoldSum
public import PlanarDrift.Statements.Flow.Variance

/-! `Flow.SquareUnfold.Stmt` (Step 3 of Proposition 7.14, §7.10): the mean square of the modified
field, minus the square of its expectation, is the sum over the pairs of chains. The field is a
constant plus the series over the chains of centred corrections, as in `Flow.Unfold.proof_of`; the
sum is unfolded in `SquareUnfoldSum.lean`. The absolute convergence comes from the sum over all
pairs, linked or not, since both outer bonds decay; so `Flow.IsolatedProduct.Stmt` is not used. -/

public section

open MeasureTheory Set

namespace PlanarDrift

open FlowUnfold FlowCoup SquareUnfold in
/-- §7.10, "the sum over the translates unfolds the integral over `□_0`". -/
theorem Flow.SquareUnfold.proof : Flow.SquareUnfold.Stmt := by
  intro L
  have hF := Flow.FreeBond.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof
  obtain ⟨C₀, hC₀⟩ := FlowSeries.exists_convConst
  obtain ⟨g₁, hg₁, H1⟩ := Flow.SeriesMean.proof_of hF Flow.MeanBond.proof L
  obtain ⟨N, g₂, hg₂, H2⟩ := Flow.MeanBond.proof L
  obtain ⟨g₃, hg₃, h3⟩ := FlowSeries.exists_small (L + L) N hC₀
  obtain ⟨C, hC⟩ := exists_sumBound Flow.ClusterAll.proof
  obtain ⟨g₄, hg₄, h4⟩ := FlowSeries.exists_small_chain L N C
  refine ⟨min (min g₁ g₂) (min g₃ g₄), by positivity,
    fun g σ K A ℓ R D μ _ Q hg hr hR hμ hD => ?_⟩
  simp only [le_min_iff] at hg
  have hK := hr.length_mem.1
  have hK0 : 0 ≤ K := by linarith
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hM := FlowSeries.one_le_length hr
  have hc := isCor_of Flow.MeanCorrection.proof hμ hℓ hD
  have hT := (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  have hb := (H2 g σ K A ℓ R _ hg.1.2 hr hR hT).2.2.2.2.1
  have hS : Setting μ Q ℓ (1 - (K ^ 2)⁻¹) (logs N g) A (K + ℓ) C₀ (C * (ℓ : ℝ) ^ C * K)
      (lawBond μ K R D) D :=
    ⟨Flow.ChainBound.proof, Flow.Isolated.proof_of Flow.MeanCorrection.proof, hμ, hℓ, hD, hc,
      fun b => (h3 g σ K (2 * A) ℓ _ _ hg.2.1
      (FlowSeries.range_double hr) hb (hc.bound b)).1, hC ℓ K hK hℓ, by positivity,
      h4 g σ K A ℓ hg.2.2 hr⟩
  obtain ⟨F, hF, -⟩ := Flow.CellProduct.proof ℓ hℓ
  set T := ∫ b, D b ∂μ with hTdef
  set x := linearHat K (lawBond μ K R D) T 0 with hx
  set x₁ := LocalSpace.coord ℓ 0 with hx₁
  have hP := summable_pairCov hS hF x
  refine ⟨fun m m' => hP.sigma_factor (m, m'), ?_⟩
  -- the field as a constant and a series with the centred corrections
  have e1 : x = x₁ + (1 - (K ^ 2)⁻¹) • ∑' y, lawBond μ K R D y (T x₁) := by
    rw [hx, linearHat, ← (Equiv.neg Pt).tsum_eq fun y => lawBond μ K R D y (T x₁)]
    rfl
  have e2 (b : Drift) (z : Pt) : linearField K R D 0 b z = ∑' y, lawBond μ K R D y (T x₁) +
      seriesSum (1 - (K ^ 2)⁻¹) (lawBond μ K R D) (centredAt μ D b)
        (fun z' => centredAt μ D b z' x) z := by
    have hq : Summable fun z => Bg.weight 0 (1 / 20) (K + ℓ) z * ‖correctionAt D b z x₁‖ := by
      refine Summable.of_nonneg_of_le
        (fun z => mul_nonneg (FlowCoup.weight_nonneg _ _ _ _) (norm_nonneg _)) (fun z => ?_)
        ((hC₀.sum_zero _ hM).1.mul_right (A * ‖x₁‖))
      exact mul_le_mul_of_nonneg_left ((correctionAt D b z).le_of_opNorm_le (hD.norm_le _) _)
        (FlowCoup.weight_nonneg _ _ _ _)
    rw [linearField, H1 g σ K A ℓ R T (correctionAt D b) _ hg.1.1 hr hR hT
      (fun z => ⟨hD.norm_le _, hD.one _⟩) hq z, e1, ← seriesSum_add_const (hS.small b) x₁ (T x₁) z]
    refine congrArg (fun q => seriesSum _ _ _ q z) (funext fun z' => ?_)
    simp [centredAt, hTdef]
  have s := hS.small 0
  set V : Drift → LocalSpace ℓ := fun b => seriesSum (1 - (K ^ 2)⁻¹) (lawBond μ K R D)
    (centredAt μ D b) (fun z' => centredAt μ D b z' x) 0 with hVdef
  have hV (b : Drift) : HasSum (fun a : Chains => (1 - (K ^ 2)⁻¹) ^ a.1 •
      lawBond μ K R D (0 - a.2 0) (val μ D (lawBond μ K R D) x a b)) (V b) :=
    hasSum_seriesSum hS.chainBound (hS.small b) hS.sums hS.q_nonneg hS.le_half x 0
  have key := (hasSum_pairs hS hF x s.nonneg s.le_one hV).sigma fun m =>
    (hP.sigma_factor m).hasSum.mul_left ((1 - (K ^ 2)⁻¹) ^ (m.1 + m.2))
  obtain ⟨bV, mV⟩ := series_bound hS x s.nonneg s.le_one hV
  have e3 := formCov_const_add F (Integrable.of_bound mV _ (.of_forall bV))
    (Integrable.of_bound mV _ (.of_forall bV)) (Integrable.of_bound
      (F.aestronglyMeasurable_comp₂ mV mV) _ (.of_forall fun b =>
        norm_form_le le_rfl (bV b) (bV b)))
    (∑' y, lawBond μ K R D y (T x₁)) (∑' y, lawBond μ K R D y (T x₁))
  have e4 : modifiedSquare μ K R D - (K ^ 2)⁻¹ *
      cellProduct (∫ b, linearField K R D 0 b 0 ∂μ) (∫ b, linearField K R D 0 b 0 ∂μ) =
        (K ^ 2)⁻¹ * formCov μ F V V := by
    rw [← e3, modifiedSquare]
    simp only [e2, formCov, hF, hVdef]
    ring
  rw [e4]
  refine (key.mul_left (K ^ 2)⁻¹).congr_fun fun m => ?_
  rw [squareTerm]
  exact mul_left_comm ((1 - (K ^ 2)⁻¹) ^ (m.1 + m.2)) (K ^ 2)⁻¹ _

end PlanarDrift
