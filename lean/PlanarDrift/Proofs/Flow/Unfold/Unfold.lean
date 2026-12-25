module

public import PlanarDrift.Proofs.Flow.Clusters.Sums
public import PlanarDrift.Proofs.Flow.Unfold.Sum
public import PlanarDrift.Proofs.Closing.Flow1

/-! `Flow.Unfold.Stmt` (`u.s7.unfold`, Step 1 of Proposition 7.10, §7.6), from
`Flow.MeanBond.Stmt` and the landed proofs of `Flow.SeriesMean.Stmt`, `Flow.MeanCorrection.Stmt`,
`Flow.ClusterAll.Stmt`, `Flow.ChainBound.Stmt` and `Flow.Isolated.Stmt`. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift.FlowUnfold

open FlowCoup FlowSeries

/-- The functionals `θ ∫_{□_0} 𝖱̄` and their sum. -/
private theorem exists_functionals {ℓ : ℕ} {B M : ℝ} (hℓ : 1 ≤ ℓ) (hM : 1 ≤ M) (K : ℝ) {R : Bond ℓ}
    (hR : IsBond B (1 / 10) M R) : ∃ (J : LocalSpace ℓ →L[ℝ] ℝ) (Ψ : SourceSpace →L[ℝ] ℝ)
      (f : Pt → ℝ), (∀ w, J w = (K ^ 2)⁻¹ * w.mean) ∧ (∀ u, Ψ u = meanFunctional K R u) ∧
      Summable f ∧ (∀ y, ‖J.comp (R y)‖ ≤ f y) ∧
      ∀ u, HasSum (fun y => J.comp (R y) u) (Ψ u) := by
  obtain ⟨I, hI, -⟩ := FlowSeries.exists_mean (l := ℓ) (by exact_mod_cast hℓ)
  obtain ⟨c, hc⟩ := Bg.LatticeSum.proof (1 / 10) (by norm_num)
  set J := (K ^ 2)⁻¹ • I with hJ
  have hJ' (w) : J w = (K ^ 2)⁻¹ * w.mean := by rw [hJ, ← hI]; rfl
  have sf : Summable fun y => ‖J‖ * (B * Bg.weight 0 (1 / 10) M y) :=
    ((hc M 0 hM).1.mul_left B).mul_left ‖J‖
  have hf (y) : ‖J.comp (R y)‖ ≤ ‖J‖ * (B * Bg.weight 0 (1 / 10) M y) :=
    (J.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hR.norm_le y) (norm_nonneg _))
  have hs : Summable fun y => J.comp (R y) := Summable.of_norm_bounded sf hf
  have hΨ (u) : HasSum (fun y => J.comp (R y) u) ((∑' y, J.comp (R y)) u) :=
    hs.hasSum.mapL (ContinuousLinearMap.apply ℝ ℝ u)
  refine ⟨J, ∑' y, J.comp (R y), _, hJ', fun u => ?_, sf, hf, hΨ⟩
  rw [← (hΨ u).tsum_eq, meanFunctional, ← tsum_mul_left]
  exact tsum_congr fun y => hJ' _

end PlanarDrift.FlowUnfold

namespace PlanarDrift

open FlowUnfold FlowCoup in
/-- `u.s7.unfold`. -/
theorem Flow.Unfold.proof_of (H2 : Flow.MeanBond.Stmt) : Flow.Unfold.Stmt := by
  intro L
  obtain ⟨C₀, hC₀⟩ := FlowSeries.exists_convConst
  obtain ⟨g₁, hg₁, H1⟩ := Flow.SeriesMean.proof_of Flow.FreeBond.proof H2 L
  obtain ⟨N, g₂, hg₂, H2⟩ := H2 L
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
    ⟨Flow.ChainBound.proof, Flow.Isolated.proof, hμ, hℓ, hD, hc,
      fun b => (h3 g σ K (2 * A) ℓ _ _ hg.2.1
      (FlowSeries.range_double hr) hb (hc.bound b)).1, hC ℓ K hK hℓ, by positivity,
      h4 g σ K A ℓ hg.2.2 hr⟩
  obtain ⟨J, Ψ, f, hJ, hΨ, sf, hf, hsum⟩ := exists_functionals hℓ hM K
    (R := lawBond μ K R D) hb
  set T := ∫ b, D b ∂μ with hTdef
  set x := linearHat K (lawBond μ K R D) T 0 with hx
  set x₁ := LocalSpace.coord ℓ 0 with hx₁
  constructor
  · intro m m'
    refine (hS.summable_covQ Ψ Ψ x m m').congr fun p => ?_
    unfold chainValue
    simp only [← hΨ]
    rfl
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
  have key := hS.unfold_sum x (J (∑' y, lawBond μ K R D y (T x₁))) hf sf hsum fun _ => rfl
  have e3 (z : Pt) : (fun b => (K ^ 2)⁻¹ * (linearField K R D 0 b z).mean) = fun b =>
      J (∑' y, lawBond μ K R D y (T x₁)) + J (seriesSum (1 - (K ^ 2)⁻¹) (lawBond μ K R D)
        (centredAt μ D b) (fun z' => centredAt μ D b z' x) z) := by
    funext b
    rw [← hJ, e2, map_add]
  unfold modifiedStrength
  simp only [e3]
  refine key.congr_fun fun m => ?_
  unfold strengthTerm chainValue
  simp only [← hΨ]
  rfl

end PlanarDrift
