module

public import PlanarDrift.Statements.Flow.Variance
import PlanarDrift.Proofs.Flow.Units.Moments
import PlanarDrift.Proofs.Model.Continuity.Measurable
import PlanarDrift.Proofs.Model.Resolvent.Affine
import PlanarDrift.Proofs.Model.Resolvent.Born
import PlanarDrift.Proofs.Model.Resolvent.Kernel

/-! Target `Flow.SquareUnits.Stmt` (§7.10, the change of units for the mean square displacement):
for an integer `n ≥ 1` the number `meanSquare` of the law of `b(n ·)` at the length `K` is that of
`μ` at the length `K n`, divided by `n²`.

As the clause on `runningDiffusivity` in `Flow.Units.proof_of`: similarity of the resolvent
(`Resolvent.Affine`), periodicity in law, and the change of variables over a square of side `n`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace SquareUnits

open FlowUnits

variable {η r : ℝ}

/-- The squared mean displacement. -/
private noncomputable def disp (η : ℝ) (b : Plane → Plane) (r : ℝ) (x : Plane) : ℝ≥0∞ :=
  ‖resolventMean η b r (fun y => y) x - x‖ₑ ^ 2

/-- The squared mean displacement in units of `s`. -/
private theorem disp_dilate (η : ℝ) (b : Drift) {K s : ℝ} (hK : 0 < K) (hs : 0 < s)
    (y : Plane) : disp η b (K * s) (s • y) =
      ENNReal.ofReal (s ^ 2) * disp (s * η) (Drift.dilate s b) K y := by
  have h : resolventMean η b (K * s) (fun z => z) (s • y) =
      s • resolventMean (s * η) (Drift.dilate s b) K (fun z => z) y := by
    rw [resolventMean, resolventMean, law_dilate Resolvent.Affine.proof η b hK hs]
    exact ((Homeomorph.smulOfNeZero s hs.ne').measurableEmbedding.integral_map _).trans
      (integral_smul s _)
  rw [disp, disp, h, ← smul_sub, enorm_smul, mul_pow, Real.enorm_of_nonneg hs.le,
    ENNReal.ofReal_pow hs.le]

/-- The squared mean displacement of a shifted drift. -/
private theorem disp_shift (hη : 0 ≤ η) (hr : 0 < r) (b : Drift) (z x : Plane) :
    disp η (Drift.shift z b) r x = disp η b r (x + z) := by
  have := isProb_law Resolvent.Law.proof hη hr (Drift.shift z b) x
  have hi := (memLp_id Resolvent.Law.proof hη hr (Drift.shift z b) x).integrable one_le_two
  have h : resolventMean η b r (fun y => y) (x + z) =
      resolventMean η (Drift.shift z b) r (fun y => y) x + z := by
    rw [resolventMean, resolventMean, law_shift Resolvent.Affine.proof η b hr,
      (measurableEmbedding_addRight z).integral_map, integral_add hi (integrable_const _),
      integral_const, probReal_univ, one_smul]
  rw [disp, disp, h, add_sub_add_right_eq_sub]

private theorem measurable_disp (hη : 0 ≤ η) (hr : 0 < r) :
    Measurable fun q : Drift × Plane => disp η q.1 r q.2 := by
  have hM : Model.Measurable.Stmt.{0} := Model.Measurable.proof_of Resolvent.Born.proof
  have h0 := (hM Drift (fun b => b) η (r ^ 2)⁻¹ Drift.measurable_value
    fun b x => b.norm_value_le x).1 (by positivity)
  have h1 : Measurable fun q : Drift × Plane => resolventLaw η q.1 r q.2 := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [resolventLaw, green, Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul]
    refine Measurable.const_mul ?_ _
    have h4 : Measurable fun p : (Drift × Plane) × Plane => (p.1.1, p.1.2, p.2) := by fun_prop
    have h5 := h0.comp h4
    simp only [Function.comp_def] at h5
    exact h5.lintegral_prod_right'
  let κ : Kernel (Drift × Plane) Plane := ⟨_, h1⟩
  have : IsMarkovKernel κ := ⟨fun q => isProb_law Resolvent.Law.proof hη hr q.1 q.2⟩
  have h2 : StronglyMeasurable (Function.uncurry fun (_ : Drift × Plane) (y : Plane) => y) :=
    measurable_snd.stronglyMeasurable
  have h3 : Measurable fun q : Drift × Plane => resolventMean η q.1 r (fun y => y) q.2 :=
    (h2.integral_kernel_prod_right (κ := κ)).measurable
  exact ((h3.sub measurable_snd).enorm).pow_const 2

/-- The mean of the squared displacement is periodic. -/
private theorem lintegral_disp_periodic {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q)
    (hη : 0 ≤ η) (hr : 0 < r) (k : Fin 2 → ℤ) (x : Plane) :
    ∫⁻ b : Drift, disp η b r (x + latticePoint k) ∂μ = ∫⁻ b : Drift, disp η b r x ∂μ := by
  rw [← lintegral_shift hμ k fun b => disp η b r x]
  exact lintegral_congr fun b => (disp_shift hη hr b _ x).symm

/-- The identity of the units, for the integrals in `[0,∞]`. -/
private theorem lintegral_units {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}
    (hμ : IsDriftLaw μ Q) {n : ℕ} (hn : 0 < n) {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K) :
    ENNReal.ofReal ((n : ℝ) ^ 2) * ∫⁻ b : Drift, (∫⁻ x in unitCell,
        disp (n * η) b K x) ∂(μ.map (Drift.dilate n)) =
      ∫⁻ b : Drift, (∫⁻ x in unitCell, disp η b (K * n) x) ∂μ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < K * n := by positivity
  have hm := measurable_disp hη hr
  have hmn : Measurable fun q : Drift × Plane => disp η q.1 (K * n) ((n : ℝ) • q.2) := by
    have h := hm.comp
      ((measurable_fst (α := Drift) (β := Plane)).prodMk (measurable_snd.const_smul (n : ℝ)))
    simp only [Function.comp_def] at h
    exact h
  rw [lintegral_dilate μ hn0.ne', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top (r := (n : ℝ) ^ 2)),
    ← disp_dilate η _ hK hn0]
  rw [lintegral_lintegral_swap hmn.aemeasurable,
    lintegral_lintegral_swap (f := fun (b : Drift) x => disp η b (K * n) x) hm.aemeasurable]
  exact setLIntegral_smul (g := fun x => ∫⁻ b : Drift, disp η b (K * n) x ∂μ)
    (lintegral_disp_periodic hμ hη hr) hn

end SquareUnits

open SquareUnits in
/-- **Target `Flow.SquareUnits`**, §7.10: the mean square displacement in units of `n`. -/
theorem Flow.SquareUnits.proof : Flow.SquareUnits.Stmt := by
  intro μ _ Q hμ n hn η K hη hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := congrArg ENNReal.toReal (lintegral_units hμ (show 0 < n by omega) hη hK)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  simp only [disp] at h
  rw [meanSquare, meanSquare, ← h]
  field_simp

end PlanarDrift
