module

public import PlanarDrift.Proofs.Elliptic.SmallB.Cells
public import PlanarDrift.Statements.Elliptic.Small
import PlanarDrift.Proofs.Bg.Prob.SeparatedIndep
import PlanarDrift.Proofs.Bg.Sums.Hoeffding
import PlanarDrift.Proofs.Model.SetupIndep

/-! Targets `BC.Concentration.Stmt` and `BC.ConcentrationL2.Stmt`: Hoeffding's inequality for linear
functionals of the drift, (5.4) and (5.5), §5.1. The classes are the four
classes of cells modulo `2ℤ²`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace SmallB

open BgMean

/-- The integrals of `|K|` over the cells have a finite sum of squares. -/
theorem summable_sq_cell {K : Plane → Plane} (hK : Integrable K) :
    Summable fun k : Fin 2 → ℤ => (∫ x in cellAt k, ‖K x‖) ^ 2 := by
  have h := (hasSum_integral_iUnion measurableSet_cellAt pairwise_disjoint_cellAt
    hK.norm.integrableOn).summable
  refine .of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (h.mul_left (∫ x, ‖K x‖))
  rw [sq]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => norm_nonneg _)
  exact setIntegral_le_integral hK.norm (.of_forall fun x => norm_nonneg _)

theorem concentration_aux {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}
    (hμ : IsDriftLaw μ Q) {K : Plane → Plane} (hKm : StronglyMeasurable K) (hK : Integrable K)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {b | t * √(∑' k : Fin 2 → ℤ, (∫ x in cellAt k, ‖K x‖) ^ 2) <
        |∫ x, ⟪K x, b x - meanDrift μ x⟫|} ≤ ENNReal.ofReal (8 * Real.exp (-(1 / 32 * t ^ 2))) := by
  set V := ∑' k : Fin 2 → ℤ, (∫ x in cellAt k, ‖K x‖) ^ 2 with hV
  have hs := summable_sq_cell hK
  have hle (s : Finset (Fin 2 → ℤ)) : ∑ k ∈ s, (∫ x in cellAt k, ‖K x‖) ^ 2 ≤ V :=
    hs.sum_le_tsum s fun k _ => sq_nonneg _
  have hV0 : 0 ≤ V := tsum_nonneg fun k => sq_nonneg _
  rcases hV0.eq_or_lt with h0 | hVpos
  · -- all parts vanish
    have hz (k : Fin 2 → ℤ) (b : Drift) : cellPart K k b = 0 := by
      have h1 := hle {k}
      rw [Finset.sum_singleton, ← h0] at h1
      have h2 : ∫ x in cellAt k, ‖K x‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm h1 (sq_nonneg _))
      have h3 := abs_cellPart_le hK k b
      rw [h2] at h3
      exact abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _))
    have he : {b : Drift | t * √V < |∫ x, ⟪K x, b x - meanDrift μ x⟫|} = ∅ := by
      refine eq_empty_of_forall_notMem fun b hb => ?_
      have h1 := hasSum_cellPart (μ := μ) hK b
      simp only [hz, integral_zero, sub_zero] at h1
      have h2 := h1.unique hasSum_zero
      rw [mem_ofPred_eq, h2, ← h0] at hb
      simp at hb
    rw [he, measure_empty]
    exact zero_le
  have hI := Drift.Independent.proof_of Bg.SeparatedIndep.proof μ Q hμ
  have h := Bg.ColoredHoeffding.proof Drift (Fin 2 → ℤ) (Fin 2 → ZMod 2) μ
    (fun k i => (k i : ZMod 2)) (cellPart K) (fun b => ∫ x, ⟪K x, b x - meanDrift μ x⟫)
    (fun k => ∫ x in cellAt k, ‖K x‖) V (fun k => (measurable_cellPart hKm k).aemeasurable)
    (fun c => (hI {k : Fin 2 → ℤ // (fun i => (k i : ZMod 2)) = c} (fun k => cellInterior k)
      (fun k => isOpen_cellInterior _) (fun k m hkm x hx y hy =>
        one_le_dist_of_parity (fun h => hkm (Subtype.ext h))
          (fun i => congrFun (k.2.trans m.2.symm) i) hx hy)).2 (fun _ => ℝ)
      (fun k => cellPart K k) (fun k => measurable_cellPart hKm k) fun k b => cellPart_cut K k b)
    (fun k => .of_forall (abs_cellPart_le hK k)) hle
    (.of_forall fun b => hasSum_cellPart hK b) (t * √V) (by positivity)
  refine h.trans_eq ?_
  have hc : (Fintype.card (Fin 2 → ZMod 2) : ℝ) = 4 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  rw [hc, mul_pow, Real.sq_sqrt hV0]
  congr 3
  · norm_num
  · field_simp
    ring

/-- The inequality of Cauchy and Schwarz in a cell. -/
theorem sq_cell_le {K : Plane → Plane} (hK : Integrable K) (hK2 : MemLp K 2 volume)
    (k : Fin 2 → ℤ) : (∫ x in cellAt k, ‖K x‖) ^ 2 ≤ ∫ x in cellAt k, ‖K x‖ ^ 2 := by
  set a := ∫ x in cellAt k, ‖K x‖ with ha
  have h1 : Integrable (fun x => ‖K x‖) (volume.restrict (cellAt k)) := hK.norm.restrict
  have h2 : Integrable (fun x => ‖K x‖ ^ 2) (volume.restrict (cellAt k)) :=
    ((memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK2).restrict
  have : IsFiniteMeasure (volume.restrict (cellAt k)) :=
    isFiniteMeasure_restrict.2 (volume_cellAt_ne_top k)
  have h3 : 0 ≤ ∫ x in cellAt k, (‖K x‖ ^ 2 - 2 * a * ‖K x‖ + a ^ 2) :=
    integral_nonneg fun x => by
      change 0 ≤ ‖K x‖ ^ 2 - 2 * a * ‖K x‖ + a ^ 2
      nlinarith [sq_nonneg (‖K x‖ - a)]
  have h4 : ∫ x in cellAt k, (‖K x‖ ^ 2 - 2 * a * ‖K x‖ + a ^ 2) =
      (∫ x in cellAt k, ‖K x‖ ^ 2) - 2 * a * a + a ^ 2 := by
    have h5 : Integrable (fun x => ‖K x‖ ^ 2 - 2 * a * ‖K x‖) (volume.restrict (cellAt k)) :=
      h2.sub (h1.const_mul _)
    rw [integral_add h5 (integrable_const _),
      integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const,
      measureReal_restrict_apply_univ, volume_real_cellAt, one_smul]
  rw [h4] at h3
  nlinarith

theorem setOf_eq_cellAt (k : Fin 2 → ℤ) :
    {x : Plane | x - latticePoint k ∈ unitCell} = cellAt k := by
  ext x
  rw [mem_cellAt]
  refine forall_congr' fun i => ?_
  change 0 ≤ x i - (k i : ℝ) ∧ x i - (k i : ℝ) < 1 ↔ _
  rw [Int.floor_eq_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end SmallB

open SmallB BgMean

/-- (5.4), §5.1. -/
theorem BC.Concentration.proof : BC.Concentration.Stmt := by
  refine ⟨8, 1 / 32, by norm_num, by norm_num, fun μ _ Q hμ K hK t ht => ?_⟩
  obtain ⟨K', hKm, hKK⟩ := hK.aestronglyMeasurable
  have h := concentration_aux hμ hKm (hK.congr hKK) ht
  have e1 (k : Fin 2 → ℤ) : ∫ x in {x | x - latticePoint k ∈ unitCell}, ‖K x‖ =
      ∫ x in cellAt k, ‖K' x‖ := by
    rw [setOf_eq_cellAt]
    exact integral_congr_ae (ae_restrict_of_ae (hKK.mono fun x hx => congrArg norm hx))
  have e2 (b : Drift) : ∫ x, ⟪K x, b x - meanDrift μ x⟫ = ∫ x, ⟪K' x, b x - meanDrift μ x⟫ :=
    integral_congr_ae (hKK.mono fun x hx => by simp only [hx])
  simp only [e1, e2]
  exact h

/-- (5.5), §5.1. -/
theorem BC.ConcentrationL2.proof : BC.ConcentrationL2.Stmt := by
  obtain ⟨C, c, hC, hc, H⟩ := BC.Concentration.proof
  refine ⟨C, c, hC, hc, fun μ _ Q hμ K hK hK2 t ht => ?_⟩
  refine (measure_mono fun b hb => ?_).trans (H μ Q hμ K hK t ht)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) ht) hb
  have h2 := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK2
  have h3 := hasSum_integral_iUnion measurableSet_cellAt pairwise_disjoint_cellAt h2.integrableOn
  rw [iUnion_cellAt, setIntegral_univ] at h3
  simp only [setOf_eq_cellAt]
  rw [← h3.tsum_eq]
  exact (summable_sq_cell hK).tsum_le_tsum (sq_cell_le hK hK2) h3.summable

end PlanarDrift
