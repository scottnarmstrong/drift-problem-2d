module

public import PlanarDrift.Proofs.Model.Covariance.CovInt
public import PlanarDrift.Defs.Space

/-! The covariance of two integrals is the integral of the covariances, and the covariances of the
values of a continuous bounded field are continuous functions of the two points; for `u.CU.sumcov`,
§11.4. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift.LatticeCov

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma cov_integral {X Y : Ω → Plane → ℝ} {U V : Plane → ℝ}
    (hX : Measurable (Function.uncurry X)) (hY : Measurable (Function.uncurry Y))
    (hU : Integrable U) (hV : Integrable V) (hXU : ∀ ω x, |X ω x| ≤ U x)
    (hYV : ∀ ω x, |Y ω x| ≤ V x) :
    cov[fun ω => ∫ x, X ω x, fun ω => ∫ y, Y ω y; μ] =
      ∫ p : Plane × Plane, cov[fun ω => X ω p.1, fun ω => Y ω p.2; μ] := by
  have iX : Integrable (Function.uncurry X) (μ.prod volume) :=
    (hU.comp_snd μ).mono' hX.aestronglyMeasurable (.of_forall fun q => hXU q.1 q.2)
  have iY : Integrable (Function.uncurry Y) (μ.prod volume) :=
    (hV.comp_snd μ).mono' hY.aestronglyMeasurable (.of_forall fun q => hYV q.1 q.2)
  have iUV : Integrable fun p : Plane × Plane => U p.1 * V p.2 := hU.mul_prod hV
  have hb (ω : Ω) (p : Plane × Plane) : ‖X ω p.1 * Y ω p.2‖ ≤ U p.1 * V p.2 := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hXU _ _) (hYV _ _) (abs_nonneg _) ((abs_nonneg _).trans (hXU ω _))
  have mXY : Measurable fun q : Ω × (Plane × Plane) => X q.1 q.2.1 * Y q.1 q.2.2 :=
    (hX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hY.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have iXY : Integrable (Function.uncurry fun ω (p : Plane × Plane) => X ω p.1 * Y ω p.2)
      (μ.prod volume) :=
    (iUV.comp_snd μ).mono' mXY.aestronglyMeasurable (.of_forall fun q => hb q.1 q.2)
  have eXY (ω : Ω) : (∫ x, X ω x) * ∫ y, Y ω y = ∫ p : Plane × Plane, X ω p.1 * Y ω p.2 :=
    (integral_prod_mul _ _).symm
  have h1 : Integrable (fun ω => (∫ x, X ω x) * ∫ y, Y ω y) μ := by
    simp only [eXY]; exact iXY.integral_prod_left
  have jX : Integrable (fun ω => ∫ x, X ω x) μ := iX.integral_prod_left
  have jY : Integrable (fun ω => ∫ y, Y ω y) μ := iY.integral_prod_left
  rw [CovFields.cov_eq_sub jX jY h1]
  simp only [eXY]
  have sX : Integrable fun x => ∫ ω, X ω x ∂μ := iX.integral_prod_right
  have sY : Integrable fun y => ∫ ω, Y ω y ∂μ := iY.integral_prod_right
  have hc (p : Plane × Plane) : cov[fun ω => X ω p.1, fun ω => Y ω p.2; μ] =
      ∫ ω, X ω p.1 * Y ω p.2 ∂μ - (∫ ω, X ω p.1 ∂μ) * ∫ ω, Y ω p.2 ∂μ := by
    refine CovFields.cov_eq_sub ?_ ?_ ?_
    · exact Integrable.of_bound (hX.comp measurable_prodMk_right).aestronglyMeasurable (U p.1)
        (.of_forall fun ω => hXU ω _)
    · exact Integrable.of_bound (hY.comp measurable_prodMk_right).aestronglyMeasurable (V p.2)
        (.of_forall fun ω => hYV ω _)
    · exact Integrable.of_bound (mXY.comp measurable_prodMk_right).aestronglyMeasurable
        (U p.1 * V p.2) (.of_forall fun ω => hb ω p)
  have jXY : Integrable fun p : Plane × Plane => ∫ ω, X ω p.1 * Y ω p.2 ∂μ :=
    iXY.integral_prod_right
  simp only [hc]
  rw [integral_sub jXY (sX.mul_prod sY), integral_integral_swap iXY,
    integral_integral_swap iX, integral_integral_swap iY]
  congr 1
  exact (integral_prod_mul _ _).symm

/-- The covariances of the values of a bounded continuous field. -/
lemma continuous_cov {μ : Measure Drift} [IsProbabilityMeasure μ] {F : Drift → Plane → Plane}
    (hF : Continuous fun q : Drift × Plane => F q.1 q.2) {M : ℝ} (hM : ∀ b y, ‖F b y‖ ≤ M)
    (i j : Fin 2) :
    Continuous fun p : Plane × Plane => cov[fun b => F b p.1 i, fun b => F b p.2 j; μ] := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hc (i : Fin 2) : Continuous fun q : Drift × Plane => F q.1 q.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hF
  have hb (i : Fin 2) (b : Drift) (y : Plane) : ‖F b y i‖ ≤ M :=
    (PiLp.norm_apply_le _ i).trans (hM b y)
  have hd (i : Fin 2) (y : Plane) : Continuous fun b : Drift => F b y i :=
    (hc i).comp (continuous_id.prodMk continuous_const)
  have hs (i : Fin 2) (b : Drift) : Continuous fun y : Plane => F b y i :=
    (hc i).comp (continuous_const.prodMk continuous_id)
  have hbb (b : Drift) (p : Plane × Plane) : ‖F b p.1 i * F b p.2 j‖ ≤ M * M := by
    rw [norm_mul]
    exact mul_le_mul (hb i b _) (hb j b _) (norm_nonneg _) hM0
  have i1 (i : Fin 2) (y : Plane) : Integrable (fun b : Drift => F b y i) μ :=
    Integrable.of_bound (hd i y).aestronglyMeasurable M (.of_forall fun b => hb i b y)
  have i2 (p : Plane × Plane) : Integrable (fun b : Drift => F b p.1 i * F b p.2 j) μ :=
    Integrable.of_bound ((hd i _).mul (hd j _)).aestronglyMeasurable (M * M)
      (.of_forall fun b => hbb b p)
  have e : (fun p : Plane × Plane => cov[fun b => F b p.1 i, fun b => F b p.2 j; μ]) =
      fun p => ∫ b, F b p.1 i * F b p.2 j ∂μ - (∫ b, F b p.1 i ∂μ) * ∫ b, F b p.2 j ∂μ :=
    funext fun p => CovFields.cov_eq_sub (i1 i _) (i1 j _) (i2 p)
  have hm (i : Fin 2) : Continuous fun y : Plane => ∫ b, F b y i ∂μ :=
    continuous_of_dominated (bound := fun _ => M) (fun y => (i1 i y).aestronglyMeasurable)
      (fun y => .of_forall fun b => hb i b y) (integrable_const _) (.of_forall fun b => hs i b)
  rw [e]
  refine Continuous.sub ?_ (((hm i).comp continuous_fst).mul ((hm j).comp continuous_snd))
  exact continuous_of_dominated (bound := fun _ => M * M)
    (fun p => (i2 p).aestronglyMeasurable) (fun p => .of_forall fun b => hbb b p)
    (integrable_const _)
    (.of_forall fun b => ((hs i b).comp continuous_fst).mul ((hs j b).comp continuous_snd))

end PlanarDrift.LatticeCov
