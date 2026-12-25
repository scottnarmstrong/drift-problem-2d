module

public import PlanarDrift.Proofs.Bg.Mean.Cells
public import PlanarDrift.Defs.Small
public import PlanarDrift.Proofs.Model.Drift.Local
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The integrals of `K · 𝐛` over the cells of the lattice, for (5.4), §5.1: they are
measurable functions of the drift, determined by the drift in the interior of the cell, and their
means are the integrals of `K · 𝔼𝐛`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.SmallB

open BgMean

/-- The interior of the cell of `k`. -/
noncomputable def cellInterior (k : Fin 2 → ℤ) : Set Plane :=
  openSquare (WithLp.toLp 2 fun i => (k i : ℝ) + 1 / 2) 1

theorem mem_cellInterior {k : Fin 2 → ℤ} {x : Plane} :
    x ∈ cellInterior k ↔ ∀ i, (k i : ℝ) < x i ∧ x i < k i + 1 := by
  refine forall_congr' fun i => ?_
  change |x i - ((k i : ℝ) + 1 / 2)| < 1 / 2 ↔ _
  rw [abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem isOpen_cellInterior (k : Fin 2 → ℤ) : IsOpen (cellInterior k) := by
  have h : cellInterior k = ⋂ i : Fin 2, (fun x : Plane => x i) ⁻¹' Ioo (k i : ℝ) (k i + 1) := by
    ext x
    simp [mem_cellInterior]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (by fun_prop : Continuous fun x : Plane => x i)

theorem volume_real_cellAt (k : Fin 2 → ℤ) : volume.real (cellAt k) = 1 := by
  have h := setIntegral_cellAt_eq (fun _ : Plane => (1 : ℝ)) k
  simpa [volume_real_unitCell] using h

theorem volume_cellAt_ne_top (k : Fin 2 → ℤ) : volume (cellAt k) ≠ ∞ :=
  (isBounded_cellAt k).measure_lt_top.ne

theorem cellInterior_ae_eq (k : Fin 2 → ℤ) : cellInterior k =ᵐ[volume] cellAt k := by
  have hsub : cellInterior k ⊆ cellAt k := fun x hx => mem_cellAt.2 fun i => by
    have := mem_cellInterior.1 hx i
    exact Int.floor_eq_iff.2 ⟨this.1.le, this.2⟩
  refine ae_eq_of_subset_of_measure_ge hsub ?_
    (isOpen_cellInterior k).measurableSet.nullMeasurableSet (volume_cellAt_ne_top k)
  have h1 : volume.real (cellInterior k) = 1 := by
    rw [cellInterior, Hoelder.volume_real_openSquare _ zero_le_one, one_pow]
  have h2 := volume_real_cellAt k
  have h3 : volume (cellInterior k) ≠ ∞ :=
    ((measure_mono hsub).trans_lt (volume_cellAt_ne_top k).lt_top).ne
  rw [← ENNReal.ofReal_toReal h3, ← ENNReal.ofReal_toReal (volume_cellAt_ne_top k)]
  exact ENNReal.ofReal_le_ofReal (h2.trans h1.symm).le

/-- The interiors of two cells whose indices have the same parity have distance at least one. -/
theorem one_le_dist_of_parity {k m : Fin 2 → ℤ} (hkm : k ≠ m)
    (hp : ∀ i, (k i : ZMod 2) = (m i : ZMod 2)) {x y : Plane} (hx : x ∈ cellInterior k)
    (hy : y ∈ cellInterior m) : 1 ≤ dist x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hkm
  have hd : (2 : ℤ) ∣ m i - k i := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (hp i)
  have h1 : |x i - y i| ≤ dist x y := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x - y) i
  refine le_trans ?_ h1
  have hx := mem_cellInterior.1 hx i
  have hy := mem_cellInterior.1 hy i
  obtain h | h : k i + 2 ≤ m i ∨ m i + 2 ≤ k i := by omega
  · have h' : (k i : ℝ) + 2 ≤ m i := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith [hx.2, hy.1])]
    linarith [hx.2, hy.1]
  · have h' : (m i : ℝ) + 2 ≤ k i := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith [hx.1, hy.2])]
    linarith [hx.1, hy.2]

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {K : Plane → Plane}

theorem integrable_drift_eval (x : Plane) : Integrable (fun b : Drift => b x) μ :=
  Integrable.of_bound (Drift.measurable_eval x).aestronglyMeasurable 1
    (.of_forall fun b => b.norm_value_le x)

theorem measurable_meanDrift : Measurable (meanDrift μ) := by
  have h : StronglyMeasurable fun q : Plane × Drift => q.2 q.1 :=
    (Drift.measurable_value.comp measurable_swap).stronglyMeasurable
  exact (h.integral_prod_right' (ν := μ)).measurable

theorem norm_meanDrift_le (x : Plane) : ‖meanDrift μ x‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (.of_forall fun b : Drift => b.norm_value_le x)
  rw [probReal_univ, mul_one] at h
  exact h

/-- A bounded field can be paired with an integrable one. -/
theorem integrable_inner_of_bound (hK : Integrable K) {f : Plane → Plane} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) : Integrable fun x => ⟪K x, f x⟫ := by
  refine (hK.norm.mul_const B).mono' (hK.aestronglyMeasurable.inner hf.aestronglyMeasurable)
    (.of_forall fun x => (norm_inner_le_norm _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

theorem integrable_inner_drift (hK : Integrable K) (b : Drift) : Integrable fun x => ⟪K x, b x⟫ :=
  integrable_inner_of_bound hK b.measurable_coe b.norm_value_le

theorem integrable_inner_mean (hK : Integrable K) : Integrable fun x => ⟪K x, meanDrift μ x⟫ :=
  integrable_inner_of_bound hK measurable_meanDrift norm_meanDrift_le

/-- The part of `∫ K · 𝐛` in the cell of `k`. -/
@[expose] noncomputable def cellPart (K : Plane → Plane) (k : Fin 2 → ℤ) (b : Drift) : ℝ :=
  ∫ x in cellAt k, ⟪K x, b x⟫

theorem measurable_cellPart (hK : StronglyMeasurable K) (k : Fin 2 → ℤ) :
    Measurable (cellPart K k) := by
  have h : StronglyMeasurable fun q : Drift × Plane => ⟪K q.2, q.1 q.2⟫ :=
    (hK.comp_measurable measurable_snd).inner Drift.measurable_value.stronglyMeasurable
  exact (h.integral_prod_right' (ν := volume.restrict (cellAt k))).measurable

theorem cellPart_cut (K : Plane → Plane) (k : Fin 2 → ℤ) (b : Drift) :
    cellPart K k (Drift.cut (cellInterior k) b) = cellPart K k b := by
  unfold cellPart
  rw [← setIntegral_congr_set (cellInterior_ae_eq k),
    ← setIntegral_congr_set (cellInterior_ae_eq k)]
  have hm := (isOpen_cellInterior k).measurableSet
  refine setIntegral_congr_ae hm ((Drift.cut_ae_eq b hm).mono fun x hx hxk => ?_)
  rw [hx, indicator_of_mem hxk]

theorem abs_cellPart_le (hK : Integrable K) (k : Fin 2 → ℤ) (b : Drift) :
    |cellPart K k b| ≤ ∫ x in cellAt k, ‖K x‖ := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hK.norm.restrict (.of_forall fun x => ?_)
  refine (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (b.norm_value_le x))

/-- Fubini: the mean of the part of a cell. -/
theorem integral_cellPart (hK : Integrable K) (k : Fin 2 → ℤ) :
    ∫ b, cellPart K k b ∂μ = ∫ x in cellAt k, ⟪K x, meanDrift μ x⟫ := by
  have hi : Integrable (fun q : Drift × Plane => ⟪K q.2, q.1 q.2⟫)
      (μ.prod (volume.restrict (cellAt k))) := by
    have h1 : Integrable (fun q : Drift × Plane => (1 : ℝ) * ‖K q.2‖)
        (μ.prod (volume.restrict (cellAt k))) :=
      (integrable_const (1 : ℝ)).mul_prod hK.norm.restrict
    refine h1.mono' (hK.aestronglyMeasurable.restrict.comp_snd.inner
      Drift.measurable_value.aestronglyMeasurable) (.of_forall fun q => ?_)
    rw [one_mul]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (q.1.norm_value_le q.2))
  unfold cellPart
  rw [integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact integral_inner (integrable_drift_eval x) (K x)

/-- The sum over the cells. -/
theorem hasSum_cellPart (hK : Integrable K) (b : Drift) :
    HasSum (fun k => cellPart K k b - ∫ b', cellPart K k b' ∂μ)
      (∫ x, ⟪K x, b x - meanDrift μ x⟫) := by
  have h1 := integrable_inner_drift hK b
  have h2 := integrable_inner_mean (μ := μ) hK
  have h3 := hasSum_integral_iUnion measurableSet_cellAt pairwise_disjoint_cellAt
    (h1.sub h2).integrableOn
  rw [iUnion_cellAt, setIntegral_univ] at h3
  simp only [inner_sub_right]
  convert h3 using 1
  funext k
  rw [integral_cellPart hK]
  exact (integral_sub h1.restrict h2.restrict).symm

end PlanarDrift.SmallB
