module

public import PlanarDrift.Statements.Elliptic.SecondOrder
public import PlanarDrift.Proofs.Elliptic.SmallA.Diffusivity
public import PlanarDrift.Proofs.Model.Drift.Local
import PlanarDrift.Proofs.Model.Drift.Mean
import Mathlib.Data.Nat.Choose.Multinomial
import PlanarDrift.Proofs.Bg.Mean.Cells

/-! Tools for `BC.SecondOrder` (§7.9): the matrix `S(z)` is bounded and measurable, and it is also
the mean of `b(x-w) ⊗ b(x-w-z)` over the drift and the cell, at the point `-z`, by (P1). -/

public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace PlanarDrift.SecondOrder

open SmallA

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}

theorem measurable_coord_comp {α : Type*} [MeasurableSpace α] {f : α → Drift} {g : α → Plane}
    (hf : Measurable f) (hg : Measurable g) (i : Fin 2) : Measurable fun a => (f a) (g a) i :=
  (by fun_prop : Measurable fun v : Plane => v i).comp (Drift.measurable_value_comp hf hg)

theorem abs_drift_mul_le (b : Drift) (x y : Plane) (i j : Fin 2) : ‖b x i * b y j‖ ≤ 1 := by
  rw [norm_mul]
  refine (mul_le_mul (Drift.abs_coord_le b x i) (Drift.abs_coord_le b y j) (abs_nonneg _)
    zero_le_one).trans (one_mul _).le

/-- The expectation of `b(y) ⊗ b(y')`. -/
noncomputable def pairMean (μ : Measure Drift) (i j : Fin 2) (y y' : Plane) : ℝ :=
  ∫ b : Drift, b y i * b y' j ∂μ

theorem pairMean_def (μ : Measure Drift) (i j : Fin 2) (y y' : Plane) :
    pairMean μ i j y y' = ∫ b : Drift, b y i * b y' j ∂μ := by rw [pairMean]

theorem abs_pairMean_le (i j : Fin 2) (y y' : Plane) : |pairMean μ i j y y'| ≤ 1 := by
  rw [pairMean_def, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (.of_forall fun b =>
    abs_drift_mul_le b y y' i j)).trans (by simp)

theorem measurable_pairMean (i j : Fin 2) :
    Measurable fun q : Plane × Plane => pairMean μ i j q.1 q.2 := by
  have h : Measurable fun p : (Plane × Plane) × Drift => p.2 p.1.1 i * p.2 p.1.2 j :=
    (measurable_coord_comp measurable_snd measurable_fst.fst i).mul
      (measurable_coord_comp measurable_snd measurable_fst.snd j)
  simp only [pairMean_def]
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_pairMean_comp {α : Type*} [MeasurableSpace α] {f g : α → Plane}
    (hf : Measurable f) (hg : Measurable g) (i j : Fin 2) :
    Measurable fun a => pairMean μ i j (f a) (g a) := by
  have h := (measurable_pairMean (μ := μ) i j).comp (hf.prodMk hg)
  simp only [Function.comp_def] at h
  exact h

/-- (P1) for the expectation of `b(x) ⊗ b(x+z)`. -/
theorem pairMean_periodic (hμ : IsDriftLaw μ Q) (i j : Fin 2) (z : Plane) (k : Fin 2 → ℤ) :
    ∀ᵐ x, pairMean μ i j (x + latticePoint k) (x + latticePoint k + z) =
      pairMean μ i j x (x + z) := by
  have hm := (Drift.continuous_shift (latticePoint k)).measurable
  have h1 : ∀ᵐ x : Plane, ∀ᵐ b ∂μ,
      Drift.shift (latticePoint k) b x = b (x + latticePoint k) := by
    refine Measure.ae_ae_comm (p := fun (b : Drift) (x : Plane) =>
      Drift.shift (latticePoint k) b x = b (x + latticePoint k)) ?_ |>.1
      (.of_forall fun b => Drift.shift_ae_eq b _)
    exact measurableSet_eq_fun (Drift.measurable_value_comp (hm.comp measurable_fst) measurable_snd)
      (Drift.measurable_value_comp measurable_fst (measurable_snd.add_const _))
  have h2 := (measurePreserving_add_right volume z).quasiMeasurePreserving.ae h1
  filter_upwards [h1, h2] with x hx hx'
  rw [pairMean_def, pairMean_def]
  conv_rhs => rw [← hμ.stationary k]
  rw [integral_map hm.aemeasurable]
  · refine integral_congr_ae ?_
    filter_upwards [hx, hx'] with b hb hb'
    rw [hb, hb', add_right_comm]
  · exact ((measurable_coord_comp measurable_id measurable_const i).mul
      (measurable_coord_comp measurable_id measurable_const j)).aestronglyMeasurable

omit [IsProbabilityMeasure μ] in
theorem driftCorrelation_eq (i j : Fin 2) (z : Plane) :
    driftCorrelation μ i j z = ∫ y in unitCell, pairMean μ i j y (y + z) := by
  simp only [driftCorrelation, pairMean_def]

theorem abs_driftCorrelation_le (i j : Fin 2) (z : Plane) : |driftCorrelation μ i j z| ≤ 1 := by
  rw [driftCorrelation_eq, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (.of_forall fun y =>
    abs_pairMean_le i j y (y + z))).trans (by simp)

theorem measurable_driftCorrelation (i j : Fin 2) : Measurable (driftCorrelation μ i j) := by
  have h : Measurable fun q : Plane × Plane => pairMean μ i j q.2 (q.2 + q.1) :=
    measurable_pairMean_comp measurable_snd (measurable_snd.add measurable_fst) i j
  have h1 := (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict unitCell)).measurable
  have h2 : driftCorrelation μ i j = fun z => ∫ y in unitCell, pairMean μ i j y (y + z) :=
    funext (driftCorrelation_eq i j)
  rw [h2]
  exact h1

/-- The integral over a cell of a translate of a function which is periodic almost everywhere. -/
theorem integral_translate_eq {f : Plane → ℝ} {B : ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hper : ∀ k : Fin 2 → ℤ, ∀ᵐ x, f (x + latticePoint k) = f x) (y : Plane) :
    ∫ x in unitCell, f (x - y) = ∫ x in unitCell, f x := by
  set m := ∫ x in unitCell, f x with hm
  have i1 : Integrable f (volume.restrict unitCell) :=
    Integrable.of_bound hf.aestronglyMeasurable B (.of_forall hB)
  have i2 : Integrable (fun x => f (x - y)) (volume.restrict unitCell) :=
    Integrable.of_bound (hf.comp (measurable_sub_const y)).aestronglyMeasurable B
      (.of_forall fun x => hB _)
  have h := integral_translate (f := fun x => f x - m) (B := B + |m|) (hf.sub_const m)
    (fun x => (abs_sub _ _).trans (by linarith [hB x]))
    (fun k => (hper k).mono fun x hx => by simp only [hx])
    (by rw [integral_sub i1 (integrable_const _)]; simp [hm]) y
  rw [integral_sub i2 (integrable_const _)] at h
  simpa [sub_eq_zero] using h

/-- The mean of `b(x-w) ⊗ b(x-w-z)` over the drift and the cell is `S(-z)`. -/
theorem integral_pair (hμ : IsDriftLaw μ Q) (i j : Fin 2) (w z : Plane) :
    Integrable (fun p : Drift × Plane => p.1 (p.2 - w) i * p.1 (p.2 - w - z) j)
      (μ.prod (volume.restrict unitCell)) ∧
    ∫ p : Drift × Plane, p.1 (p.2 - w) i * p.1 (p.2 - w - z) j
      ∂(μ.prod (volume.restrict unitCell)) = driftCorrelation μ i j (-z) := by
  have g1 : Measurable fun p : Drift × Plane => p.2 - w := measurable_snd.sub_const w
  have g2 : Measurable fun p : Drift × Plane => p.2 - w - z := g1.sub_const z
  have m1 : Measurable fun p : Drift × Plane => p.1 (p.2 - w) i * p.1 (p.2 - w - z) j :=
    (measurable_coord_comp measurable_fst g1 i).mul (measurable_coord_comp measurable_fst g2 j)
  have hi : Integrable (fun p : Drift × Plane => p.1 (p.2 - w) i * p.1 (p.2 - w - z) j)
      (μ.prod (volume.restrict unitCell)) :=
    Integrable.of_bound m1.aestronglyMeasurable 1
      (.of_forall fun p => abs_drift_mul_le p.1 (p.2 - w) (p.2 - w - z) i j)
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi, driftCorrelation_eq]
  have m2 : Measurable fun x : Plane => pairMean μ i j x (x + -z) :=
    measurable_pairMean_comp measurable_id (measurable_id.add_const (-z)) i j
  have h := integral_translate_eq (f := fun x => pairMean μ i j x (x + -z)) (B := 1) m2
    (fun x => abs_pairMean_le i j _ _) (pairMean_periodic hμ i j (-z)) w
  rw [← h]
  simp only [pairMean_def, sub_eq_add_neg]

end PlanarDrift.SecondOrder
