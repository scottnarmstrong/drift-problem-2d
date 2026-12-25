module

public import PlanarDrift.Proofs.Elliptic.NormsGrid.StepCutoff
public import PlanarDrift.Proofs.Elliptic.NormsApi
public import PlanarDrift.Proofs.Bg.Spaces.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Fields and their components, and the test field which replaces a field that is constant on the
cells of one generation (`TK.StepCutoff` for the components). For `TK.NormsDual` and
`TK.Interpolation`, §6.3, §6.3. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.NormsPf

open NormsGrid

variable {z : Plane} {l : ℝ} {i : ℕ}

lemma norm_le_components (v : Plane) : ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (norm_nonneg (v 0)) (norm_nonneg (v 1))]

lemma avgNorm_le_components {f : Plane → Plane}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    avgNorm 2 z l f ≤ avgNorm 2 z l (fun x => f x 0) + avgNorm 2 z l (fun x => f x 1) := by
  have hm : ∀ d, AEStronglyMeasurable (fun x => f x d) (squareMeasure z l) := fun d =>
    aesm_squareMeasure (hf.eval_piLp d).aestronglyMeasurable
  refine (eLpNorm_mono (g := fun x => ‖f x 0‖ + ‖f x 1‖)
    (aesm_squareMeasure hf.aestronglyMeasurable) fun x => ?_).trans ?_
  · rw [Real.norm_of_nonneg (by positivity)]
    exact norm_le_components _
  · refine (avgNorm_add_le (fun x => ‖f x 0‖) (fun x => ‖f x 1‖)).trans_eq ?_
    rw [avgNorm, avgNorm, eLpNorm_norm _ (hm 0), eLpNorm_norm _ (hm 1)]
    rfl

lemma avgNorm_component_le {f : Plane → Plane}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) (d : Fin 2) :
    avgNorm 2 z l (fun x => f x d) ≤ avgNorm 2 z l f :=
  eLpNorm_mono (aesm_squareMeasure (hf.eval_piLp d).aestronglyMeasurable) fun x =>
    PiLp.norm_apply_le (f x) d

lemma cellMean_component (hl : 0 < l) (i : ℕ) {f : Plane → Plane}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) (d : Fin 2) (x : Plane) :
    cellMean z l i f x d = cellMean z l i (fun y => f y d) x := by
  by_cases hx : ∃ k, x ∈ cell z l i k
  · obtain ⟨k, hk⟩ := hx
    rw [cellMean_of_mem hl f hk, cellMean_of_mem hl (fun y => f y d) hk, cell,
      Norms.setAverage_eq_integral, Norms.setAverage_eq_integral]
    have hs := side_pos hl i
    have := Norms.isProbabilityMeasure_squareMeasure (z := subCentre z l (3 ^ i) k) hs
    have h2 : MemLp f 2 (squareMeasure (subCentre z l (3 ^ i) k) (l / 3 ^ i)) :=
      (Norms.memLp_squareMeasure_iff hs).2 (hf.mono_measure
        (Measure.restrict_mono (cell_subset hl k) le_rfl))
    exact eval_integral_piLp (fun d => (h2.eval_piLp d).integrable (by norm_num)) d
  · have h0 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Plane → E),
        cellMean z l i g x = 0 := fun g =>
      Finset.sum_eq_zero fun k _ => indicator_of_notMem (fun h => hx ⟨k, h⟩) _
    rw [h0, h0]; rfl

lemma avgNorm_sub_cellMean_le_components (hl : 0 < l) (i : ℕ) {f : Plane → Plane}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    avgNorm 2 z l (fun x => f x - cellMean z l i f x) ≤
      avgNorm 2 z l (fun x => f x 0 - cellMean z l i (fun y => f y 0) x) +
        avgNorm 2 z l (fun x => f x 1 - cellMean z l i (fun y => f y 1) x) := by
  have h := avgNorm_le_components (f := fun x => f x - cellMean z l i f x)
    (hf.sub (memLp_cellMean z l i f 2 _))
  simpa only [PiLp.sub_apply, cellMean_component hl i hf] using h

/-- The averages of a step field on the cells of its own generation. -/
lemma cellMean_eq_of_isStep (hl : 0 < l) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Plane → E} (h : IsStep z l i H) {j : ℕ} (hij : i ≤ j) :
    cellMean z l j H =ᵐ[volume.restrict (openSquare z l)] H := by
  filter_upwards [ae_mem_iUnion_cells (z := z) hl j] with x hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  obtain ⟨a, ha⟩ := h.mono hl hij k
  have hs := side_pos hl j
  have := Norms.isProbabilityMeasure_squareMeasure (z := subCentre z l (3 ^ j) k) hs
  rw [cellMean_of_mem hl H hk, ha x hk, setAverage_congr_fun (measurableSet_cell k)
    (.of_forall fun y hy => ha y hy), cell, Norms.setAverage_eq_integral, integral_const,
    probReal_univ, one_smul]

/-- A field with test functions as components. -/
@[expose] noncomputable def field (φ₀ φ₁ : Plane → ℝ) (x : Plane) : Plane := !₂[φ₀ x, φ₁ x]

lemma field_zero (φ₀ φ₁ : Plane → ℝ) (x : Plane) : field φ₀ φ₁ x 0 = φ₀ x := rfl

lemma field_one (φ₀ φ₁ : Plane → ℝ) (x : Plane) : field φ₀ φ₁ x 1 = φ₁ x := rfl

lemma memLp_field {φ₀ φ₁ : Plane → ℝ} (h0 : IsTest (openSquare z l) φ₀)
    (h1 : IsTest (openSquare z l) φ₁) :
    MemLp (field φ₀ φ₁) 2 (volume.restrict (openSquare z l)) := by
  refine MemLp.of_eval_piLp fun d => ?_
  fin_cases d
  · exact h0.memLp 2 _
  · exact h1.memLp 2 _

/-- The cut-off of a field which is constant on the cells of generation `n`. -/
lemma exists_cutoff : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (n : ℕ) (t : ℝ), 0 < t →
    t ≤ 1 → ∀ D : Plane → Plane, IsStep z l n D → ∃ φ₀ φ₁ : Plane → ℝ,
      IsTest (openSquare z l) φ₀ ∧ IsTest (openSquare z l) φ₁ ∧
      avgNorm 2 z l (fun x => D x - field φ₀ φ₁ x) ≤
        ENNReal.ofReal (C * √t) * avgNorm 2 z l D ∧
      avgNorm 2 z l (∇ φ₀) + avgNorm 2 z l (∇ φ₁) ≤
        ENNReal.ofReal (C / (√t * l) * 3 ^ n) * avgNorm 2 z l D := by
  obtain ⟨C, hC, h⟩ := TK.StepCutoff.proof
  refine ⟨2 * C, by positivity, fun z l hl n t ht ht1 D hD => ?_⟩
  have hDm := hD.memLp hl
  obtain ⟨φ₀, h0, a0, b0⟩ := h z l hl n t ht ht1 (fun x => D x 0) (hDm.eval_piLp 0)
  obtain ⟨φ₁, h1, a1, b1⟩ := h z l hl n t ht ht1 (fun x => D x 1) (hDm.eval_piLp 1)
  have hc : ∀ d : Fin 2, cellMean z l n (fun x => D x d) =ᵐ[volume.restrict (openSquare z l)]
      fun x => D x d := fun d => by
    filter_upwards [cellMean_eq_of_isStep hl hD le_rfl] with x hx
    rw [← cellMean_component hl n hDm, hx]
  rw [Norms.avgNorm_congr (g := fun x => D x 0 - φ₀ x)
    ((hc 0).mono fun x hx => by simp only [hx])] at a0
  rw [Norms.avgNorm_congr (g := fun x => D x 1 - φ₁ x)
    ((hc 1).mono fun x hx => by simp only [hx])] at a1
  have e : ∀ a : ℝ, ENNReal.ofReal a * avgNorm 2 z l D + ENNReal.ofReal a * avgNorm 2 z l D =
      ENNReal.ofReal (2 * a) * avgNorm 2 z l D := fun a => by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
  refine ⟨φ₀, φ₁, h0, h1, ?_, ?_⟩
  · refine (avgNorm_le_components (hDm.sub (memLp_field h0 h1))).trans ?_
    refine (add_le_add (a0.trans (mul_le_mul' le_rfl (avgNorm_component_le hDm 0)))
      (a1.trans (mul_le_mul' le_rfl (avgNorm_component_le hDm 1)))).trans_eq ?_
    rw [e, mul_assoc]
  · refine (add_le_add (b0.trans (mul_le_mul' le_rfl (avgNorm_component_le hDm 0)))
      (b1.trans (mul_le_mul' le_rfl (avgNorm_component_le hDm 1)))).trans_eq ?_
    rw [e]
    congr 2
    ring

/-- `∫ p · Φ = - ∫ f ∇·Φ` for `f ∈ H¹` with the gradient `p` and a test field `Φ`. -/
lemma integral_inner_field {f : Plane → ℝ} {p : Plane → Plane} (hf : IsH1 (openSquare z l) f p)
    {φ₀ φ₁ : Plane → ℝ} (h0 : IsTest (openSquare z l) φ₀) (h1 : IsTest (openSquare z l) φ₁) :
    ∫ x in openSquare z l, ⟪p x, field φ₀ φ₁ x⟫ =
      -∫ x in openSquare z l, f x * (∇ φ₀ x 0 + ∇ φ₁ x 1) := by
  have e0 := hf.weakGrad φ₀ h0 0
  have e1 := hf.weakGrad φ₁ h1 1
  simp only [← Spaces.gradient_apply] at e0 e1
  have i0 : Integrable (fun x => f x * ∇ φ₀ x 0) (volume.restrict (openSquare z l)) :=
    hf.memLp.integrable_mul ((h0.memLp_gradient 2 _).eval_piLp 0)
  have i1 : Integrable (fun x => f x * ∇ φ₁ x 1) (volume.restrict (openSquare z l)) :=
    hf.memLp.integrable_mul ((h1.memLp_gradient 2 _).eval_piLp 1)
  have j0 : Integrable (fun x => p x 0 * φ₀ x) (volume.restrict (openSquare z l)) :=
    (hf.gradMemLp.eval_piLp 0).integrable_mul (h0.memLp 2 _)
  have j1 : Integrable (fun x => p x 1 * φ₁ x) (volume.restrict (openSquare z l)) :=
    (hf.gradMemLp.eval_piLp 1).integrable_mul (h1.memLp 2 _)
  have e : ∀ x, ⟪p x, field φ₀ φ₁ x⟫ = p x 0 * φ₀ x + p x 1 * φ₁ x := fun x => by
    rw [PiLp.inner_apply, Fin.sum_univ_two, field_zero, field_one]
    simp [mul_comm]
  simp only [e, mul_add]
  rw [integral_add j0 j1, integral_add i0 i1, e0, e1]
  ring

lemma memLp_div {φ₀ φ₁ : Plane → ℝ} (h0 : IsTest (openSquare z l) φ₀)
    (h1 : IsTest (openSquare z l) φ₁) :
    MemLp (fun x => ∇ φ₀ x 0 + ∇ φ₁ x 1) 2 (volume.restrict (openSquare z l)) :=
  ((h0.memLp_gradient 2 _).eval_piLp 0).add ((h1.memLp_gradient 2 _).eval_piLp 1)

lemma avgNorm_div_le {φ₀ φ₁ : Plane → ℝ} (h0 : IsTest (openSquare z l) φ₀)
    (h1 : IsTest (openSquare z l) φ₁) :
    avgNorm 2 z l (fun x => ∇ φ₀ x 0 + ∇ φ₁ x 1) ≤
      avgNorm 2 z l (∇ φ₀) + avgNorm 2 z l (∇ φ₁) :=
  (avgNorm_add_le _ _).trans (add_le_add (avgNorm_component_le (h0.memLp_gradient 2 _) 0)
    (avgNorm_component_le (h1.memLp_gradient 2 _) 1))

end PlanarDrift.NormsPf
