module

public import PlanarDrift.Statements.Bg.FracNorms
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! Target `Bg.DivergenceMean`, node `b.divergence.square` (§12.3): the averages of `∇·e` and
`curl e` over a square from the oscillation of `e` on the boundary. The divergence theorem of
Mathlib in the coordinates `(x₁, x₂) ∈ ℝ × ℝ`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace FracNorms

/-- The coordinates of the plane, as a linear map from `ℝ × ℝ`. -/
private noncomputable def coord : ℝ × ℝ →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

private lemma coord_zero (p : ℝ × ℝ) : coord p 0 = p.1 := by simp [coord]

private lemma coord_one (p : ℝ × ℝ) : coord p 1 = p.2 := by simp [coord]

private lemma coord_eq : ⇑coord = ⇑(MeasurableEquiv.finTwoArrow.symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) := by
  funext p
  ext i
  fin_cases i
  · exact coord_zero p
  · exact coord_one p

private lemma measurePreserving_coord : MeasurePreserving coord volume volume := by
  rw [coord_eq]
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma measurableEmbedding_coord : MeasurableEmbedding coord := by
  rw [coord_eq]
  exact MeasurableEquiv.measurableEmbedding _

private lemma preimage_coord (z : Plane) (l : ℝ) : coord ⁻¹' openSquare z l =
    Ioo (z 0 - l / 2) (z 0 + l / 2) ×ˢ Ioo (z 1 - l / 2) (z 1 + l / 2) := by
  ext p
  simp only [openSquare, mem_preimage, mem_ofPred_eq, Fin.forall_fin_two, coord_zero, coord_one,
    abs_lt, mem_prod, mem_Ioo]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma volume_real_square {z : Plane} {l : ℝ} (hl : 0 < l) :
    volume.real (openSquare z l) = l ^ 2 := by
  rw [measureReal_def, ← measurePreserving_coord.measure_preimage_emb measurableEmbedding_coord,
    preimage_coord, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by nlinarith)]
  ring

/-- A point of the closed square is in the closure of the open square. -/
lemma mem_closure_openSquare {z x : Plane} {l : ℝ} (hl : 0 < l) (h : ∀ i, |x i - z i| ≤ l / 2) :
    x ∈ closure (openSquare z l) := by
  have hc : Continuous fun t : ℝ => z + t • (x - z) := by fun_prop
  have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one
  have h2 := map_mem_closure (t := openSquare z l) hc h1 fun t ht i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, add_sub_cancel_left,
      abs_mul, abs_of_pos ht.1]
    calc t * |x i - z i| ≤ t * (l / 2) := by have := ht.1.le; gcongr; exact h i
      _ < l / 2 := by nlinarith [ht.2]
  simpa using h2

lemma mem_frontier_openSquare {z x : Plane} {l : ℝ} (hl : 0 < l) (h : ∀ i, |x i - z i| ≤ l / 2)
    (h' : ∃ i, |x i - z i| = l / 2) : x ∈ frontier (openSquare z l) := by
  rw [(Norms.isOpen_openSquare z l).frontier_eq]
  obtain ⟨i, hi⟩ := h'
  exact ⟨mem_closure_openSquare hl h, fun hx => (hx i).ne hi⟩

/-- The divergence theorem in a square, with a bound for the field on the boundary. -/
lemma abs_average_divergence_le {f g : Plane → ℝ} {z : Plane} {l M : ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hl : 0 < l) (hfM : ∀ x ∈ frontier (openSquare z l), |f x| ≤ M)
    (hgM : ∀ x ∈ frontier (openSquare z l), |g x| ≤ M) :
    |⨍ x in openSquare z l, (fderiv ℝ f x (EuclideanSpace.single 0 1) +
      fderiv ℝ g x (EuclideanSpace.single 1 1))| ≤ 4 * M / l := by
  set D : Plane → ℝ := fun x => fderiv ℝ f x (EuclideanSpace.single 0 1) +
    fderiv ℝ g x (EuclideanSpace.single 1 1) with hD
  have hDc : Continuous D :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  set a₁ := z 0 - l / 2 with ha1
  set b₁ := z 0 + l / 2 with hb1
  set a₂ := z 1 - l / 2 with ha2
  set b₂ := z 1 + l / 2 with hb2
  have h1 : a₁ ≤ b₁ := by linarith
  have h2 : a₂ ≤ b₂ := by linarith
  have hint : IntegrableOn (fun p => D (coord p)) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    (hDc.comp coord.continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have e10 : coord (1, 0) = EuclideanSpace.single 0 1 := by simp [coord]
  have e01 : coord (0, 1) = EuclideanSpace.single 1 1 := by simp [coord]
  have hI : ∫ x in openSquare z l, D x = ∫ x in a₁..b₁, ∫ y in a₂..b₂, D (coord (x, y)) := by
    rw [← measurePreserving_coord.setIntegral_preimage_emb measurableEmbedding_coord,
      preimage_coord, Measure.volume_eq_prod, setIntegral_prod]
    · rw [intervalIntegral.integral_of_le h1, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [intervalIntegral.integral_of_le h2, integral_Ioc_eq_integral_Ioo]
    · exact hint.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hdiv := integral2_divergence_prod_of_hasFDerivAt (fun p => f (coord p))
    (fun p => g (coord p)) (fun p => (fderiv ℝ f (coord p)).comp coord)
    (fun p => (fderiv ℝ g (coord p)).comp coord) a₁ a₂ b₁ b₂
    (hf.continuous.comp coord.continuous).continuousOn
    (hg.continuous.comp coord.continuous).continuousOn
    (fun p _ => ((hf.differentiable one_ne_zero _).hasFDerivAt).comp p coord.hasFDerivAt)
    (fun p _ => ((hg.differentiable one_ne_zero _).hasFDerivAt).comp p coord.hasFDerivAt)
    (by simpa only [ContinuousLinearMap.comp_apply, e10, e01, uIcc_of_le h1, uIcc_of_le h2]
      using hint)
  simp only [ContinuousLinearMap.comp_apply, e10, e01] at hdiv
  have hb : ∀ p : ℝ × ℝ, p.1 ∈ Icc a₁ b₁ → p.2 ∈ Icc a₂ b₂ →
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → coord p ∈ frontier (openSquare z l) := by
    intro p hp1 hp2 h
    refine mem_frontier_openSquare hl ?_ ?_
    · rw [Fin.forall_fin_two, coord_zero, coord_one, abs_le, abs_le]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hp1.1, hp1.2, hp2.1, hp2.2]
    · rw [Fin.exists_fin_two, coord_zero, coord_one]
      rcases h with h | h | h | h
      · left; rw [h, ha1, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hl)]
      · left; rw [h, hb1, add_sub_cancel_left, abs_of_pos (half_pos hl)]
      · right; rw [h, ha2, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hl)]
      · right; rw [h, hb2, add_sub_cancel_left, abs_of_pos (half_pos hl)]
  have b1 : |∫ x in a₁..b₁, g (coord (x, b₂))| ≤ M * |b₁ - a₁| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le h1] at hx
    exact hgM _ (hb (x, b₂) (Ioc_subset_Icc_self hx) (right_mem_Icc.2 h2) (by simp))
  have b2 : |∫ x in a₁..b₁, g (coord (x, a₂))| ≤ M * |b₁ - a₁| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le h1] at hx
    exact hgM _ (hb (x, a₂) (Ioc_subset_Icc_self hx) (left_mem_Icc.2 h2) (by simp))
  have b3 : |∫ y in a₂..b₂, f (coord (b₁, y))| ≤ M * |b₂ - a₂| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le h2] at hy
    exact hfM _ (hb (b₁, y) (right_mem_Icc.2 h1) (Ioc_subset_Icc_self hy) (by simp))
  have b4 : |∫ y in a₂..b₂, f (coord (a₁, y))| ≤ M * |b₂ - a₂| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le h2] at hy
    exact hfM _ (hb (a₁, y) (left_mem_Icc.2 h1) (Ioc_subset_Icc_self hy) (by simp))
  rw [show b₁ - a₁ = l by rw [ha1, hb1]; ring, abs_of_pos hl] at b1 b2
  rw [show b₂ - a₂ = l by rw [ha2, hb2]; ring, abs_of_pos hl] at b3 b4
  have h4 : |∫ x in openSquare z l, D x| ≤ 4 * M * l := by
    rw [hI, hdiv]
    rw [abs_le] at *
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  rw [setAverage_eq, volume_real_square hl, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
  calc (l ^ 2)⁻¹ * |∫ x in openSquare z l, D x| ≤ (l ^ 2)⁻¹ * (4 * M * l) := by gcongr
    _ = _ := by field_simp

end FracNorms

open FracNorms in
/-- `b.divergence.square`, the averages. -/
theorem Bg.DivergenceMean.proof : Bg.DivergenceMean.Stmt := by
  intro e z a l M he hl hM
  have hc : ∀ i : Fin 2, ContDiff ℝ 1 fun x => e x i - a i := fun i =>
    ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp he).sub contDiff_const
  have hd : ∀ (i : Fin 2) (x v : Plane),
      fderiv ℝ (fun x => e x i - a i) x v = fderiv ℝ e x v i := by
    intro i x v
    have h := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp x
      (he.differentiable one_ne_zero x).hasFDerivAt
    have h' := (h.sub_const (a i)).fderiv
    change fderiv ℝ (fun x => e x i - a i) x = _ at h'
    rw [h']
    rfl
  have hb : ∀ i : Fin 2, ∀ x ∈ frontier (openSquare z l), |e x i - a i| ≤ M := fun i x hx =>
    (PiLp.norm_apply_le (e x - a) i).trans (hM x hx)
  constructor
  · have h := abs_average_divergence_le (hc 0) (hc 1) hl (hb 0) (hb 1)
    simp only [hd] at h
    exact h
  · have h := abs_average_divergence_le (hc 1) (hc 0).neg hl (hb 1) fun x hx => by
      rw [abs_neg]; exact hb 0 x hx
    simp only [fderiv_fun_neg, neg_apply, hd, ← sub_eq_add_neg] at h
    exact h

end PlanarDrift
