module

public import PlanarDrift.Statements.Good.Squares
public import PlanarDrift.Proofs.Elliptic.Norms.Product
public import PlanarDrift.Proofs.Elliptic.Norms.Source

/-! Target `Good.ResidualNorms`, (8.3), §8.1: the terms with the residual in dual
norms, from `TK.Product` with `1/8 > 1/10` and `TK.SourceBounds`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace GoodSquares

variable {z : Plane} {l M : ℝ} {e : Plane → Plane}

/-- A field with a finite Hölder norm is measurable in the square, and bounded. -/
lemma holder_field (hl : 0 < l) (hM : 0 ≤ M)
    (he : holderNorm (1 / 8) z l e ≤ ENNReal.ofReal M) :
    AEStronglyMeasurable e (volume.restrict (openSquare z l)) ∧
      ∀ᵐ x ∂volume.restrict (openSquare z l), ‖e x‖ ≤ M := by
  obtain ⟨h1, h2⟩ := Norms.holderNorm_bounds hl hM he
  have hm := (Norms.isOpen_openSquare z l).measurableSet
  exact ⟨(NormsPf.continuousOn_of_holder (by norm_num) h2).aestronglyMeasurable hm,
    ae_restrict_of_forall_mem hm h1⟩

lemma memLp_smul_field (hl : 0 < l) (hM : 0 ≤ M)
    (he : holderNorm (1 / 8) z l e ≤ ENNReal.ofReal M) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    MemLp (fun x => f x • e x) 2 (volume.restrict (openSquare z l)) := by
  obtain ⟨hm, hb⟩ := holder_field hl hM he
  refine hf.of_le_mul (c := M) (hf.aestronglyMeasurable.smul hm) (hb.mono fun x hx => ?_)
  rw [norm_smul, mul_comm]
  gcongr

lemma memLp_inner_field (hl : 0 < l) (hM : 0 ≤ M)
    (he : holderNorm (1 / 8) z l e ≤ ENNReal.ofReal M) {F : Plane → Plane}
    (hF : MemLp F 2 (volume.restrict (openSquare z l))) :
    MemLp (fun x => ⟪e x, F x⟫) 2 (volume.restrict (openSquare z l)) := by
  obtain ⟨hm, hb⟩ := holder_field hl hM he
  refine hF.of_le_mul (c := M) (hm.inner hF.aestronglyMeasurable) (hb.mono fun x hx => ?_)
  exact (norm_inner_le_norm _ _).trans (by gcongr)

/-- The Hölder norm does not change under a linear isometry. -/
lemma holderNorm_isometry {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {α : ℝ} {f : Plane → E} {g : Plane → F} (h : ∀ x, ‖g x‖ = ‖f x‖)
    (h' : ∀ x y, ‖g x - g y‖ = ‖f x - f y‖) : holderNorm α z l g = holderNorm α z l f := by
  simp only [holderNorm, ← ofReal_norm, h, h']

lemma source_zero (z : Plane) (l : ℝ) (h : Plane → ℝ) :
    source z l 0 h = fun φ _ => ∫ x in openSquare z l, h x * φ x := by
  funext φ r
  simp [source]

end GoodSquares

open GoodSquares

/-- (8.3), §8.1. -/
theorem Good.ResidualNorms.proof : Good.ResidualNorms.Stmt := by
  obtain ⟨C₁, hC₁, h1⟩ := TK.Product.proof (1 / 10) (1 / 8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, h2⟩ := TK.SourceBounds.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C₁ + C₂ * C₁, by positivity, fun e z l M hl hM he => ⟨fun f hf => ?_, fun F hF => ?_⟩⟩
  · have hA : holderNorm (1 / 8) z l (fun x => ContinuousLinearMap.toSpanSingleton ℝ (e x)) ≤
        ENNReal.ofReal M := by
      refine (holderNorm_isometry (fun x => ?_) fun x y => ?_).trans_le he
      · exact ContinuousLinearMap.norm_toSpanSingleton _
      · rw [← ContinuousLinearMap.norm_toSpanSingleton (𝕜 := ℝ) (e x - e y)]
        congr 1
        ext
        simp
    have h3 := (h1 ℝ Plane z l M hl _ hA f).1
    simp only [ContinuousLinearMap.toSpanSingleton_apply] at h3
    refine ((h2 z l hl).1 _ (memLp_smul_field hl hM he hf)).trans ?_
    refine (mul_le_mul' le_rfl h3).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hl.le]
    have : l * (C₁ * M) ≤ (C₁ + C₂ * C₁) * (l * M) := by
      nlinarith [mul_nonneg (mul_pos hC₂ hC₁).le (mul_nonneg hl.le hM)]
    gcongr
  · have hA : holderNorm (1 / 8) z l (fun x => innerSL ℝ (e x)) ≤ ENNReal.ofReal M := by
      refine (holderNorm_isometry (fun x => ?_) fun x y => ?_).trans_le he
      · exact innerSL_apply_norm _ _
      · rw [← map_sub]
        exact innerSL_apply_norm _ _
    have h3 := (h1 Plane ℝ z l M hl _ hA F).2
    simp only [innerSL_apply_apply] at h3
    have h4 := (h2 z l hl).2 _ (memLp_inner_field hl hM he hF)
    rw [source_zero]
    refine h4.trans ((mul_le_mul' le_rfl h3).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have : C₂ * l ^ 2 * (C₁ * M) ≤ (C₁ + C₂ * C₁) * (l * M) * l := by
      nlinarith [mul_nonneg (mul_nonneg hC₁.le (mul_nonneg hl.le hM)) hl.le]
    gcongr

end PlanarDrift
