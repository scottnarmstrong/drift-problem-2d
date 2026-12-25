module

public import PlanarDrift.Proofs.Excess.Contraction.Tools
public import PlanarDrift.Statements.Excess.Contraction
public import PlanarDrift.Statements.Elliptic.Norms
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Bounds of gradients by second derivatives, and the pairing of a field of order `-1/10` with
`f ∇ϑ` for a cutoff function `ϑ` and a function `f` of order `9/10`, §12.2. Used for
`Excess.HarmonicReplacement` and `Excess.CellPairs`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Contraction

variable {z : Plane} {l t A : ℝ} {θ : Plane → ℝ}

/-- The gradient is Lipschitz continuous in a convex open set, by the second derivatives. -/
lemma norm_gradient_sub_le {f : Plane → ℝ} {s : Set Plane} (hs : IsOpen s) (hcv : Convex ℝ s)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) {B : ℝ} (hB : ∀ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B)
    {x y : Plane} (hx : x ∈ s) (hy : y ∈ s) : ‖∇ f x - ∇ f y‖ ≤ B * ‖x - y‖ := by
  rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
  refine hcv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun w hw => ?_) (fun w hw => ?_) hy hx
  · have h : ContDiffOn ℝ 1 (fderiv ℝ f) s := hf.fderiv_of_isOpen hs (by norm_cast)
    exact (h.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hw)
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hB w hw

lemma cancel_side (hl : 0 < l) {a : ℝ≥0∞} {b : ℝ}
    (h : ENNReal.ofReal l * a ≤ ENNReal.ofReal (b * l)) : a ≤ ENNReal.ofReal b := by
  rw [mul_comm b, ENNReal.ofReal_mul hl.le] at h
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hl) ENNReal.ofReal_ne_top).1 h

namespace Cutoff

lemma const_nonneg (hl : 0 < l) (ht : 0 < t) (h : IsCellCutoff z l t A θ) : 0 ≤ A := by
  have := (norm_nonneg _).trans (h.bound_one z)
  rwa [le_div_iff₀ (by positivity), zero_mul] at this

lemma gradient_le (h : IsCellCutoff z l t A θ) (x : Plane) : ‖∇ θ x‖ ≤ A / (t * l) := by
  rw [Basic.norm_gradient_eq_iteratedFDeriv]; exact h.bound_one x

lemma sub_le (h : IsCellCutoff z l t A θ) (x y : Plane) :
    |θ x - θ y| ≤ A / (t * l) * ‖x - y‖ := by
  rw [← Real.norm_eq_abs]
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun w _ => h.isTest.differentiable w) (fun w _ => ?_) (mem_univ y) (mem_univ x)
  rw [← norm_iteratedFDeriv_one]; exact h.bound_one w

lemma memLp_smul (h : IsCellCutoff z l t A θ) {f : Plane → ℝ} {μ : Measure Plane}
    (hf : MemLp f 2 μ) : MemLp (fun x => f x • ∇ θ x) 2 μ :=
  hf.of_le_mul (c := A / (t * l))
    (hf.aestronglyMeasurable.smul h.isTest.continuous_gradient.aestronglyMeasurable)
    (.of_forall fun x => by
      rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (gradient_le h x) (norm_nonneg _))

/-- The multiplication by `∇ϑ`, as in `TK.Product`, with its norm for the exponent one. -/
lemma holder (hl : 0 < l) (ht : t ∈ Ioc (0 : ℝ) 1) (h : IsCellCutoff z l t A θ) :
    holderNorm 1 z l (fun x => ContinuousLinearMap.toSpanSingleton ℝ (∇ θ x)) ≤
      ENNReal.ofReal (2 * A / (t ^ 2 * l)) := by
  have hA := const_nonneg hl ht.1 h
  have ht0 := ht.1
  have e : 2 * A / (t ^ 2 * l) = A / (t ^ 2 * l) + l * (A / (t * l) ^ 2) := by
    field_simp; ring
  rw [e, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hl.le, holderNorm]
  refine add_le_add (iSup₂_le fun x _ => ?_) ?_
  · rw [← ofReal_norm, ContinuousLinearMap.norm_toSpanSingleton]
    refine ENNReal.ofReal_le_ofReal ((gradient_le h x).trans ?_)
    refine div_le_div_of_nonneg_left hA (by positivity) ?_
    nlinarith [mul_nonneg (mul_nonneg ht0.le (sub_nonneg.2 ht.2)) hl.le]
  · rw [Real.rpow_one]
    refine mul_le_mul_right (iSup₂_le fun x _ => iSup₂_le fun y _ => ?_) _
    refine ENNReal.div_le_of_le_mul ?_
    have e2 : ContinuousLinearMap.toSpanSingleton ℝ (∇ θ x) -
        ContinuousLinearMap.toSpanSingleton ℝ (∇ θ y) =
        ContinuousLinearMap.toSpanSingleton ℝ (∇ θ x - ∇ θ y) := by ext; simp
    rw [e2, ENNReal.rpow_one, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ContinuousLinearMap.norm_toSpanSingleton]
    exact ENNReal.ofReal_le_ofReal (norm_gradient_sub_le isOpen_univ convex_univ
      h.isTest.contDiff.contDiffOn (fun w _ => h.bound_two w) (mem_univ x) (mem_univ y))

/-- `|⨍ g · f∇ϑ| ≤ C A t⁻² ‖f‖ ‖g‖` for `f` of order `9/10` and `g` of order `-1/10`. -/
theorem exists_pairing (hF : TK.FunToPos.Stmt) (hPr : TK.Product.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l t A : ℝ) (θ : Plane → ℝ), 0 < l → t ∈ Ioc (0 : ℝ) 1 →
      IsCellCutoff z l t A θ → ∀ (f : Plane → ℝ) (p g : Plane → Plane) (a b : ℝ),
      IsH1 (openSquare z l) f p → 0 ≤ a → 0 ≤ b →
      funNorm (1 / 10) z l f p ≤ ENNReal.ofReal (a * l) →
      negNorm (1 / 10) z l g ≤ ENNReal.ofReal b →
      |⨍ x in openSquare z l, ⟪g x, f x • ∇ θ x⟫| ≤ C * A * a * b / t ^ 2 := by
  obtain ⟨C₁, h₁, H₁⟩ := hF (1 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨C₂, h₂, H₂⟩ := hPr (1 / 10) 1 (by norm_num) (by norm_num) (by norm_num) le_rfl
  refine ⟨C₂ * 2 * C₁, by positivity, fun z l t A θ hl ht h f p g a b hf ha hb hfn hg => ?_⟩
  have hA := const_nonneg hl ht.1 h
  have ht0 := ht.1
  have hp : posNorm (1 / 10) z l (fun x => f x • ∇ θ x) ≤
      ENNReal.ofReal (C₂ * (2 * A / (t ^ 2 * l)) * (C₁ * (a * l))) := by
    have h3 := (H₂ ℝ Plane z l _ hl _ (holder hl ht h) f).1
    simp only [ContinuousLinearMap.toSpanSingleton_apply] at h3
    refine h3.trans ?_
    rw [ENNReal.ofReal_mul (p := C₂ * (2 * A / (t ^ 2 * l))) (by positivity),
      ENNReal.ofReal_mul h₁.le]
    gcongr
    exact ((H₁ z l hl f p hf).1).trans (by gcongr)
  have key : ∀ c : ℝ, ‖c‖ₑ = 1 → c * ⨍ x in openSquare z l, ⟪g x, f x • ∇ θ x⟫ ≤
      C₂ * 2 * C₁ * A * a * b / t ^ 2 := fun c hc => by
    have h4 : posNorm (1 / 10) z l (fun x => c • f x • ∇ θ x) ≤
        ENNReal.ofReal (C₂ * (2 * A / (t ^ 2 * l)) * (C₁ * (a * l))) := by
      rw [Norms.posNorm_const_smul, hc, one_mul]; exact hp
    have h5 := (Norms.pairing_le (G := g) hl (1 / 10) (h4.trans_lt ENNReal.ofReal_lt_top).ne).trans
      (mul_le_mul' hg h4)
    rw [← ENNReal.ofReal_mul hb, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    simp only [real_inner_smul_right _ _ c] at h5
    rw [average_mul] at h5
    refine h5.trans (le_of_eq ?_)
    field_simp
  refine abs_le.2 ⟨?_, ?_⟩
  · have := key (-1) (by simp)
    linarith
  · simpa using key 1 (by simp)

end Cutoff

end PlanarDrift.Contraction
