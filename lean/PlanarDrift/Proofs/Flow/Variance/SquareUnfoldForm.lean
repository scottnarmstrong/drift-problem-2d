module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! For `Flow.SquareUnfold.Stmt` (§7.10): the covariance of two bounded random vectors for a
bounded bilinear form. It is additive over uniformly convergent series, in the vectors and in the
form, and it does not change under a measure preserving map or if constants are added. The analogue
for functionals is `Proofs/Flow/Unfold/Covariance.lean`. -/

@[expose] public section

open MeasureTheory

namespace PlanarDrift.SquareUnfold

variable {Ω α β E E' : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- `𝔼[F(X, Y)] - F(𝔼[X], 𝔼[Y])`. -/
noncomputable def formCov (μ : Measure Ω) (F : E →L[ℝ] E' →L[ℝ] ℝ) (X : Ω → E) (Y : Ω → E') : ℝ :=
  ∫ ω, F (X ω) (Y ω) ∂μ - F (∫ ω, X ω ∂μ) (∫ ω, Y ω ∂μ)

theorem norm_form_le {F : E →L[ℝ] E' →L[ℝ] ℝ} {u : E} {v : E'} {f x y : ℝ} (hF : ‖F‖ ≤ f)
    (hu : ‖u‖ ≤ x) (hv : ‖v‖ ≤ y) : ‖F u v‖ ≤ f * (x * y) := by
  have h0 : 0 ≤ ‖F‖ := ContinuousLinearMap.opNorm_nonneg F
  have h1 : 0 ≤ x := (norm_nonneg u).trans hu
  calc ‖F u v‖ ≤ ‖F‖ * ‖u‖ * ‖v‖ := F.le_opNorm₂ u v
    _ = ‖F‖ * (‖u‖ * ‖v‖) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul hF (mul_le_mul hu hv (norm_nonneg v) h1) (by positivity) (h0.trans hF)

/-- A bounded form of two absolutely convergent series is the double series. -/
theorem hasSum_form (F : E →L[ℝ] E' →L[ℝ] ℝ) {X : α → E} {Y : β → E'} {x : α → ℝ} {y : β → ℝ}
    {S : E} {T : E'} (bX : ∀ a, ‖X a‖ ≤ x a) (bY : ∀ a, ‖Y a‖ ≤ y a) (sx : Summable x)
    (sy : Summable y) (hS : HasSum X S) (hT : HasSum Y T) :
    HasSum (fun p : α × β => F (X p.1) (Y p.2)) (F S T) := by
  have x0 (a) : 0 ≤ x a := (norm_nonneg _).trans (bX a)
  have y0 (a) : 0 ≤ y a := (norm_nonneg _).trans (bY a)
  have h1 : Summable fun p : α × β => F (X p.1) (Y p.2) := by
    refine Summable.of_norm_bounded ((sx.mul_of_nonneg sy x0 y0).mul_left ‖F‖) fun p =>
      norm_form_le le_rfl (bX _) (bY _)
  have h2 := h1.hasSum.prod_fiberwise fun a => hT.mapL (F (X a))
  have h3 : HasSum (fun a => F (X a) T) (F S T) := hS.mapL (F.flip T)
  rw [← h2.unique h3]
  exact h1.hasSum

variable [IsProbabilityMeasure μ]

theorem norm_integral_le {X : Ω → E} {x : ℝ} (h : ∀ ω, ‖X ω‖ ≤ x) : ‖∫ ω, X ω ∂μ‖ ≤ x := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall h)

theorem hasSum_mean [Countable α] {X : α → Ω → E} {x : α → ℝ} {S : Ω → E}
    (mX : ∀ a, AEStronglyMeasurable (X a) μ) (bX : ∀ a ω, ‖X a ω‖ ≤ x a) (sx : Summable x)
    (hS : ∀ ω, HasSum (fun a => X a ω) (S ω)) :
    HasSum (fun a => ∫ ω, X a ω ∂μ) (∫ ω, S ω ∂μ) :=
  hasSum_integral_of_dominated_convergence (fun a _ => x a) mX
    (fun a => .of_forall (bX a)) (.of_forall fun _ => sx) (integrable_const _) (.of_forall hS)

/-- The covariance of two uniformly convergent series. -/
theorem hasSum_formCov [Countable α] [Countable β] (F : E →L[ℝ] E' →L[ℝ] ℝ) {X : α → Ω → E}
    {Y : β → Ω → E'} {x : α → ℝ} {y : β → ℝ} {S : Ω → E} {T : Ω → E'}
    (mX : ∀ a, AEStronglyMeasurable (X a) μ) (mY : ∀ a, AEStronglyMeasurable (Y a) μ)
    (bX : ∀ a ω, ‖X a ω‖ ≤ x a) (bY : ∀ a ω, ‖Y a ω‖ ≤ y a) (sx : Summable x) (sy : Summable y)
    (hS : ∀ ω, HasSum (fun a => X a ω) (S ω)) (hT : ∀ ω, HasSum (fun a => Y a ω) (T ω)) :
    HasSum (fun p : α × β => formCov μ F (X p.1) (Y p.2)) (formCov μ F S T) := by
  have hω : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have x0 (a) : 0 ≤ x a := (norm_nonneg _).trans (bX a hω.some)
  have y0 (a) : 0 ≤ y a := (norm_nonneg _).trans (bY a hω.some)
  have i1 := hasSum_mean mX bX sx hS
  have i2 := hasSum_mean mY bY sy hT
  have sxy := (sx.mul_of_nonneg sy x0 y0).mul_left ‖F‖
  have m3 (p : α × β) : AEStronglyMeasurable (fun ω => F (X p.1 ω) (Y p.2 ω)) μ :=
    F.aestronglyMeasurable_comp₂ (mX p.1) (mY p.2)
  have b3 (p : α × β) (ω) : ‖F (X p.1 ω) (Y p.2 ω)‖ ≤ ‖F‖ * (x p.1 * y p.2) :=
    norm_form_le le_rfl (bX p.1 ω) (bY p.2 ω)
  have h3 (ω : Ω) : HasSum (fun p : α × β => F (X p.1 ω) (Y p.2 ω)) (F (S ω) (T ω)) :=
    hasSum_form (X := fun a => X a ω) (Y := fun a => Y a ω) F (fun a => bX a ω)
      (fun a => bY a ω) sx sy (hS ω) (hT ω)
  have i3 : HasSum (fun p : α × β => ∫ ω, F (X p.1 ω) (Y p.2 ω) ∂μ) (∫ ω, F (S ω) (T ω) ∂μ) :=
    hasSum_mean m3 b3 sxy h3
  have i4 := hasSum_form F (fun a => norm_integral_le (bX a)) (fun a => norm_integral_le (bY a))
    sx sy i1 i2
  exact i3.sub i4

/-- The covariance for a series of forms. -/
theorem hasSum_formCov_form [Countable α] {F : α → E →L[ℝ] E' →L[ℝ] ℝ} {G : E →L[ℝ] E' →L[ℝ] ℝ}
    {f : α → ℝ} (hf : ∀ a, ‖F a‖ ≤ f a) (sf : Summable f)
    (h : ∀ u v, HasSum (fun a => F a u v) (G u v)) {X : Ω → E} {Y : Ω → E'} {x y : ℝ}
    (mX : AEStronglyMeasurable X μ) (mY : AEStronglyMeasurable Y μ)
    (bX : ∀ ω, ‖X ω‖ ≤ x) (bY : ∀ ω, ‖Y ω‖ ≤ y) :
    HasSum (fun a => formCov μ (F a) X Y) (formCov μ G X Y) := by
  have h1 : HasSum (fun a => ∫ ω, F a (X ω) (Y ω) ∂μ) (∫ ω, G (X ω) (Y ω) ∂μ) :=
    hasSum_mean (X := fun a ω => F a (X ω) (Y ω)) (fun a => (F a).aestronglyMeasurable_comp₂ mX mY)
      (fun a ω => norm_form_le (hf a) (bX ω) (bY ω)) (sf.mul_right _) fun ω => h _ _
  exact h1.sub (h _ _)

omit [IsProbabilityMeasure μ] in
theorem integral_comp_eq {Z Z' : Ω → E} {τ : Ω → Ω} (hτ : MeasurePreserving τ μ μ)
    (mZ : AEStronglyMeasurable Z μ) (hZ : ∀ᵐ ω ∂μ, Z (τ ω) = Z' ω) :
    ∫ ω, Z' ω ∂μ = ∫ ω, Z ω ∂μ := by
  have := integral_map (μ := μ) (φ := τ) (f := Z) hτ.measurable.aemeasurable
    (by rwa [hτ.map_eq])
  rw [hτ.map_eq] at this
  rw [this]
  exact integral_congr_ae (hZ.mono fun ω h => h.symm)

omit [IsProbabilityMeasure μ] in
/-- The covariance is invariant under a measure preserving map. -/
theorem formCov_comp (F : E →L[ℝ] E' →L[ℝ] ℝ) {X X' : Ω → E} {Y Y' : Ω → E'} {τ : Ω → Ω}
    (hτ : MeasurePreserving τ μ μ) (mX : AEStronglyMeasurable X μ) (mY : AEStronglyMeasurable Y μ)
    (hX : ∀ᵐ ω ∂μ, X (τ ω) = X' ω) (hY : ∀ᵐ ω ∂μ, Y (τ ω) = Y' ω) :
    formCov μ F X' Y' = formCov μ F X Y := by
  unfold formCov
  rw [integral_comp_eq hτ mX hX, integral_comp_eq hτ mY hY]
  congr 1
  refine integral_comp_eq hτ (Z := fun ω => F (X ω) (Y ω)) (F.aestronglyMeasurable_comp₂ mX mY) ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

/-- The covariance does not change if constants are added. -/
theorem formCov_const_add [CompleteSpace E] [CompleteSpace E'] (F : E →L[ℝ] E' →L[ℝ] ℝ)
    {X : Ω → E} {Y : Ω → E'} (iX : Integrable X μ) (iY : Integrable Y μ)
    (iF : Integrable (fun ω => F (X ω) (Y ω)) μ) (c : E) (d : E') :
    formCov μ F (fun ω => c + X ω) (fun ω => d + Y ω) = formCov μ F X Y := by
  have e : ∫ ω, F (c + X ω) (d + Y ω) ∂μ =
      F c d + F c (∫ ω, Y ω ∂μ) + (F (∫ ω, X ω ∂μ) d + ∫ ω, F (X ω) (Y ω) ∂μ) := by
    have h1 : Integrable (fun ω => F c (Y ω)) μ := (F c).integrable_comp iY
    have h2 : Integrable (fun ω => F (X ω) d) μ := (F.flip d).integrable_comp iX
    have e1 : ∫ ω, F c (Y ω) ∂μ = F c (∫ ω, Y ω ∂μ) := (F c).integral_comp_comm iY
    have e2 : ∫ ω, F (X ω) d ∂μ = F (∫ ω, X ω ∂μ) d := (F.flip d).integral_comp_comm iX
    have h3 (ω) : F (c + X ω) (d + Y ω) = F c d + F c (Y ω) + (F (X ω) d + F (X ω) (Y ω)) := by
      simp only [map_add, add_apply]
      ring
    simp only [h3]
    have e3 : ∫ ω, (F c d + F c (Y ω)) ∂μ = F c d + F c (∫ ω, Y ω ∂μ) := by
      rw [integral_add (integrable_const _) h1, e1]
      simp
    rw [integral_add (f := fun ω => F c d + F c (Y ω)) (g := fun ω => F (X ω) d + F (X ω) (Y ω))
      ((integrable_const _).add h1) (h2.add iF), integral_add h2 iF, e2, e3]
  unfold formCov
  rw [e, integral_add (integrable_const _) iX, integral_add (integrable_const _) iY]
  simp only [integral_const, probReal_univ, one_smul, map_add, add_apply]
  ring

end PlanarDrift.SquareUnfold
