module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Derivatives of all orders of an integral with a parameter: if each derivative has locally an
integrable majorant, then the integral is smooth and is differentiated under the integral sign.
Used for `Bg.YukawaDeriv` (§5.1, §7.6, §10.4) and for convolutions. -/

public section

open MeasureTheory Set Filter Topology Metric

namespace PlanarDrift.Kernels

variable {α E G : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The derivatives of the family `F` have locally integrable majorants on `s`. -/
structure SmoothFamily (μ : Measure α) (F : α → E → G) (s : Set E) : Prop where
  contDiff : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (F a)
  meas : ∀ n : ℕ, ∀ x ∈ s, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ n (F a) x) μ
  bound : ∀ n : ℕ, ∀ x ∈ s, ∃ ε > 0, ∃ g : α → ℝ, Integrable g μ ∧
    ∀ᵐ a ∂μ, ∀ y ∈ ball x ε, ‖iteratedFDeriv ℝ n (F a) y‖ ≤ g a

variable {F : α → E → G} {s : Set E}

private theorem integral_isometryEquiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V ≃ₗᵢ[ℝ] W) (φ : α → V) :
    ∫ a, L (φ a) ∂μ = L (∫ a, φ a ∂μ) :=
  L.toContinuousLinearEquiv.integral_comp_comm φ

omit [CompleteSpace G] in
theorem SmoothFamily.integrable (h : SmoothFamily μ F s) (n : ℕ) {x : E} (hx : x ∈ s) :
    Integrable (fun a => iteratedFDeriv ℝ n (F a) x) μ := by
  obtain ⟨ε, hε, g, hg, hb⟩ := h.bound n x hx
  exact hg.mono' (h.meas n x hx) (hb.mono fun a ha => ha x (mem_ball_self hε))

theorem SmoothFamily.hasFTaylorSeriesUpToOn (h : SmoothFamily μ F s) (hs : IsOpen s) :
    HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun x => ∫ a, F a x ∂μ)
      (fun x n => ∫ a, iteratedFDeriv ℝ n (F a) x ∂μ) s := by
  have key : ∀ m : ℕ, ∀ x ∈ s, HasFDerivAt (fun y => ∫ a, iteratedFDeriv ℝ m (F a) y ∂μ)
      (∫ a, iteratedFDeriv ℝ (m + 1) (F a) x ∂μ).curryLeft x := by
    intro m x hx
    obtain ⟨ε, hε, g, hg, hb⟩ := h.bound (m + 1) x hx
    let L : (E [×(m + 1)]→L[ℝ] G) ≃ₗᵢ[ℝ] (E →L[ℝ] (E [×m]→L[ℝ] G)) :=
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) G
    have e : (∫ a, iteratedFDeriv ℝ (m + 1) (F a) x ∂μ).curryLeft =
        ∫ a, fderiv ℝ (iteratedFDeriv ℝ m (F a)) x ∂μ := by
      have := integral_isometryEquiv (μ := μ) (V := E [×(m + 1)]→L[ℝ] G)
        (W := E →L[ℝ] (E [×m]→L[ℝ] G)) L
        (fun a => iteratedFDeriv ℝ (m + 1) (F a) x)
      exact this.symm
    rw [e]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y a => iteratedFDeriv ℝ m (F a) y)
      (F' := fun y a => fderiv ℝ (iteratedFDeriv ℝ m (F a)) y) (ball_mem_nhds x hε) ?_
      (h.integrable m hx) ?_ ?_ hg (.of_forall fun a y _ => ?_)
    · filter_upwards [hs.mem_nhds hx] with y hy using h.meas m y hy
    · exact L.continuous.comp_aestronglyMeasurable (h.meas (m + 1) x hx)
    · filter_upwards [hb] with a ha y hy
      rw [norm_fderiv_iteratedFDeriv]
      exact ha y hy
    · exact (((h.contDiff a).differentiable_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top m)) y).hasFDerivAt
  refine ⟨fun x hx => ?_, fun m _ x hx => (key m x hx).hasFDerivWithinAt, fun m _ x hx =>
    (key m x hx).continuousAt.continuousWithinAt⟩
  have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) G 0).integral_comp_comm
    (h.integrable 0 hx)).symm
  simpa [ContinuousMultilinearMap.curry0] using this

theorem SmoothFamily.contDiffOn (h : SmoothFamily μ F s) (hs : IsOpen s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ a, F a x ∂μ) s :=
  (h.hasFTaylorSeriesUpToOn hs).contDiffOn

theorem SmoothFamily.iteratedFDeriv_integral (h : SmoothFamily μ F s) (hs : IsOpen s) (n : ℕ)
    {x : E} (hx : x ∈ s) : iteratedFDeriv ℝ n (fun x => ∫ a, F a x ∂μ) x =
      ∫ a, iteratedFDeriv ℝ n (F a) x ∂μ := by
  rw [← iteratedFDerivWithin_of_isOpen n hs hx]
  exact ((h.hasFTaylorSeriesUpToOn hs).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (by exact_mod_cast le_top) hs.uniqueDiffOn hx).symm

/-- The first derivative. -/
theorem SmoothFamily.fderiv_integral (h : SmoothFamily μ F s) (hs : IsOpen s) {x : E}
    (hx : x ∈ s) : Integrable (fun a => fderiv ℝ (F a) x) μ ∧
      fderiv ℝ (fun x => ∫ a, F a x ∂μ) x = ∫ a, fderiv ℝ (F a) x ∂μ := by
  set L := continuousMultilinearCurryFin1 ℝ E G
  have e : ∀ f : E → G, fderiv ℝ f x = L (iteratedFDeriv ℝ 1 f x) := by
    intro f; ext v; simp [L]
  constructor
  · simp_rw [e]
    exact L.toContinuousLinearEquiv.integrable_comp_iff.2 (h.integrable 1 hx)
  · simp_rw [e]
    rw [h.iteratedFDeriv_integral hs 1 hx]
    exact (L.toContinuousLinearEquiv.integral_comp_comm _).symm

end PlanarDrift.Kernels
