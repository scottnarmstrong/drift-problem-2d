module

public import PlanarDrift.Proofs.Flow.Space.Basic

/-! Bounded operators between the spaces of data from linear maps on `H¹` (`b.s7.localspace`,
§7.1): the extension to the completion, with the formula for the function almost
everywhere. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowSpace

variable {l l' : ℝ}

theorem ae_eq_restrict {f g : Plane → ℝ} (h : f =ᵐ[volume] g) (U : Set Plane) :
    f =ᵐ[volume.restrict U] g :=
  ae_restrict_of_ae h

/-- The linear map on pairs, between the spaces of `H¹`. -/
private def pairMap (P : ((Plane → ℝ) × (Plane → Plane)) →ₗ[ℝ] ((Plane → ℝ) × (Plane → Plane)))
    (hP : ∀ v ∈ h1Pairs l, P v ∈ h1Pairs l') : H1Data l →ₗ[ℝ] H1Data l' :=
  P.restrict hP

/-- A linear map `P` on pairs of functions and gradients, which maps `H¹` to `H¹` and is bounded for
the norms of `H^{9/10}`, extends to the spaces of data. If its action on the functions is that of
the bounded operator `T` on `L²(ℝ²)`, then this holds for the extension. -/
theorem exists_operator (hl : 0 < l) (hl' : 0 < l')
    (P : ((Plane → ℝ) × (Plane → Plane)) →ₗ[ℝ] ((Plane → ℝ) × (Plane → Plane)))
    (hP : ∀ f p, IsH1 (openSquare 0 l) f p → IsH1 (openSquare 0 l') (P (f, p)).1 (P (f, p)).2)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ f p, IsH1 (openSquare 0 l) f p →
      funNorm (1 / 10) 0 l' (P (f, p)).1 (P (f, p)).2 ≤
        ENNReal.ofReal C * funNorm (1 / 10) 0 l f p)
    (T : Lp ℝ 2 (volume : Measure Plane) →L[ℝ] Lp ℝ 2 (volume : Measure Plane))
    (hT : ∀ f p, IsH1 (openSquare 0 l) f p → ∀ g : Lp ℝ 2 (volume : Measure Plane),
      g =ᵐ[volume] (openSquare 0 l).indicator f →
      T g =ᵐ[volume.restrict (openSquare 0 l')] (P (f, p)).1) :
    ∃ J : LocalSpace l →L[ℝ] LocalSpace l', ‖J‖ ≤ C ∧ ∀ w,
      (J w).fn =ᵐ[volume.restrict (openSquare 0 l')] T (dataL2 hl w) := by
  let J₀ : H1Data l →L[ℝ] H1Data l' :=
    LinearMap.mkContinuous (pairMap P fun v hv => hP v.1 v.2 hv) C fun v => by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (LocalSpace.funNorm_ne_top v.2)) (hbound v.1.1 v.1.2 v.2)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h
  have hJ₀ : ‖J₀‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC _
  let J : LocalSpace l →L[ℝ] LocalSpace l' := J₀.completion
  have hJ (v : H1Data l) : J (v : LocalSpace l) = (J₀ v : LocalSpace l') :=
    ContinuousLinearMap.completion_apply_coe _ _
  refine ⟨J, ContinuousLinearMap.opNorm_le_bound _ hC fun w => ?_, fun w => ?_⟩
  · induction w using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih v =>
      rw [hJ, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact J₀.le_of_opNorm_le hJ₀ v
  · let R := LpToLpRestrictCLM Plane ℝ ℝ (volume : Measure Plane) 2 (openSquare 0 l')
    have hR (g g' : Lp ℝ 2 (volume : Measure Plane)) :
        R g = R g' ↔ g =ᵐ[volume.restrict (openSquare 0 l')] g' := by
      have h1 := LpToLpRestrictCLM_coeFn ℝ (openSquare 0 l') g
      have h2 := LpToLpRestrictCLM_coeFn ℝ (openSquare 0 l') g'
      constructor
      · intro h
        change ⇑(R g) =ᵐ[_] g at h1
        rw [h] at h1
        exact h1.symm.trans h2
      · exact fun h => Lp.ext (h1.trans (h.trans h2.symm))
    have key : R (dataL2 hl' (J w)) = R (T (dataL2 hl w)) := by
      induction w using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih v =>
        rw [hR, hJ]
        obtain ⟨⟨f, p⟩, h'⟩ := v
        have h : IsH1 (openSquare 0 l) f p := h'
        have h1 : dataL2 hl (LocalSpace.ofH1 h) =ᵐ[volume] (openSquare 0 l).indicator f := by
          refine (dataL2_ae hl _).trans
            (fn_ae_of_restrict _ ?_ fun x hx => indicator_of_notMem hx _)
          exact (fn_ofH1 hl h).trans
            (indicator_ae_eq_restrict (LocalSpace.isOpen_square 0 l).measurableSet).symm
        have h2 := hT f p h _ h1
        have h3 := (ae_eq_restrict (dataL2_ae hl' (LocalSpace.ofH1 (hP f p h))) _).trans
          (fn_ofH1 hl' (hP f p h))
        exact h3.trans h2.symm
    exact (ae_eq_restrict (dataL2_ae hl' (J w)) _).symm.trans ((hR _ _).1 key)

end PlanarDrift.FlowSpace
