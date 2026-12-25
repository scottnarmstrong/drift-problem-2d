module

public import PlanarDrift.Proofs.Flow.FreeSum.Sums
public import PlanarDrift.Proofs.Flow.Space.Torus

/-! The periodic function of `Flow.Torus.Stmt` (`FreeSum.pot`) as `(θ-σΔ)⁻¹ f`, where `f` is
periodic with mean zero and does not depend on the length (§7.3, §7.6). The finite sum of
translates is that of `Proofs/Flow/Space/Torus.lean`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FreeTaylor

open FlowSpace FlowBonds FreeSum

variable {u : Plane → ℝ}

/-- The function `f`: the sum of the translates minus its mean. -/
theorem exists_periodic (hu : IsLocalFun u) : ∃ f : Plane → ℝ, PerL2 f ∧
    ∫ x in unitCell, f x = 0 ∧ cellNorm f ≤ ENNReal.ofReal (32 * nrm u) ∧
    ∀ σ K : ℝ, 0 < σ → 0 < K →
      pot σ u K =ᵐ[volume] σ⁻¹ • cv (yukawa ((K ^ 2)⁻¹ / σ)) f := by
  -- a measurable function in the class of `u`
  obtain ⟨h2, h0⟩ := hu
  set w : Plane → ℝ := (openSquare 0 3).indicator (h2.aestronglyMeasurable.mk u) with hw
  have hSm := (LocalSpace.isOpen_square (0 : Plane) 3).measurableSet
  have hwm : Measurable w :=
    h2.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator hSm
  have he : u =ᵐ[volume] w := by
    filter_upwards [h2.aestronglyMeasurable.ae_eq_mk] with x hx
    by_cases hxS : x ∈ openSquare 0 3
    · rw [hw, indicator_of_mem hxS, hx]
    · rw [hw, indicator_of_notMem hxS, h0 x hxS]
  have hw2 : MemLp w 2 volume := h2.ae_eq he
  have hw0 : ∀ x ∉ openSquare 0 3, w x = 0 := fun x hx => indicator_of_notMem hx _
  obtain ⟨f1, f2, f3⟩ := centred_facts hwm hw2 hw0
  refine ⟨_, f1, f2, ?_, fun σ K hσ hK => ?_⟩
  · rwa [← eLpNorm_congr_ae he, ← ENNReal.ofReal_toReal h2.eLpNorm_ne_top,
      ← ENNReal.ofReal_mul (by norm_num)] at f3
  have ht := mass_pos' hσ hK
  have mt := Res.measurable_yukawa ((K ^ 2)⁻¹ / σ)
  have it := Kernels.integrable_yukawa ht
  have e1 : conv (yukawa ((K ^ 2)⁻¹ / σ)) u = conv (yukawa ((K ^ 2)⁻¹ / σ)) w :=
    funext fun x => integral_congr_ae (he.mono fun y hy => by simp only [hy])
  filter_upwards [per_conv it (integrable_of_square hw2 hw0),
    ae_cv_add mt it (perL2_perd hwm hw2) (perL2_const (∫ y, w y)) (-1)] with x h1 h3
  have e2 : per (conv (gk σ K) u) x = σ⁻¹ * per (conv (yukawa ((K ^ 2)⁻¹ / σ)) u) x := by
    rw [← per_const_mul]
    exact congrArg (per · x) (funext (conv_gk u))
  have e3 : ∫ z, yukawa ((K ^ 2)⁻¹ / σ) z * per w (x - z) =
      cv (yukawa ((K ^ 2)⁻¹ / σ)) (perd w) x := by
    rw [cv_eq]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [per, (hasSum_perd hw0 (x - z)).tsum_eq, smul_eq_mul, mul_comm]
  rw [Pi.smul_apply, h3, cv_const ht, pot, e2, e1, h1, e3, integral_congr_ae he]
  simp only [smul_eq_mul]
  field_simp
  ring

end PlanarDrift.FreeTaylor
