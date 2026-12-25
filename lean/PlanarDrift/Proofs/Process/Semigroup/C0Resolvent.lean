module

public import PlanarDrift.Statements.Bg.ProbSemigroup
import PlanarDrift.Proofs.Process.Semigroup.ExpLaplace
import PlanarDrift.Proofs.Process.Semigroup.ResolventFamily
import PlanarDrift.Proofs.Process.Semigroup.YosidaMeasurable

/-! Proof of `Bg.C0Resolvent.Stmt`, the theorems of Hille–Yosida and
Riesz with a measurable parameter. The semigroup and its kernels are those of the library
MarkovProcess, `PositiveC0ContractiveResolvent.kernelSemigroup`. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology MarkovProcess
open scoped ENNReal NNReal ZeroAtInfty

namespace PlanarDrift

/-- `b.c0resolvent`: Hille–Yosida and Riesz, with a parameter. -/
theorem Bg.C0Resolvent.proof : Bg.C0Resolvent.Stmt := by
  intro Θ _ R hR heq hC0 hlim
  let κ : Θ → ℝ → Kernel Plane Plane := fun ϑ r =>
    (R r).comap (fun x => (ϑ, x)) measurable_prodMk_left
  have hκa : ∀ ϑ r x, κ ϑ r x = R r (ϑ, x) := fun _ _ _ => rfl
  have hκ : ∀ ϑ r, 0 < r → IsMarkovKernel (κ ϑ r) := fun ϑ r hr => by
    have := hR r hr
    exact Kernel.IsMarkovKernel.comap _ _
  let Res : Θ → PositiveC0ContractiveResolvent Plane := fun ϑ =>
    Semigroup.positiveResolvent (κ ϑ) (hκ ϑ) (fun r hr => hC0 r hr ϑ)
      (fun r s hs hsr x => heq r s hs hsr ϑ x) (hlim ϑ)
  have hRes : ∀ ϑ (μ : Semigroup.PositiveShift) (f : C₀(Plane, ℝ)) (x : Plane),
      (Res ϑ).operator μ f x = (μ : ℝ)⁻¹ * ∫ y, f y ∂(R (Semigroup.radius μ) (ϑ, x)) :=
    fun _ _ _ _ => rfl
  have hmeas := Semigroup.measurable_kernelSemigroup Res (fun μ => R (Semigroup.radius μ))
    (fun μ => hR _ (Semigroup.radius_pos μ)) hRes
  let T : Kernel ((Θ × ℝ≥0) × Plane) Plane :=
    ⟨fun p => (Res p.1.1).kernelSemigroup p.1.2 p.2, hmeas⟩
  have hTa : ∀ ϑ t x, T ((ϑ, t), x) = (Res ϑ).kernelSemigroup t x := fun _ _ _ => rfl
  have hTi : ∀ ϑ t (f : C₀(Plane, ℝ)) x, ∫ y, f y ∂(T ((ϑ, t), x)) =
      (Res ϑ).toContractiveResolvent.generatedSemigroup t f x := fun ϑ t f x =>
    (Res ϑ).integral_kernelSemigroup t f x
  have hLap : IsLaplaceOf R T := by
    intro r hr ϑ x
    let μ : Semigroup.PositiveShift := ⟨(r ^ 2)⁻¹, inv_pos.2 (by positivity)⟩
    have hμ : Semigroup.radius μ = r := by
      change (√((r ^ 2)⁻¹))⁻¹ = r
      rw [Real.sqrt_inv, inv_inv, Real.sqrt_sq hr.le]
    have := hR r hr
    refine Semigroup.eq_bind_expMeasure (Res ϑ).kernelSemigroup
      (Res ϑ).isFellerKernelSemigroup_kernelSemigroup μ x (R r (ϑ, x)) fun f => ?_
    rw [(Res ϑ).resolvent_c0Semigroup_kernelSemigroup μ, hRes, hμ]
  have hcons : ∀ ϑ, (Res ϑ).kernelSemigroup.IsConservative := fun ϑ => by
    refine Semigroup.isConservative_of_expMeasure _ (μ := ((1 : ℝ) ^ 2)⁻¹) (by norm_num)
      fun x => ?_
    have := hR 1 one_pos
    exact (congrArg (fun m : Measure Plane => m univ) (hLap 1 one_pos ϑ x)).symm.trans
      measure_univ
  refine ⟨T, ⟨⟨fun p => ⟨hcons p.1.1 p.1.2 p.2⟩⟩, fun ϑ x => ?_, fun ϑ s t x => ?_⟩, hLap,
    fun ϑ t f => ?_, fun ϑ x f => ?_⟩
  · rw [hTa, (Res ϑ).kernelSemigroup.zero, Kernel.id_apply]
  · exact (Res ϑ).kernelSemigroup.add_apply s t x
  · simp only [hTi]
    exact ⟨map_continuous _, zero_at_infty _⟩
  · simp only [hTi]
    exact (c0EvalCLM x).continuous.comp
      ((Res ϑ).toContractiveResolvent.generatedSemigroup.continuous f)

end PlanarDrift
