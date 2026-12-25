module

public import PlanarDrift.Defs.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! A sum over `ℤ²` compared with an integral over the plane, `u.s7.riemann` (§7.6), for
`Flow.LatticeGreen.Stmt`. The plane is divided into the unit cells around the points of `ℤ²`. -/

public section

open MeasureTheory Set

namespace PlanarDrift.CouplingB

/-- The point of `ℤ²` in whose cell `x` lies. -/
@[expose] noncomputable def nearest (x : Plane) : Fin 2 → ℤ := fun i => round (x i)

theorem measurable_nearest : Measurable nearest := by
  refine Measurable.of_eval fun i => ?_
  have h : Measurable (round : ℝ → ℤ) := by
    have e : (round : ℝ → ℤ) = fun x => ⌊x + 1 / 2⌋ := funext round_eq
    rw [e]
    exact (measurable_id.add_const (1 / 2 : ℝ)).floor
  exact h.comp (PiLp.continuous_apply 2 _ i).measurable

theorem norm_nearest_sub_le (x : Plane) : ‖latticePoint (nearest x) - x‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_two]
  refine ⟨zero_le_one, ?_⟩
  have h : ∀ i, ‖(latticePoint (nearest x) - x) i‖ ^ 2 ≤ 1 / 4 := fun i => by
    have h1 : ‖(latticePoint (nearest x) - x) i‖ ≤ 1 / 2 := by
      rw [Real.norm_eq_abs, PiLp.sub_apply, abs_sub_comm]; exact abs_sub_round (x i)
    nlinarith [norm_nonneg ((latticePoint (nearest x) - x) i)]
  linarith [h 0, h 1]

theorem measurableSet_fiber (k : Fin 2 → ℤ) : MeasurableSet (nearest ⁻¹' {k}) :=
  measurable_nearest (measurableSet_singleton k)

theorem volume_fiber (k : Fin 2 → ℤ) : volume (nearest ⁻¹' {k}) = 1 := by
  have e : nearest ⁻¹' {k} = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹'
      Set.pi univ fun i => Ico ((k i : ℝ) - 1 / 2) (k i + 1 / 2) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, funext_iff, nearest, mem_pi, mem_univ,
      true_imp_iff, round_eq, Int.floor_eq_iff, mem_Ico]
    refine forall_congr' fun i => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> linarith [h.1, h.2]
  rw [e, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ico, Fin.prod_univ_two]
  norm_num

/-- The sum of `a` over `ℤ²` and the integral of `F` differ by at most the integral of a majorant of
the difference in the cells. -/
theorem cell_compare {a : (Fin 2 → ℤ) → ℝ} {F M : Plane → ℝ} (hF : Integrable F)
    (hM : Integrable M) (h : ∀ᵐ y, |a (nearest y) - F y| ≤ M y) :
    Summable a ∧ |∑' k, a k - ∫ y, F y| ≤ ∫ y, M y := by
  have hm : AEStronglyMeasurable (fun y => a (nearest y)) volume :=
    ((Measurable.of_discrete (f := a)).comp measurable_nearest).aestronglyMeasurable
  have hd : Integrable fun y => a (nearest y) - F y :=
    hM.mono' (hm.sub hF.aestronglyMeasurable) h
  have hi : Integrable fun y => a (nearest y) :=
    (hd.add hF).congr (.of_forall fun y => sub_add_cancel _ _)
  have hU : ⋃ k, nearest ⁻¹' {k} = univ := by
    ext x; simp
  have hs := hasSum_integral_iUnion (μ := volume) (f := fun y => a (nearest y))
    measurableSet_fiber (fun i j hij => (disjoint_singleton.2 hij).preimage _)
    (by rw [hU]; exact hi.integrableOn)
  rw [hU, setIntegral_univ] at hs
  have e : ∀ k, ∫ y in nearest ⁻¹' {k}, a (nearest y) = a k := fun k => by
    rw [setIntegral_congr_fun (measurableSet_fiber k) (g := fun _ => a k)
      (fun y hy => congrArg a hy), setIntegral_const, measureReal_def, volume_fiber]
    simp
  simp_rw [e] at hs
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, ← integral_sub hi hF, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hM h

end PlanarDrift.CouplingB
