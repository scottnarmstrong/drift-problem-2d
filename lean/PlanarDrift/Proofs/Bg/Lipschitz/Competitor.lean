module

public import PlanarDrift.Proofs.Bg.Spaces.Facts

/-! The competitor `η (w(·-h) - w)` in the proof of `Bg.LipLayer` (§8.2): it is in `H¹₀(U)` if
the translation by `h` maps the part of `U` which it meets in the support of `η` into `U`. With the
passage from test functions to `H¹₀(U)`. -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient

namespace PlanarDrift.Lip

open Spaces

theorem isTest_competitor {U : Set Plane} {ψ η : Plane → ℝ} (hψ : IsTest U ψ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) {h : Plane} (hU : ∀ y ∈ tsupport η, y - h ∈ U → y ∈ U) :
    IsTest U (fun x => η x * (ψ (x - h) - ψ x)) := by
  have hs : HasCompactSupport (fun x => ψ (x - h)) :=
    hψ.compact.comp_homeomorph (Homeomorph.subRight h)
  refine ⟨hη.mul ((hψ.contDiff.comp (contDiff_id.sub contDiff_const)).sub hψ.contDiff),
    (hs.sub hψ.compact).mul_left, ?_⟩
  intro y hy
  have h1 : y ∈ tsupport η := tsupport_mul_subset_left hy
  have h2 : y ∈ tsupport (fun x => ψ (x - h) - ψ x) := tsupport_mul_subset_right hy
  rcases tsupport_sub (fun x => ψ (x - h)) ψ h2 with h3 | h3
  · refine hU y h1 (hψ.support ?_)
    exact tsupport_comp_subset_preimage ψ (f := fun x : Plane => x - h) (by fun_prop) h3
  · exact hψ.support h3

theorem gradient_competitor {U : Set Plane} {ψ η : Plane → ℝ} (hψ : IsTest U ψ)
    (hη : IsTest univ η) (h x : Plane) :
    ∇ (fun x => η x * (ψ (x - h) - ψ x)) x =
      η x • (∇ ψ (x - h) - ∇ ψ x) + (ψ (x - h) - ψ x) • ∇ η x := by
  have h1 : DifferentiableAt ℝ (fun x => ψ (x - h)) x :=
    (hψ.differentiable (x - h)).comp x (differentiableAt_id.sub_const h)
  rw [gradient_mul (hη.differentiable x) (h1.fun_sub (hψ.differentiable x))]
  congr 2
  simp only [gradient]
  rw [fderiv_fun_sub h1 (hψ.differentiable x), fderiv_comp_sub, map_sub]

/-- The increment of a sequence which tends to a function in `L²` tends to its increment. -/
private theorem tendsto_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → Plane → E} {g : Plane → E} (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (h1 : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 volume) atTop (𝓝 0)) (h : Plane) :
    Tendsto (fun n => eLpNorm (fun x => (f n (x - h) - f n x) - (g (x - h) - g x)) 2 volume)
      atTop (𝓝 0) := by
  have h2 : Tendsto (fun n => eLpNorm (fun x => f n (x - h) - g (x - h)) 2 volume) atTop (𝓝 0) :=
    h1.congr fun n => (eLpNorm_comp_measurePreserving ((hf n).sub hg).aestronglyMeasurable
      (measurePreserving_sub_right volume h)).symm
  refine (tendsto_eLpNorm_add one_le_two h2 (tendsto_eLpNorm_const_smul (-1) h1)).congr
    fun n => ?_
  congr 1
  funext x
  change f n (x - h) - g (x - h) + (-1 : ℝ) • (f n x - g x) = _
  module

theorem isH10_competitor {U : Set Plane} (hUo : IsOpen U) {w η : Plane → ℝ} {r : Plane → Plane}
    (hw : IsH10 U w r) (hη : IsTest univ η) {h : Plane}
    (hU : ∀ y ∈ tsupport η, y - h ∈ U → y ∈ U) :
    IsH10 U (fun x => η x * (U.indicator w (x - h) - U.indicator w x))
      (fun x => η x • (U.indicator r (x - h) - U.indicator r x) +
        (U.indicator w (x - h) - U.indicator w x) • ∇ η x) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hw.approx
  have hUm := hUo.measurableSet
  have mp := measurePreserving_sub_right (volume : Measure Plane) h
  have hW : MemLp (U.indicator w) 2 volume := (memLp_indicator_iff_restrict hUm).2 hw.memLp
  have hR : MemLp (U.indicator r) 2 volume := (memLp_indicator_iff_restrict hUm).2 hw.gradMemLp
  have hdW := (hW.comp_measurePreserving mp).sub hW
  have hdR := (hR.comp_measurePreserving mp).sub hR
  have c1 : Tendsto (fun n => eLpNorm (fun x => φ n x - U.indicator w x) 2 volume) atTop
      (𝓝 0) := h1.congr fun n => by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hUm]
    congr 1
    funext x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, (hφ n).eq_zero_of_notMem hx]
  have c2 : Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x - U.indicator r x) 2 volume) atTop
      (𝓝 0) := h2.congr fun n => by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hUm]
    congr 1
    funext x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, (hφ n).gradient_eq_zero_of_notMem hx]
  have d1 := tendsto_increment (fun n => (hφ n).memLp 2 volume) hW c1 h
  have d2 := tendsto_increment (fun n => (hφ n).memLp_gradient 2 volume) hR c2 h
  have m1 := fun n => (((hφ n).memLp 2 volume).comp_measurePreserving mp).sub
    ((hφ n).memLp 2 volume)
  have m2 := fun n => (((hφ n).memLp_gradient 2 volume).comp_measurePreserving mp).sub
    ((hφ n).memLp_gradient 2 volume)
  obtain ⟨M, hM⟩ := hη.continuous.bounded_above_of_compact_support hη.compact
  obtain ⟨M', hM'⟩ := hη.continuous_gradient.bounded_above_of_compact_support
    hη.hasCompactSupport_gradient
  have e1 : Tendsto (fun n => eLpNorm (fun x => η x * ((φ n (x - h) - φ n x) -
      (U.indicator w (x - h) - U.indicator w x))) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_of_norm_le M
      (fun n => hη.continuous.aestronglyMeasurable.mul ((m1 n).sub hdW).aestronglyMeasurable)
      (fun n x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)) d1
  have e2 : Tendsto (fun n => eLpNorm (fun x => η x • ((∇ (φ n) (x - h) - ∇ (φ n) x) -
      (U.indicator r (x - h) - U.indicator r x))) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_of_norm_le M
      (fun n => hη.continuous.aestronglyMeasurable.smul ((m2 n).sub hdR).aestronglyMeasurable)
      (fun n x => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)) d2
  have e3 : Tendsto (fun n => eLpNorm (fun x => ((φ n (x - h) - φ n x) -
      (U.indicator w (x - h) - U.indicator w x)) • ∇ η x) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_of_norm_le M'
      (fun n => ((m1 n).sub hdW).aestronglyMeasurable.smul
        hη.continuous_gradient.aestronglyMeasurable)
      (fun n x => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM' x) (norm_nonneg _)) d1
  refine IsH10.of_tendsto_test (fun n => isTest_competitor (hφ n) hη.contDiff hU)
    ((memLp_test_mul hη hdW).restrict U) ((memLp_grad_test_mul hη hdW hdR).restrict U) ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e1 (fun _ => zero_le)
      fun n => ?_
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
    congr 1
    funext x
    ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_add one_le_two e2 e3) (fun _ => zero_le) fun n => ?_
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
    congr 1
    funext x
    rw [gradient_competitor (hφ n) hη]
    simp only [Pi.add_apply]
    module

end PlanarDrift.Lip
