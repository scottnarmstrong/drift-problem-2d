module

public import PlanarDrift.Statements.Bg.Layer
public import PlanarDrift.Proofs.Bg.LayerCutoff.Kernel
public import PlanarDrift.Proofs.Bg.SpacesNew.Shift
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Target `Bg.MollifyLaplace` (§13.3): a function with compact support in `U` whose distributional
Laplacian is in `L²` is approximated, together with its Laplacian, by test functions. The test
function is the mollification of the function. -/

public section

open MeasureTheory Set Filter Topology
open scoped Laplacian ENNReal

namespace PlanarDrift

namespace MollifyLaplace

open LayerCutoff

/-- Translations are continuous in `L²`. -/
theorem exists_eLpNorm_translate_sub_le {v : Plane → ℝ} (hv : MemLp v 2 volume) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ s : Plane, ‖s‖ < δ →
      eLpNorm (fun x => v (x - s) - v x) 2 volume ≤ ENNReal.ofReal ε := by
  have hc : Continuous fun p : Plane × Plane => p.2 - p.1 := by fun_prop
  set g : Plane → C(Plane, Plane) := fun s => ⟨fun x => x - s, by fun_prop⟩ with hg
  have hgc : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g hc
  have hgm : ∀ s, MeasurePreserving (g s) volume volume := fun s =>
    measurePreserving_sub_right volume s
  set F : Lp ℝ 2 (volume : Measure Plane) := hv.toLp v with hF
  have hcont : Continuous fun s => Lp.compMeasurePreserving (g s) (hgm s) F :=
    Continuous.compMeasurePreservingLp continuous_const hgc hgm (by norm_num)
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hcont 0 ε hε
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have h1 := h s (by rwa [dist_zero_right])
  have h0 : Lp.compMeasurePreserving (g 0) (hgm 0) F = F := by
    refine Lp.ext ?_
    refine (Lp.coeFn_compMeasurePreserving F (hgm 0)).trans (.of_forall fun x => ?_)
    change F (x - 0) = F x
    rw [sub_zero]
  rw [h0] at h1
  have h2 : (fun x => v (x - s) - v x) =ᵐ[volume]
      (Lp.compMeasurePreserving (g s) (hgm s) F - F : Lp ℝ 2 volume) := by
    have hae : F =ᵐ[volume] v := hv.coeFn_toLp
    have hae' := (hgm s).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [Lp.coeFn_compMeasurePreserving F (hgm s),
      Lp.coeFn_sub (Lp.compMeasurePreserving (g s) (hgm s) F) F, hae, hae'] with x e1 e2 e3 e4
    rw [e2, Pi.sub_apply, e1, e3]
    exact congrArg (· - v x) e4.symm
  rw [eLpNorm_congr_ae h2, ← Lp.enorm_def, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← dist_eq_norm]
  exact h1.le

/-- The mollification is close to the function in `L²`. -/
theorem eLpNorm_conv_kernel_sub_le {v : Plane → ℝ} (hv : MemLp v 2 volume) {h δ : ℝ}
    {ε : ℝ≥0∞} (hh : 0 < h) (hhδ : h ≤ δ)
    (hs : ∀ s : Plane, ‖s‖ < δ → eLpNorm (fun x => v (x - s) - v x) 2 volume ≤ ε) :
    eLpNorm (fun x => conv v (kernel h) x - v x) 2 volume ≤ ε := by
  set w := hv.aestronglyMeasurable.mk v with hw
  have hws : StronglyMeasurable w := hv.aestronglyMeasurable.stronglyMeasurable_mk
  have hvw : v =ᵐ[volume] w := hv.aestronglyMeasurable.ae_eq_mk
  have hwm : MemLp w 2 volume := hv.ae_eq hvw
  have hshift : ∀ s : Plane, (fun x => v (x - s)) =ᵐ[volume] fun x => w (x - s) := fun s =>
    (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae_eq_comp hvw
  have hkm : Measurable fun s => ENNReal.ofReal (kernel h s) :=
    ENNReal.measurable_ofReal.comp (contDiff_kernel h).continuous.measurable
  set ν := (volume : Measure Plane).withDensity fun s => ENNReal.ofReal (kernel h s) with hν
  have hP : IsProbabilityMeasure ν := ⟨by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_kernel hh)
        (.of_forall (kernel_nonneg h)), integral_kernel hh, ENNReal.ofReal_one]⟩
  have hconv : ∀ x, conv v (kernel h) x = conv w (kernel h) x := fun x => by
    rw [conv_apply, conv_apply]
    refine integral_congr_ae ?_
    filter_upwards [hvw] with s hs
    rw [hs]
  have hint : ∀ x, ∫ s, w (x - s) ∂ν = conv w (kernel h) x := fun x => by
    rw [hν, integral_withDensity_eq_integral_toReal_smul hkm (by simp), conv_apply_swap]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp [ENNReal.toReal_ofReal (kernel_nonneg h s), mul_comm]
  have hi : ∀ x, Integrable (fun s => w (x - s)) ν := fun x => by
    rw [hν, integrable_withDensity_iff_integrable_smul' hkm (by simp)]
    have h1 := (integrable_conv (hwm.locallyIntegrable one_le_two)
      (contDiff_kernel h).continuous (hasCompactSupport_kernel hh) x).comp_sub_left x
    refine h1.congr (.of_forall fun s => ?_)
    simp [ENNReal.toReal_ofReal (kernel_nonneg h s), mul_comm]
  have e : (fun x => conv w (kernel h) x - w x) = fun x => ∫ s, (w (x - s) - w x) ∂ν := by
    funext x
    rw [integral_sub (hi x) (integrable_const _), hint]
    simp
  have key : eLpNorm (fun x => conv w (kernel h) x - w x) 2 volume ≤ ε := by
    rw [e]
    refine Spaces.eLpNorm_integral_le (h := fun x s => w (x - s) - w x) ?_ ?_
    · exact (hws.comp_measurable (by fun_prop)).sub (hws.comp_measurable measurable_fst)
    · refine (ae_withDensity_iff hkm).2 (.of_forall fun s hs0 => ?_)
      have h0 : kernel h s ≠ 0 := fun h0 => hs0 (by simp [h0])
      refine le_of_eq_of_le (eLpNorm_congr_ae ?_)
        (hs s ((norm_lt_of_kernel_ne_zero hh h0).trans_le hhδ))
      filter_upwards [hshift s, hvw] with x h1 h2
      rw [h1, h2]
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) key
  filter_upwards [hvw] with x hx
  rw [hconv, hx]

end MollifyLaplace

open LayerCutoff MollifyLaplace

theorem Bg.MollifyLaplace.proof : Bg.MollifyLaplace.Stmt := by
  intro U K v G hU hK hKU hv hG hzero hweak ε hε
  obtain ⟨δ₀, hδ₀, hthick⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨δ₁, hδ₁, hv1⟩ := exists_eLpNorm_translate_sub_le hv hε
  obtain ⟨δ₂, hδ₂, hG1⟩ := exists_eLpNorm_translate_sub_le hG hε
  set h := min δ₀ (min δ₁ δ₂) with hhdef
  have hh : 0 < h := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hh0 : h ≤ δ₀ := min_le_left _ _
  have hh1 : h ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hh2 : h ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hk := contDiff_kernel h
  have hkc := hasCompactSupport_kernel hh
  have hvl : LocallyIntegrable v := hv.locallyIntegrable one_le_two
  set φ := conv v (kernel h) with hφ
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_conv hvl hk hkc
  have hsupp : Function.support φ ⊆ Metric.cthickening h K := by
    intro x hx
    by_contra hcon
    apply hx
    rw [hφ, conv_apply]
    refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
    change v t * kernel h (x - t) = 0
    by_contra h0
    have htK : t ∈ K := by
      by_contra htK
      exact left_ne_zero_of_mul h0 (hzero t htK).1
    have h1 := norm_lt_of_kernel_ne_zero hh (right_ne_zero_of_mul h0)
    refine hcon (Metric.mem_cthickening_of_dist_le x t h K htK ?_)
    rw [dist_eq_norm]
    exact h1.le
  have htsupp : tsupport φ ⊆ Metric.cthickening h K :=
    closure_minimal hsupp Metric.isClosed_cthickening
  have htU : tsupport φ ⊆ U :=
    htsupp.trans ((Metric.cthickening_mono hh0 K).trans hthick)
  have hcomp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (hK.cthickening (r := h)) hsupp
  have hlap : ∀ x, Δ φ x = conv G (kernel h) x := by
    intro x
    rw [hφ, laplacian_conv hvl hk hkc, conv_apply]
    have hsm : ContDiff ℝ (⊤ : ℕ∞) fun y => kernel h (x - y) :=
      hk.comp (contDiff_const.sub contDiff_id)
    have htest : IsTest univ fun y => kernel h (x - y) :=
      ⟨hsm, hkc.comp_homeomorph (Homeomorph.subLeft x), subset_univ _⟩
    have hlr : ∀ y, Δ (fun y => kernel h (x - y)) y = Δ (kernel h) (x - y) := by
      intro y
      have hd1 : ∀ e : Plane, dirD (fun y => kernel h (x - y)) e =
          fun y => -dirD (kernel h) e (x - y) := fun e => by
        funext z
        have h1 : HasFDerivAt (fun y => kernel h (x - y))
            ((fderiv ℝ (kernel h) (x - z)).comp (-ContinuousLinearMap.id ℝ Plane)) z :=
          ((hk.differentiable (by simp)) _).hasFDerivAt.comp z
            ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub x)
        unfold dirD
        rw [h1.fderiv]
        simp
      have hd2 : ∀ (g : Plane → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → ∀ (e z : Plane),
          dirD (fun y => -g (x - y)) e z = dirD g e (x - z) := fun g hg e z => by
        have h1 : HasFDerivAt (fun y => -g (x - y))
            (-((fderiv ℝ g (x - z)).comp (-ContinuousLinearMap.id ℝ Plane))) z :=
          (((hg.differentiable (by simp)) _).hasFDerivAt.comp z
            ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub x)).neg
        unfold dirD
        rw [h1.fderiv]
        simp
      rw [laplacian_eq_sum_dirD hsm, laplacian_eq_sum_dirD hk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hd1, hd2 _ (contDiff_dirD hk _)]
    have := hweak _ htest
    simp only [hlr] at this
    exact this
  refine ⟨φ, ⟨hφs, hcomp, htU⟩, ?_, ?_⟩
  · exact eLpNorm_conv_kernel_sub_le hv hh hh1 hv1
  · simp only [hlap]
    exact eLpNorm_conv_kernel_sub_le hG hh hh2 hG1

end PlanarDrift
