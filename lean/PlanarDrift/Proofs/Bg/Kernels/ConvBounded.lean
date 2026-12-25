module

public import PlanarDrift.Statements.Bg.Kernels
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! `Bg.ConvBounded` (§5.1): the convolution of an integrable kernel with a bounded function,
by the continuity of the translations in `L¹`. The general form serves also for the kernel `∇G`. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift.Kernels

variable {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ F] in
/-- Translations are continuous in `L¹`. -/
theorem tendsto_translate {K : Plane → F} (hK : Integrable K) :
    Tendsto (fun x => ∫ y, ‖K (x - y) - K (0 - y)‖) (𝓝 0) (𝓝 0) := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  set f : Plane →₁[volume] F := hK.toL1 K with hf
  have hc : Continuous fun x : Plane => (DomAddAct.mk x) +ᵥ f :=
    (DomAddAct.continuous_mk.vadd continuous_const)
  have h1 : Tendsto (fun x : Plane =>
      ‖(DomAddAct.mk x +ᵥ f) - (DomAddAct.mk (0 : Plane) +ᵥ f)‖) (𝓝 0) (𝓝 0) := by
    have := (hc.sub continuous_const).norm.tendsto (0 : Plane) (f := fun x : Plane =>
      ‖(DomAddAct.mk x +ᵥ f) - (DomAddAct.mk (0 : Plane) +ᵥ f)‖)
    simpa using this
  refine h1.congr fun x => ?_
  have key (z : Plane) : (DomAddAct.mk z +ᵥ f : Plane →₁[volume] F) =ᵐ[volume]
      fun y => K (z + y) := by
    refine (DomAddAct.vadd_Lp_ae_eq _ _).trans ?_
    exact (measurePreserving_add_left volume z).quasiMeasurePreserving.ae_eq_comp hK.coeFn_toL1
  rw [L1.norm_eq_integral_norm]
  have h2 : ∫ y, ‖((DomAddAct.mk x +ᵥ f) - (DomAddAct.mk (0 : Plane) +ᵥ f) :
      Plane →₁[volume] F) y‖ = ∫ y, ‖K (x + y) - K (0 + y)‖ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (DomAddAct.mk x +ᵥ f) (DomAddAct.mk (0 : Plane) +ᵥ f), key x,
      key 0] with y h h' h''
    rw [h, Pi.sub_apply, h', h'']
  rw [h2, ← integral_neg_eq_self]
  simp [sub_eq_add_neg]

theorem conv_bounded (L : F →L[ℝ] E →L[ℝ] G) (hL : ∀ k e, ‖L k e‖ ≤ ‖k‖ * ‖e‖) {K : Plane → F}
    {h : Plane → E} {B : ℝ} (hK : Integrable K) (hm : AEStronglyMeasurable h volume)
    (hB : ∀ᵐ x, ‖h x‖ ≤ B) :
    UniformContinuous (fun x => ∫ y, L (K (x - y)) (h y)) ∧
    ∀ x, Integrable (fun y => L (K (x - y)) (h y)) ∧
      ‖∫ y, L (K (x - y)) (h y)‖ ≤ B * ∫ y, ‖K y‖ := by
  have hle (g : Plane → F) : ∀ᵐ y, ‖L (g y) (h y)‖ ≤ B * ‖g y‖ := hB.mono fun y hy =>
    ((hL _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))).trans_eq (mul_comm _ _)
  have hi (x : Plane) : Integrable fun y => L (K (x - y)) (h y) :=
    ((hK.comp_sub_left x).norm.const_mul B).mono'
      (L.aestronglyMeasurable_comp₂ (hK.comp_sub_left x).aestronglyMeasurable hm) (hle _)
  have key (g : Plane → F) (hg : Integrable g) : ‖∫ y, L (g y) (h y)‖ ≤ B * ∫ y, ‖g y‖ := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hg.norm.const_mul B) (hle g)
  refine ⟨?_, fun x => ⟨hi x, (key _ (hK.comp_sub_left x)).trans_eq ?_⟩⟩
  · rw [Metric.uniformContinuous_iff]
    intro ε hε
    have hB0 : 0 ≤ B := by
      obtain ⟨y, hy⟩ := hB.exists
      exact (norm_nonneg _).trans hy
    obtain ⟨δ, hδ, H⟩ := Metric.tendsto_nhds_nhds.1 (tendsto_translate hK) (ε / (B + 1))
      (by positivity)
    refine ⟨δ, hδ, fun {a b} hab => ?_⟩
    have h1 := H (x := a - b) (by simpa [dist_eq_norm] using hab)
    rw [dist_eq_norm, ← integral_sub (hi a) (hi b)]
    simp_rw [← sub_apply, ← map_sub]
    refine (key _ ((hK.comp_sub_left a).sub (hK.comp_sub_left b))).trans_lt ?_
    have e : ∫ y, ‖K (a - y) - K (b - y)‖ = ∫ y, ‖K (a - b - y) - K (0 - y)‖ := by
      rw [← integral_add_right_eq_self (μ := volume) (fun y => ‖K (a - y) - K (b - y)‖) b]
      congr 1; ext y; congr 2 <;> congr 1 <;> abel
    refine (congrArg (B * ·) e).trans_lt ?_
    have h2 : ∫ y, ‖K (a - b - y) - K (0 - y)‖ < ε / (B + 1) := by
      rw [Real.dist_eq, sub_zero] at h1
      exact (le_abs_self _).trans_lt h1
    calc B * ∫ y, ‖K (a - b - y) - K (0 - y)‖ ≤ B * (ε / (B + 1)) := by gcongr
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  · rw [integral_sub_left_eq_self (fun y => ‖K y‖) volume x]

end Kernels

theorem Bg.ConvBounded.proof : Bg.ConvBounded.Stmt := by
  intro E _ _ K h B hK hm hB
  exact Kernels.conv_bounded (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun k e => by simp [norm_smul]) hK hm hB

end PlanarDrift
