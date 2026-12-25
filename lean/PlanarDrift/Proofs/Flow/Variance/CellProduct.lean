module

public import PlanarDrift.Statements.Flow.Variance
public import PlanarDrift.Proofs.Bg.Triadic.CellMean
public import Mathlib.MeasureTheory.Function.L2Space

/-! `Flow.CellProduct.Stmt`, §7.10: the integral over the unit cell of the product of two data is a
bounded bilinear form on `LocalSpace ℓ`, with norm at most `ℓ²`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace CellProduct

/-- Cauchy-Schwarz for the product of two functions of `L²`. -/
theorem integral_norm_mul_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) : ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hf := (Lp.memLp f).norm
  have hg := (Lp.memLp g).norm
  have hn (h : Lp ℝ 2 μ) (hh : MemLp (fun x => ‖h x‖) 2 μ) : ‖hh.toLp _‖ = ‖h‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable h)]
  have h : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = ⟪hf.toLp _, hg.toLp _⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h]
  exact (real_inner_le_norm _ _).trans_eq (by rw [hn f hf, hn g hg])

end CellProduct

open CellProduct in
/-- `Flow.CellProduct`: `cellProduct` is a bounded bilinear form, with norm at most `ℓ²`. -/
theorem Flow.CellProduct.proof : Flow.CellProduct.Stmt := by
  intro ℓ hℓ
  have hl : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hl0 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hsub : openSquare 0 1 ⊆ openSquare 0 (ℓ : ℝ) := fun x hx i => (hx i).trans_le (by linarith)
  have hp := Triadic.squareMeasure_eq_smul 0 hl0
  have hc0 : ENNReal.ofReal ((ℓ : ℝ) ^ 2)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hle : volume.restrict (openSquare (0 : Plane) 1) ≤
      volume.restrict (openSquare 0 (ℓ : ℝ)) := Measure.restrict_mono_set _ hsub
  set ν := squareMeasure 0 (ℓ : ℝ) with hν
  have hintU (F : Plane → ℝ) (hF : Integrable F ν) :
      Integrable F (volume.restrict (openSquare 0 (ℓ : ℝ))) := by
    rw [hp] at hF
    exact (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).1 hF
  have hmul (f g : Lp ℝ 2 ν) : Integrable (fun x => f x * g x) ν :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hint (f g : Lp ℝ 2 ν) :
      Integrable (fun x => f x * g x) (volume.restrict (openSquare 0 1)) :=
    (hintU _ (hmul f g)).mono_measure hle
  have hae (f g : Plane → ℝ) (h : f =ᵐ[ν] g) : f =ᵐ[volume.restrict (openSquare 0 1)] g := by
    rw [hp] at h
    exact ((Measure.ae_ennreal_smul_measure_iff hc0).1 h).filter_mono (ae_mono hle)
  let B : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun f g => ∫ x in openSquare 0 1, f x * g x)
      (fun f f' g => by
        rw [← integral_add (hint f g) (hint f' g)]
        refine integral_congr_ae ((hae _ _ (Lp.coeFn_add f f')).mono fun x hx => ?_)
        simp only [hx, Pi.add_apply, add_mul])
      (fun a f g => by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ((hae _ _ (Lp.coeFn_smul a f)).mono fun x hx => ?_)
        simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc])
      (fun f g g' => by
        rw [← integral_add (hint f g) (hint f g')]
        refine integral_congr_ae ((hae _ _ (Lp.coeFn_add g g')).mono fun x hx => ?_)
        simp only [hx, Pi.add_apply, mul_add])
      (fun a f g => by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ((hae _ _ (Lp.coeFn_smul a g)).mono fun x hx => ?_)
        simp only [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm])
  have hB (f g : Lp ℝ 2 ν) : ‖B f g‖ ≤ (ℓ : ℝ) ^ 2 * ‖f‖ * ‖g‖ := by
    have h2 : ∀ F : Plane → ℝ,
        ∫ x, F x ∂ν = ((ℓ : ℝ) ^ 2)⁻¹ * ∫ x in openSquare 0 (ℓ : ℝ), F x := fun F => by
      rw [hp, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    calc ‖∫ x in openSquare 0 1, f x * g x‖ ≤ ∫ x in openSquare 0 1, ‖f x * g x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in openSquare 0 (ℓ : ℝ), ‖f x * g x‖ :=
          integral_mono_measure hle (.of_forall fun _ => norm_nonneg _) (hintU _ (hmul f g)).norm
      _ = (ℓ : ℝ) ^ 2 * ∫ x, ‖f x‖ * ‖g x‖ ∂ν := by
          simp only [norm_mul]
          rw [h2]
          field_simp
      _ ≤ (ℓ : ℝ) ^ 2 * (‖f‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le f g) (by positivity)
      _ = _ := by ring
  refine ⟨(B.mkContinuous₂ ((ℓ : ℝ) ^ 2) hB).bilinearComp (LocalSpace.toLp _)
    (LocalSpace.toLp _), fun w w' => ?_, ?_⟩
  · have h : ∀ v : LocalSpace (ℓ : ℝ), ∀ x ∈ openSquare 0 1, v.fn x = LocalSpace.toLp _ v x :=
      fun v x hx => by
        unfold LocalSpace.fn
        exact indicator_of_mem (hsub hx) _
    change ∫ x in openSquare 0 1, LocalSpace.toLp _ w x * LocalSpace.toLp _ w' x = _
    exact setIntegral_congr_fun (LocalSpace.isOpen_square 0 1).measurableSet fun x hx => by
      rw [h w x hx, h w' x hx]
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun w w' => ?_
    refine (hB _ _).trans ?_
    gcongr
    · exact LocalSpace.norm_toLp_le w
    · exact LocalSpace.norm_toLp_le w'

end PlanarDrift
