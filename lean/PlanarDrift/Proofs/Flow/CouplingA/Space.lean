module

public import PlanarDrift.Proofs.Flow.Bonds.Fn

/-! For `Statements/Flow/Coupling.lean`: the distance `|h|` of a datum from the constants is
nonnegative (§7.2), and the integral of a source is a bounded functional. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient
open PlanarDrift.FlowBonds (ae_restrict_of_square)

namespace PlanarDrift.FlowCoup

variable {l : ℝ}

theorem osc_nonneg (w : LocalSpace l) : 0 ≤ w.osc := Real.iInf_nonneg fun _ => norm_nonneg _

/-! ### Functionals -/

/-- The integral over a part of the square, on `L²` of the square. -/
theorem exists_integral_clm (l : ℝ) {E : Set Plane} (hE : E ⊆ openSquare 0 l) :
    ∃ I : Lp ℝ 2 (squareMeasure 0 l) →L[ℝ] ℝ, ∀ f, I f = ∫ x in E, f x := by
  have hfin := LocalSpace.isFiniteMeasure_restrict 0 l
  have hle : volume.restrict E ≤ volume.restrict (openSquare 0 l) := Measure.restrict_mono_set _ hE
  obtain ⟨c, hc, hsq⟩ : ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      volume.restrict (openSquare 0 l) = c • squareMeasure 0 l := by
    by_cases h : volume (openSquare 0 l) = 0
    · exact ⟨0, by simp, by simp [Measure.restrict_eq_zero.2 h]⟩
    · refine ⟨volume (openSquare 0 l), LocalSpace.volume_square_ne_top 0 l, ?_⟩
      rw [squareMeasure, smul_smul, ENNReal.mul_inv_cancel h
        (LocalSpace.volume_square_ne_top 0 l), one_smul]
  have hmem (f : Lp ℝ 2 (squareMeasure 0 l)) : MemLp f 2 (volume.restrict E) := by
    refine MemLp.mono_measure hle ?_
    rw [hsq]
    exact (Lp.memLp f).smul_measure hc
  have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨(hle _).trans_lt (measure_lt_top _ _)⟩
  have hint (f : Lp ℝ 2 (squareMeasure 0 l)) : Integrable f (volume.restrict E) :=
    (hmem f).integrable (by norm_num)
  have hae (f g : Plane → ℝ) (h : f =ᵐ[squareMeasure 0 l] g) : f =ᵐ[volume.restrict E] g :=
    (ae_restrict_of_square h).filter_mono (ae_mono hle)
  let I : Lp ℝ 2 (squareMeasure 0 l) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x in E, f x
      map_add' := fun f g => by
        rw [← integral_add (hint f) (hint g)]
        exact integral_congr_ae (hae _ _ (Lp.coeFn_add f g))
      map_smul' := fun a f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (hae _ _ (Lp.coeFn_smul a f)) }
  set M : ℝ≥0∞ := volume.restrict E univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) *
    c ^ (1 / (2 : ℝ≥0∞).toReal) with hM
  have hMtop : M ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc)
  refine ⟨I.mkContinuous M.toReal fun f => ?_, fun f => rfl⟩
  have h1 : ‖∫ x in E, f x‖ₑ ≤ M * eLpNorm f 2 (squareMeasure 0 l) := by
    calc ‖∫ x in E, f x‖ₑ ≤ eLpNorm f 1 (volume.restrict E) := by
          rw [eLpNorm_one_eq_lintegral_enorm (hint f).aestronglyMeasurable]
          exact enorm_integral_le_lintegral_enorm _
      _ ≤ eLpNorm f 2 (volume.restrict E) * volume.restrict E univ ^
            (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hint f).aestronglyMeasurable
      _ ≤ eLpNorm f 2 (c • squareMeasure 0 l) * volume.restrict E univ ^
            (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := by
          rw [← hsq]
          exact mul_le_mul_left (eLpNorm_mono_measure _ hle) _
      _ ≤ (c ^ (1 / (2 : ℝ≥0∞).toReal) * eLpNorm f 2 (squareMeasure 0 l)) *
            volume.restrict E univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := by
          gcongr
          rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ (Lp.memLp f).aestronglyMeasurable]
          exact le_of_eq (by rw [smul_eq_mul, one_div, ENNReal.toReal_inv, one_div])
      _ = _ := by rw [hM]; ring
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hMtop (Lp.eLpNorm_ne_top f)) h1
  rw [ENNReal.toReal_mul, toReal_enorm] at h2
  exact h2

/-- The integral of a source is a bounded functional. -/
theorem exists_integral : ∃ I : SourceSpace →L[ℝ] ℝ, ∀ u, I u = u.integral := by
  have hsub : openSquare 0 2 ⊆ openSquare 0 3 := fun x hx i => (hx i).trans (by norm_num)
  obtain ⟨I, hI⟩ := exists_integral_clm 3 hsub
  refine ⟨I.comp ((LocalSpace.toLp 3).comp SourceSpace.incl), fun u => ?_⟩
  change I (LocalSpace.toLp 3 (SourceSpace.incl u)) = _
  rw [hI, SourceSpace.integral]
  unfold SourceSpace.fn
  rw [integral_indicator (NormsGrid.measurableSet_openSquare 0 2)]

end PlanarDrift.FlowCoup
