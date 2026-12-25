module

public import PlanarDrift.Proofs.Flow.Bonds.Osc
public import PlanarDrift.Proofs.Flow.Bonds.Fn
import PlanarDrift.Proofs.Bg.Basic.Vector
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! For `Statements/Flow/Diffusivity.lean`: operators from data to sources which are bounded by the
distance `|h|` of the datum from the constants (§7.2, §7.5), and the functionals of
`Defs/FlowChain.lean` as bounded functionals. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient
open PlanarDrift.FlowBonds (abs_coord_le exists_osc_lt osc_le)

namespace PlanarDrift.FlowDiff

variable {l : ℝ}

/-! ### The distance from the constants -/

/-- `‖S h‖ ≤ N |h|`: a bound for an operator from data to sources which vanishes on constants. -/
@[expose] def OscBd (S : LocalSpace l →L[ℝ] SourceSpace) (N : ℝ) : Prop := ∀ h, ‖S h‖ ≤ N * h.osc

theorem OscBd.of_norm {S : LocalSpace l →L[ℝ] SourceSpace} {N : ℝ} (h : ‖S‖ ≤ N)
    (h1 : S (LocalSpace.one l) = 0) : OscBd S N := fun w => by
  have hN := (norm_nonneg S).trans h
  unfold LocalSpace.osc
  rw [Real.mul_iInf_of_nonneg hN]
  refine le_ciInf fun c => ?_
  have h2 : S w = S (w - c • LocalSpace.one l) := by simp [h1]
  rw [h2]
  exact (S.le_opNorm _).trans (by gcongr)

theorem OscBd.norm_le {S : LocalSpace l →L[ℝ] SourceSpace} {N : ℝ} (hN : 0 ≤ N) (h : OscBd S N) :
    ‖S‖ ≤ N :=
  S.opNorm_le_bound hN fun w => (h w).trans (by gcongr; exact FlowBonds.osc_le_norm w)

theorem OscBd.mono {S : LocalSpace l →L[ℝ] SourceSpace} {N N' : ℝ} (h : OscBd S N) (hN : N ≤ N') :
    OscBd S N' := fun w => (h w).trans (by gcongr; exact FlowBonds.osc_nonneg w)

theorem OscBd.apply {S : LocalSpace l →L[ℝ] SourceSpace} {N O : ℝ} (h : OscBd S N) (hN : 0 ≤ N)
    {w : LocalSpace l} (hw : w.osc ≤ O) : ‖S w‖ ≤ N * O := (h w).trans (by gcongr)

theorem OscBd.one {S : LocalSpace l →L[ℝ] SourceSpace} {N : ℝ} (h : OscBd S N) :
    S (LocalSpace.one l) = 0 := by
  have h1 : (LocalSpace.one l).osc ≤ 0 := by simpa using osc_le (LocalSpace.one l) 1
  have h2 := h (LocalSpace.one l)
  rw [le_antisymm h1 (FlowBonds.osc_nonneg _), mul_zero] at h2
  exact norm_le_zero_iff.1 h2

/-- The composition of two operators with a bond between them. -/
theorem OscBd.comp {S S' : LocalSpace l →L[ℝ] SourceSpace} {β : SourceSpace →L[ℝ] LocalSpace l}
    {N N' w : ℝ} (h : OscBd S N) (hN : 0 ≤ N) (hw : 0 ≤ w) (hβ : ∀ u, (β u).osc ≤ w * ‖u‖)
    (h' : OscBd S' N') : OscBd ((S.comp β).comp S') (N * w * N') := fun f => by
  calc ‖S (β (S' f))‖ ≤ N * (β (S' f)).osc := h _
    _ ≤ N * (w * ‖S' f‖) := by gcongr; exact hβ _
    _ ≤ N * (w * (N' * f.osc)) := by gcongr; exact h' f
    _ = _ := by ring

theorem OscBd.add {S S' : LocalSpace l →L[ℝ] SourceSpace} {N N' : ℝ} (h : OscBd S N)
    (h' : OscBd S' N') : OscBd (S + S') (N + N') := fun f => by
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h f) (h' f))

theorem OscBd.smul {S : LocalSpace l →L[ℝ] SourceSpace} {N : ℝ} (a : ℝ) (h : OscBd S N) :
    OscBd (a • S) (|a| * N) := fun f => by
  rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
  gcongr
  exact h f

theorem OscBd.sum {ι : Type*} (s : Finset ι) {S : ι → LocalSpace l →L[ℝ] SourceSpace} {N : ι → ℝ}
    (h : ∀ i ∈ s, OscBd (S i) (N i)) : OscBd (∑ i ∈ s, S i) (∑ i ∈ s, N i) := fun f => by
  rw [_root_.sum_apply, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi f)

/-! ### Functionals -/

theorem squareMeasure_univ (hl : 0 < l) : squareMeasure 0 l univ = 1 := by
  have h : volume (openSquare (0 : Plane) l) ≠ 0 := by
    rw [Hoelder.volume_openSquare]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.2 hl).ne'
  rw [squareMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h (LocalSpace.volume_square_ne_top 0 l)]

theorem integral_squareMeasure (hl : 0 < l) (f : Plane → ℝ) :
    ∫ x in openSquare 0 l, f x = l ^ 2 * ∫ x, f x ∂squareMeasure 0 l := by
  rw [squareMeasure, integral_smul_measure, Hoelder.volume_openSquare, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofReal hl.le, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- The functional `f ↦ ∫_E g f` on `L²` of the square, for a function `g` with `|g| ≤ 1` in
`E`. -/
theorem exists_setIntegral_mul (hl : 0 < l) {E : Set Plane} (hE : E ⊆ openSquare 0 l)
    (hEm : MeasurableSet E) {g : Plane → ℝ} (hg : Measurable g) (h1 : ∀ x ∈ E, |g x| ≤ 1) :
    ∃ I : Lp ℝ 2 (squareMeasure 0 l) →L[ℝ] ℝ, (∀ f, I f = ∫ x in E, g x * f x) ∧ ‖I‖ ≤ l ^ 2 := by
  have hp : IsProbabilityMeasure (squareMeasure 0 l) := ⟨squareMeasure_univ hl⟩
  have hb (x : Plane) : ‖E.indicator g x‖ ≤ 1 := by
    by_cases hx : x ∈ E
    · simpa [hx] using h1 x hx
    · simp [hx]
  have hG : MemLp (E.indicator g) 2 (squareMeasure 0 l) :=
    MemLp.of_bound (hg.indicator hEm).aestronglyMeasurable 1 (.of_forall hb)
  have hn : ‖hG.toLp‖ ≤ 1 := by
    have h2 := Lp.norm_le_of_ae_bound (μ := squareMeasure 0 l) (p := 2) (f := hG.toLp)
      zero_le_one (hG.coeFn_toLp.mono fun x hx => by rw [hx]; exact hb x)
    simpa [measureUnivNNReal, squareMeasure_univ hl] using h2
  refine ⟨(l ^ 2) • innerSL ℝ hG.toLp, fun f => ?_, ?_⟩
  · rw [_root_.smul_apply, innerSL_apply_apply, L2.inner_def, smul_eq_mul,
      ← integral_squareMeasure hl]
    have h4 : ∫ x in E, g x * f x = ∫ x in openSquare 0 l, E.indicator (fun x => g x * f x) x := by
      rw [setIntegral_indicator hEm, inter_eq_self_of_subset_right hE]
    rw [h4]
    refine integral_congr_ae ?_
    have h2 := hG.coeFn_toLp
    have h3 : ∀ᵐ x ∂volume.restrict (openSquare 0 l),
        (hG.toLp (E.indicator g) : Plane → ℝ) x = E.indicator g x :=
      (Measure.absolutelyContinuous_smul (c := (volume (openSquare (0 : Plane) l))⁻¹)
        (ENNReal.inv_ne_zero.2 (LocalSpace.volume_square_ne_top 0 l))).ae_le h2
    filter_upwards [h3] with x hx
    rw [hx]
    by_cases hxE : x ∈ E <;> simp [hxE, mul_comm]
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm]
    exact mul_le_of_le_one_right (by positivity) hn

theorem openSquare_mono {s t : ℝ} (h : s ≤ t) : openSquare 0 s ⊆ openSquare 0 t :=
  fun x hx i => (hx i).trans_le (by linarith)

private theorem exists_dataFunctional (hl : 1 ≤ l) {g : Plane → ℝ} (hg : Measurable g)
    (h1 : ∀ x ∈ openSquare 0 1, |g x| ≤ 1) : ∃ I : LocalSpace l →L[ℝ] ℝ,
      ∀ w : LocalSpace l, I w = ∫ x in openSquare 0 1, g x * w.fn x := by
  obtain ⟨I, hI, -⟩ := exists_setIntegral_mul (l := l) (by linarith) (openSquare_mono hl)
    (NormsGrid.measurableSet_openSquare 0 1) hg h1
  refine ⟨I.comp (LocalSpace.toLp l), fun w => ?_⟩
  rw [ContinuousLinearMap.comp_apply, hI]
  refine setIntegral_congr_fun (NormsGrid.measurableSet_openSquare 0 1) fun x hx => ?_
  simp only [LocalSpace.fn, indicator_of_mem (openSquare_mono hl hx)]

theorem exists_moment_clm (hl : 1 ≤ l) (i : Fin 2) :
    ∃ I : LocalSpace l →L[ℝ] ℝ, ∀ w, I w = w.moment i := by
  obtain ⟨I, hI⟩ := exists_dataFunctional hl (Basic.measurable_coord i)
    fun x hx => (abs_coord_le hx i).trans (by norm_num)
  exact ⟨I, fun w => by simp [hI, LocalSpace.moment]⟩

private theorem abs_sourceFunctional_le {g : Plane → ℝ} (hg : Measurable g)
    (h1 : ∀ x ∈ openSquare 0 2, |g x| ≤ 1) (u : SourceSpace) : |∫ x, g x * u.fn x| ≤ 9 * ‖u‖ := by
  obtain ⟨I, hI, hn⟩ := exists_setIntegral_mul (l := 3) (by norm_num)
    (openSquare_mono (by norm_num : (2 : ℝ) ≤ 3)) (NormsGrid.measurableSet_openSquare 0 2) hg h1
  have h2 : ∫ x, g x * u.fn x = I (LocalSpace.toLp 3 (SourceSpace.incl u)) := by
    rw [hI, ← integral_indicator (NormsGrid.measurableSet_openSquare 0 2)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ openSquare 0 2 <;> simp [SourceSpace.fn, hx]
  rw [h2, ← Real.norm_eq_abs]
  refine (I.le_opNorm _).trans (mul_le_mul (hn.trans (by norm_num)) ?_ (norm_nonneg _)
    (by norm_num))
  exact (LocalSpace.norm_toLp_le _).trans_eq (SourceSpace.norm_incl u)

theorem abs_integral_le (u : SourceSpace) : |u.integral| ≤ 9 * ‖u‖ := by
  simpa [SourceSpace.integral] using
    abs_sourceFunctional_le (g := fun _ => 1) measurable_const (by simp) u

theorem abs_moment_le (u : SourceSpace) (i : Fin 2) : |u.moment i| ≤ 9 * ‖u‖ :=
  abs_sourceFunctional_le (Basic.measurable_coord i)
    (fun x hx => (abs_coord_le hx i).trans (by norm_num)) u

end PlanarDrift.FlowDiff
