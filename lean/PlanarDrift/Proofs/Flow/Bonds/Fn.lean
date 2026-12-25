module

public import PlanarDrift.Statements.Flow.Space
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells
import PlanarDrift.Proofs.Bg.Basic.Vector
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Data and sources as functions: linearity almost everywhere, and the functionals of
`Defs/FlowChain.lean` (integrals and first moments) as bounded operators. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowBonds

variable {l : ℝ}

theorem ae_restrict_of_square {P : Plane → Prop} (h : ∀ᵐ x ∂squareMeasure 0 l, P x) :
    ∀ᵐ x ∂volume.restrict (openSquare 0 l), P x := by
  refine (Measure.absolutelyContinuous_smul (c := (volume (openSquare 0 l))⁻¹) ?_).ae_le h
  exact ENNReal.inv_ne_zero.2 (LocalSpace.volume_square_ne_top 0 l)

theorem measurableSet_square (z : Plane) (l : ℝ) : MeasurableSet (openSquare z l) :=
  (LocalSpace.isOpen_square z l).measurableSet

/-- Equality of functions which are given in `U` only. -/
theorem indicator_ae_eq {f g : Plane → ℝ} (h : f =ᵐ[volume.restrict (openSquare 0 l)] g) :
    (openSquare 0 l).indicator f =ᵐ[volume] (openSquare 0 l).indicator g := by
  filter_upwards [(ae_restrict_iff' (measurableSet_square 0 l)).1 h] with x hx
  by_cases hxl : x ∈ openSquare 0 l
  · simp [hxl, hx hxl]
  · simp [hxl]

theorem fn_congr {w : LocalSpace l} {f : Plane → ℝ}
    (h : LocalSpace.toLp l w =ᵐ[squareMeasure 0 l] f) :
    w.fn =ᵐ[volume] (openSquare 0 l).indicator f := indicator_ae_eq (ae_restrict_of_square h)

theorem fn_outside (w : LocalSpace l) {x : Plane} (hx : x ∉ openSquare 0 l) : w.fn x = 0 :=
  indicator_of_notMem hx _

theorem fn_add (w v : LocalSpace l) : (w + v).fn =ᵐ[volume] fun x => w.fn x + v.fn x := by
  have h : LocalSpace.toLp l (w + v) =ᵐ[squareMeasure 0 l]
      fun x => LocalSpace.toLp l w x + LocalSpace.toLp l v x := by
    rw [map_add]; exact Lp.coeFn_add _ _
  refine (fn_congr h).trans (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ openSquare 0 l <;> simp [LocalSpace.fn, hx]

theorem fn_smul (c : ℝ) (w : LocalSpace l) : (c • w).fn =ᵐ[volume] fun x => c * w.fn x := by
  have h : LocalSpace.toLp l (c • w) =ᵐ[squareMeasure 0 l]
      fun x => c * LocalSpace.toLp l w x := by
    rw [map_smul]; exact Lp.coeFn_smul _ _
  refine (fn_congr h).trans (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ openSquare 0 l <;> simp [LocalSpace.fn, hx]

theorem fn_ofH1 {f : Plane → ℝ} {p : Plane → Plane} (h : IsH1 (openSquare 0 l) f p) :
    (LocalSpace.ofH1 h).fn =ᵐ[volume] (openSquare 0 l).indicator f := by
  refine fn_congr ?_
  rw [LocalSpace.toLp_ofH1]
  exact MemLp.coeFn_toLp _

theorem fn_ofContDiff {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    (LocalSpace.ofContDiff l f hf).fn =ᵐ[volume] (openSquare 0 l).indicator f := fn_ofH1 _

theorem lintegral_square (l : ℝ) (f : Plane → ℝ≥0∞) :
    ∫⁻ x in openSquare 0 l, f x = volume (openSquare 0 l) * ∫⁻ x, f x ∂squareMeasure 0 l := by
  by_cases h0 : volume (openSquare 0 l) = 0
  · rw [h0, Measure.restrict_eq_zero.2 h0]; simp
  · rw [squareMeasure, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 (LocalSpace.volume_square_ne_top 0 l), one_mul]

theorem eLpNorm_fn (w : LocalSpace l) :
    eLpNorm w.fn 1 volume ≤ volume (openSquare 0 l) * ENNReal.ofReal ‖w‖ := by
  rw [LocalSpace.fn, eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_square 0 l)]
  by_cases h0 : volume (openSquare 0 l) = 0
  · rw [Measure.restrict_eq_zero.2 h0]; simp
  have hp : IsProbabilityMeasure (squareMeasure 0 l) := ⟨by
    rw [squareMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel h0 (LocalSpace.volume_square_ne_top 0 l)]⟩
  have hm : AEStronglyMeasurable (LocalSpace.toLp l w) (squareMeasure 0 l) :=
    (Lp.memLp _).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (LocalSpace.toLp l w) (volume.restrict (openSquare 0 l)) :=
    (Lp.stronglyMeasurable _).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm hm', lintegral_square]
  gcongr
  rw [← eLpNorm_one_eq_lintegral_enorm hm]
  refine (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)).trans ?_
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (LocalSpace.toLp l w)), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal (LocalSpace.norm_toLp_le w)

theorem integrable_fn (w : LocalSpace l) : Integrable w.fn := by
  rw [← memLp_one_iff_integrable]
  exact (eLpNorm_fn w).trans_lt
    (ENNReal.mul_lt_top (LocalSpace.volume_square_ne_top 0 l).lt_top ENNReal.ofReal_lt_top)

theorem integral_abs_fn_le (hl : 0 ≤ l) (w : LocalSpace l) : ∫ x, |w.fn x| ≤ l ^ 2 * ‖w‖ := by
  have h1 : ∫ x, |w.fn x| = (eLpNorm w.fn 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm (integrable_fn w).aestronglyMeasurable,
      ← integral_norm_eq_lintegral_enorm (integrable_fn w).aestronglyMeasurable]
    rfl
  rw [h1]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((eLpNorm_fn w).trans_eq ?_)
  rw [Hoelder.volume_openSquare, ← ENNReal.ofReal_pow hl, ← ENNReal.ofReal_mul (by positivity)]

/-- The functional `w ↦ ∫ g w` for a bounded function `g`. -/
theorem exists_pairing (hl : 0 ≤ l) {g : Plane → ℝ} (hg : Measurable g) {c : ℝ}
    (hc : ∀ x, |g x| ≤ c) : ∃ F : LocalSpace l →L[ℝ] ℝ, (∀ w, F w = ∫ x, g x * w.fn x) ∧
      ‖F‖ ≤ c * l ^ 2 := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hi : ∀ w : LocalSpace l, Integrable fun x => g x * w.fn x := fun w =>
    (integrable_fn w).bdd_mul hg.aestronglyMeasurable (c := c) (.of_forall hc)
  let F₀ : LocalSpace l →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∫ x, g x * w.fn x
      map_add' := fun w v => by
        rw [← integral_add (hi w) (hi v)]
        refine integral_congr_ae ?_
        filter_upwards [fn_add w v] with x hx
        rw [hx]; ring
      map_smul' := fun a w => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [fn_smul a w] with x hx
        rw [hx]; ring }
  have hb : ∀ w, ‖F₀ w‖ ≤ c * l ^ 2 * ‖w‖ := fun w => by
    calc ‖∫ x, g x * w.fn x‖ ≤ ∫ x, ‖g x * w.fn x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, c * |w.fn x| := by
        refine integral_mono (hi w).norm ((integrable_fn w).abs.const_mul c) fun x => ?_
        simp only [Real.norm_eq_abs, abs_mul]
        gcongr
        exact hc x
      _ ≤ c * l ^ 2 * ‖w‖ := by
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (integral_abs_fn_le hl w) hc0
  exact ⟨F₀.mkContinuous _ hb, fun w => rfl, F₀.mkContinuous_norm_le (by positivity) hb⟩

theorem exists_meanCLM (hl : 0 ≤ l) :
    ∃ F : LocalSpace l →L[ℝ] ℝ, (∀ w, F w = w.mean) ∧ ‖F‖ ≤ l ^ 2 := by
  obtain ⟨F, h1, h2⟩ := exists_pairing hl (g := (openSquare 0 1).indicator fun _ => 1)
    (measurable_const.indicator (measurableSet_square 0 1)) (c := 1) fun x => by
      by_cases hx : x ∈ openSquare 0 1 <;> simp [hx]
  refine ⟨F, fun w => ?_, by simpa using h2⟩
  rw [h1, LocalSpace.mean, ← integral_indicator (measurableSet_square 0 1)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ openSquare 0 1 <;> simp [hx]

theorem abs_coord_le {s : ℝ} {x : Plane} (hx : x ∈ openSquare 0 s) (i : Fin 2) :
    |x i| ≤ s / 2 := by simpa using (hx i).le

theorem exists_momentCLM (hl : 0 ≤ l) (i : Fin 2) :
    ∃ F : LocalSpace l →L[ℝ] ℝ, (∀ w, F w = w.moment i) ∧ ‖F‖ ≤ l ^ 2 := by
  obtain ⟨F, h1, h2⟩ := exists_pairing hl (g := (openSquare 0 1).indicator fun x => x i)
    ((Basic.measurable_coord i).indicator (measurableSet_square 0 1)) (c := 1) fun x => by
      by_cases hx : x ∈ openSquare 0 1
      · simpa [hx] using (abs_coord_le hx i).trans (by norm_num)
      · simp [hx]
  refine ⟨F, fun w => ?_, by simpa using h2⟩
  rw [h1, LocalSpace.moment, ← integral_indicator (measurableSet_square 0 1)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ openSquare 0 1 <;> simp [hx]

/-! ### Sources -/

theorem source_fn_eq (u : SourceSpace) (x : Plane) :
    u.fn x = (openSquare 0 2).indicator (fun _ => 1) x * (SourceSpace.incl u).fn x := by
  by_cases hx : x ∈ openSquare 0 2
  · have h3 : x ∈ openSquare 0 3 := fun i => (hx i).trans_le (by norm_num)
    simp [SourceSpace.fn, LocalSpace.fn, hx, h3]
  · simp [SourceSpace.fn, hx]

theorem source_outside (u : SourceSpace) {x : Plane} (hx : x ∉ openSquare 0 2) : u.fn x = 0 :=
  indicator_of_notMem hx _

theorem stronglyMeasurable_source (u : SourceSpace) : StronglyMeasurable u.fn :=
  (Lp.stronglyMeasurable _).indicator (measurableSet_square 0 2)

theorem source_fn_add (u v : SourceSpace) : (u + v).fn =ᵐ[volume] fun x => u.fn x + v.fn x := by
  filter_upwards [fn_add (SourceSpace.incl u) (SourceSpace.incl v)] with x hx
  rw [source_fn_eq, source_fn_eq, source_fn_eq, map_add, hx]; ring

theorem source_fn_smul (c : ℝ) (u : SourceSpace) :
    (c • u).fn =ᵐ[volume] fun x => c * u.fn x := by
  filter_upwards [fn_smul c (SourceSpace.incl u)] with x hx
  rw [source_fn_eq, source_fn_eq, map_smul, hx]; ring

theorem norm_incl_clm_le : ‖SourceSpace.incl‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [SourceSpace.norm_incl, one_mul]

/-- The functionals `u ↦ ∫ g u` on the sources. -/
theorem exists_source_pairing {g : Plane → ℝ} (hg : Measurable g)
    (hc : ∀ x ∈ openSquare 0 2, |g x| ≤ 1) :
    ∃ F : SourceSpace →L[ℝ] ℝ, (∀ u, F u = ∫ x, g x * u.fn x) ∧ ‖F‖ ≤ 9 := by
  obtain ⟨F, h1, h2⟩ := exists_pairing (l := 3) (by norm_num)
    (g := (openSquare 0 2).indicator g) (hg.indicator (measurableSet_square 0 2)) (c := 1)
    fun x => by
      by_cases hx : x ∈ openSquare 0 2
      · simpa [hx] using hc x hx
      · simp [hx]
  refine ⟨F.comp SourceSpace.incl, fun u => ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, h1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [source_fn_eq]
    by_cases hx : x ∈ openSquare 0 2 <;> simp [hx]
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    nlinarith [norm_incl_clm_le, norm_nonneg F, norm_nonneg SourceSpace.incl]

theorem exists_integralCLM :
    ∃ F : SourceSpace →L[ℝ] ℝ, (∀ u, F u = u.integral) ∧ ‖F‖ ≤ 9 := by
  obtain ⟨F, h1, h2⟩ := exists_source_pairing (g := fun _ => 1) measurable_const (by simp)
  exact ⟨F, fun u => by simp [h1, SourceSpace.integral], h2⟩

theorem exists_sourceMomentCLM (i : Fin 2) :
    ∃ F : SourceSpace →L[ℝ] ℝ, (∀ u, F u = u.moment i) ∧ ‖F‖ ≤ 9 := by
  obtain ⟨F, h1, h2⟩ := exists_source_pairing (Basic.measurable_coord i)
    fun x hx => (abs_coord_le hx i).trans (by norm_num)
  exact ⟨F, fun u => by simp [h1, SourceSpace.moment], h2⟩

end PlanarDrift.FlowBonds
