module

public import PlanarDrift.Proofs.Bg.Triadic.CellMean
public import PlanarDrift.Proofs.Elliptic.NormsApi
public import PlanarDrift.Proofs.Flow.Bonds.Fn

/-! The functions of the spaces of data and sources, `b.s7.localspace` (§7.1, §7.2):
the maps to `L²` of the plane, their norms, and linearity almost everywhere. They serve all
statements of `Statements/Flow/Space.lean` and `Statements/Flow/Corrections.lean`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open PlanarDrift.FlowBonds (fn_outside)

namespace PlanarDrift.FlowSpace

variable {l : ℝ}

theorem ae_square_iff (hl : 0 < l) {P : Plane → Prop} :
    (∀ᵐ x ∂squareMeasure 0 l, P x) ↔ ∀ᵐ x ∂volume.restrict (openSquare 0 l), P x := by
  rw [Triadic.squareMeasure_eq_smul 0 hl]
  exact Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem fn_ae (w : LocalSpace l) :
    w.fn =ᵐ[volume.restrict (openSquare 0 l)] LocalSpace.toLp l w :=
  indicator_ae_eq_restrict (LocalSpace.isOpen_square 0 l).measurableSet

/-- A function agrees with the function of `w` in the plane if it does in the square and vanishes
outside. -/
theorem fn_ae_of_restrict (w : LocalSpace l) {f : Plane → ℝ}
    (h : w.fn =ᵐ[volume.restrict (openSquare 0 l)] f) (h0 : ∀ x ∉ openSquare 0 l, f x = 0) :
    w.fn =ᵐ[volume] f := by
  have h1 := (ae_restrict_iff' (LocalSpace.isOpen_square 0 l).measurableSet).1 h
  filter_upwards [h1] with x hx
  by_cases hxU : x ∈ openSquare 0 l
  · exact hx hxU
  · rw [fn_outside w hxU, h0 x hxU]

theorem toLp_ae_iff (hl : 0 < l) (w w' : LocalSpace l) :
    w.fn =ᵐ[volume.restrict (openSquare 0 l)] w'.fn ↔
      LocalSpace.toLp l w = LocalSpace.toLp l w' := by
  constructor
  · intro h
    exact Lp.ext ((ae_square_iff hl).2 (((fn_ae w).symm.trans h).trans (fn_ae w')))
  · intro h
    have h1 := fn_ae w
    rw [h] at h1
    exact h1.trans (fn_ae w').symm

theorem fn_ofH1 (hl : 0 < l) {f : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare 0 l) f p) :
    (LocalSpace.ofH1 h).fn =ᵐ[volume.restrict (openSquare 0 l)] f := by
  refine (fn_ae _).trans ?_
  rw [LocalSpace.toLp_ofH1 h]
  exact (ae_square_iff hl).1 (LocalSpace.memLp_squareMeasure h.memLp).coeFn_toLp

theorem memLp_toLp (hl : 0 < l) (w : LocalSpace l) :
    MemLp (LocalSpace.toLp l w) 2 (volume.restrict (openSquare 0 l)) :=
  (Norms.memLp_squareMeasure_iff hl).1 (Lp.memLp _)

theorem memLp_fn (hl : 0 < l) (w : LocalSpace l) : MemLp w.fn 2 volume :=
  (memLp_indicator_iff_restrict (LocalSpace.isOpen_square 0 l).measurableSet).2 (memLp_toLp hl w)

/-- The norm of `L²(U)` against the normalized one. -/
theorem eLpNorm_restrict_eq (hl : 0 < l) {E : Type*} [NormedAddCommGroup E] (f : Plane → E) :
    eLpNorm f 2 (volume.restrict (openSquare 0 l)) = ENNReal.ofReal l * avgNorm 2 0 l f := by
  have h0 : ENNReal.ofReal (l ^ 2)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [avgNorm, Triadic.squareMeasure_eq_smul 0 hl, eLpNorm_smul_measure_of_ne_zero h0, smul_eq_mul,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul hl.le]
  have : l * (l ^ 2)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal = 1 := by
    rw [show (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 by simp, ← Real.sqrt_eq_rpow, Real.sqrt_inv,
      Real.sqrt_sq hl.le, mul_inv_cancel₀ hl.ne']
  rw [this, ENNReal.ofReal_one, one_mul]

theorem avgNorm_fn_le (hl : 0 < l) (w : LocalSpace l) :
    avgNorm 2 0 l w.fn ≤ ENNReal.ofReal ‖w‖ := by
  have h1 : avgNorm 2 0 l w.fn = eLpNorm (LocalSpace.toLp l w) 2 (squareMeasure 0 l) :=
    eLpNorm_congr_ae ((ae_square_iff hl).2 (fn_ae w))
  rw [h1, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (LocalSpace.toLp l w)), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal (LocalSpace.norm_toLp_le w)

theorem eLpNorm_fn_le (hl : 0 < l) (w : LocalSpace l) :
    eLpNorm w.fn 2 volume ≤ ENNReal.ofReal (l * ‖w‖) := by
  have h1 : eLpNorm w.fn 2 volume = eLpNorm w.fn 2 (volume.restrict (openSquare 0 l)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (LocalSpace.isOpen_square 0 l).measurableSet]
    congr 1
    exact (indicator_eq_self.2 fun x hx => by
      by_contra h; exact hx (fn_outside w h)).symm
  rw [h1, eLpNorm_restrict_eq hl, ENNReal.ofReal_mul hl.le]
  gcongr
  exact avgNorm_fn_le hl w

theorem fn_add (hl : 0 < l) (w w' : LocalSpace l) :
    (w + w').fn =ᵐ[volume] fun x => w.fn x + w'.fn x := by
  refine fn_ae_of_restrict _ ?_ fun x hx => by simp [fn_outside _ hx]
  have h := (ae_square_iff hl).1 (Lp.coeFn_add (LocalSpace.toLp l w) (LocalSpace.toLp l w'))
  refine (fn_ae _).trans ?_
  rw [map_add]
  filter_upwards [h, fn_ae w, fn_ae w'] with x h1 h2 h3
  rw [h1, h2, h3, Pi.add_apply]

theorem fn_smul (hl : 0 < l) (c : ℝ) (w : LocalSpace l) :
    (c • w).fn =ᵐ[volume] fun x => c * w.fn x := by
  refine fn_ae_of_restrict _ ?_ fun x hx => by simp [fn_outside _ hx]
  have h := (ae_square_iff hl).1 (Lp.coeFn_smul c (LocalSpace.toLp l w))
  refine (fn_ae _).trans ?_
  rw [map_smul]
  filter_upwards [h, fn_ae w] with x h1 h2
  rw [h1, h2, Pi.smul_apply, smul_eq_mul]

theorem fn_sub (hl : 0 < l) (w w' : LocalSpace l) :
    (w - w').fn =ᵐ[volume] fun x => w.fn x - w'.fn x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w']
  filter_upwards [fn_add hl w ((-1 : ℝ) • w'), fn_smul hl (-1) w'] with x h1 h2
  rw [h1, h2]; ring

/-- The function of a datum as an element of `L²(ℝ²)`. -/
noncomputable def dataL2 (hl : 0 < l) : LocalSpace l →L[ℝ] Lp ℝ 2 (volume : Measure Plane) :=
  LinearMap.mkContinuous
    { toFun := fun w => (memLp_fn hl w).toLp w.fn
      map_add' := fun w w' => by
        rw [← MemLp.toLp_add]
        exact (MemLp.toLp_eq_toLp_iff _ _).2 (fn_add hl w w')
      map_smul' := fun c w => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact (MemLp.toLp_eq_toLp_iff _ _).2 (fn_smul hl c w) } l fun w => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNorm_fn_le hl w)

theorem dataL2_ae (hl : 0 < l) (w : LocalSpace l) : dataL2 hl w =ᵐ[volume] w.fn :=
  (memLp_fn hl w).coeFn_toLp

theorem outerPart_ae {w : LocalSpace 3} (h : outerPart w = 0) :
    ∀ᵐ x ∂volume.restrict (openSquare 0 3), x ∉ openSquare 0 2 → LocalSpace.toLp 3 w x = 0 := by
  have h1 := LpToLpRestrictCLM_coeFn ℝ (openSquare 0 2)ᶜ (LocalSpace.toLp 3 w)
  have h2 : LpToLpRestrictCLM Plane ℝ ℝ (squareMeasure 0 3) 2 (openSquare 0 2)ᶜ
      (LocalSpace.toLp 3 w) = 0 := h
  rw [h2] at h1
  have h3 := h1.symm.trans (Lp.coeFn_zero _ _ _)
  exact (ae_square_iff (by norm_num)).1 ((ae_restrict_iff'
    (LocalSpace.isOpen_square 0 2).measurableSet.compl).1 h3)

theorem outerPart_eq_zero {w : LocalSpace 3} (h : ∀ᵐ x, x ∉ openSquare 0 2 → w.fn x = 0) :
    outerPart w = 0 := by
  have h1 := LpToLpRestrictCLM_coeFn ℝ (openSquare 0 2)ᶜ (LocalSpace.toLp 3 w)
  refine Lp.ext ((h1.trans ?_).trans (Lp.coeFn_zero _ _ _).symm)
  refine (ae_restrict_iff' (LocalSpace.isOpen_square 0 2).measurableSet.compl).2 ?_
  refine (ae_square_iff (by norm_num)).2 ?_
  filter_upwards [fn_ae w, ae_restrict_of_ae h] with x h2 h3 h4
  rw [← h2, h3 h4, Pi.zero_apply]

theorem source_fn_ae (u : SourceSpace) : u.fn =ᵐ[volume] (SourceSpace.incl u).fn := by
  have h := (ae_restrict_iff' (LocalSpace.isOpen_square 0 3).measurableSet).1
    (outerPart_ae (w := SourceSpace.incl u) u.2)
  filter_upwards [h] with x hx
  by_cases h2 : x ∈ openSquare 0 2
  · have h3 : x ∈ openSquare 0 3 := fun i => (h2 i).trans (by norm_num)
    rw [SourceSpace.fn, LocalSpace.fn, indicator_of_mem h2, indicator_of_mem h3]
  · by_cases h3 : x ∈ openSquare 0 3
    · rw [SourceSpace.fn, LocalSpace.fn, indicator_of_notMem h2, indicator_of_mem h3, hx h3 h2]
    · rw [SourceSpace.fn, LocalSpace.fn, indicator_of_notMem h2, indicator_of_notMem h3]

/-- The function of a source as an element of `L²(ℝ²)`. -/
noncomputable def sourceL2 : SourceSpace →L[ℝ] Lp ℝ 2 (volume : Measure Plane) :=
  (dataL2 (l := 3) (by norm_num)).comp SourceSpace.incl

theorem sourceL2_ae (u : SourceSpace) : sourceL2 u =ᵐ[volume] u.fn :=
  (dataL2_ae (by norm_num) (SourceSpace.incl u)).trans (source_fn_ae u).symm

end PlanarDrift.FlowSpace
