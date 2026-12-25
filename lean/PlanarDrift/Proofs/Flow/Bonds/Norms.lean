module

public import PlanarDrift.Proofs.Flow.Bonds.Reflect
public import PlanarDrift.Proofs.Bg.Harnack.Circles
public import PlanarDrift.Proofs.Excess.FluxDefect.Basic
public import PlanarDrift.Proofs.Flow.Space.Basic
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The norm of a datum in `H¹` and its distance from the constants, by the norms of the function
and of the gradient in `L²(U)` (`LocalSpace.negNorm_le_avgNorm`, Poincaré's inequality). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.FlowSpace (eLpNorm_fn_le)

namespace PlanarDrift.FlowBonds

/-- The norm in `L²(U)` without normalization. -/
@[expose] noncomputable def l2 {E : Type*} [NormedAddCommGroup E] (l : ℝ) (f : Plane → E) : ℝ :=
  (eLpNorm f 2 (volume.restrict (openSquare 0 l))).toReal

theorem l2_nonneg {E : Type*} [NormedAddCommGroup E] (l : ℝ) (f : Plane → E) : 0 ≤ l2 l f :=
  ENNReal.toReal_nonneg

theorem l2_le {E : Type*} [NormedAddCommGroup E] {l : ℝ} {f : Plane → E} {c : ℝ} (hc : 0 ≤ c)
    (h : eLpNorm f 2 (volume.restrict (openSquare 0 l)) ≤ ENNReal.ofReal c) : l2 l f ≤ c :=
  ENNReal.toReal_le_of_le_ofReal hc h

theorem avgNorm_le_l2 {E : Type*} [NormedAddCommGroup E] {l : ℝ} (hl : 1 ≤ l) {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict (openSquare 0 l))) :
    avgNorm 2 0 l f ≤ ENNReal.ofReal (l2 l f) := by
  rw [l2, ENNReal.ofReal_toReal hf.eLpNorm_ne_top, avgNorm]
  refine eLpNorm_mono_measure f ?_
  rw [squareMeasure]
  refine Measure.le_iff.2 fun s _ => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 ?_)
  rw [Hoelder.volume_openSquare]
  exact one_le_pow₀ (ENNReal.one_le_ofReal.2 hl)

theorem norm_ofH1_le {l : ℝ} (hl : 1 ≤ l) {f : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare 0 l) f p) : ‖LocalSpace.ofH1 h‖ ≤ l2 l f + l * l2 l p := by
  have h0 : 0 ≤ l := by linarith
  have h1 := l2_nonneg l f
  have h2 := l2_nonneg l p
  rw [LocalSpace.norm_ofH1]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add h1 (by positivity), ENNReal.ofReal_mul h0, funNorm]
  gcongr
  · exact avgNorm_le_l2 hl h.memLp
  · exact (LocalSpace.negNorm_le_avgNorm h.gradMemLp).trans (avgNorm_le_l2 hl h.gradMemLp)

theorem ofH1_add {l : ℝ} {f f' : Plane → ℝ} {p p' : Plane → Plane}
    (h : IsH1 (openSquare 0 l) f p) (h' : IsH1 (openSquare 0 l) f' p') :
    LocalSpace.ofH1 (LocalSpace.isH1_add h h') = LocalSpace.ofH1 h + LocalSpace.ofH1 h' := by
  rw [LocalSpace.ofH1, LocalSpace.ofH1, LocalSpace.ofH1, ← UniformSpace.Completion.coe_add]
  rfl

theorem ofH1_smul {l : ℝ} {f : Plane → ℝ} {p : Plane → Plane} (c : ℝ)
    (h : IsH1 (openSquare 0 l) f p) :
    LocalSpace.ofH1 (LocalSpace.isH1_smul c h) = c • LocalSpace.ofH1 h := by
  rw [LocalSpace.ofH1, LocalSpace.ofH1, ← UniformSpace.Completion.coe_smul]
  rfl

theorem exists_osc_le : ∃ c : ℝ, 0 < c ∧ ∀ (l : ℝ), 1 ≤ l → ∀ (f : Plane → ℝ)
    (p : Plane → Plane) (h : IsH1 (openSquare 0 l) f p),
    (LocalSpace.ofH1 h).osc ≤ c * l * l2 l p := by
  obtain ⟨C, hC, hP⟩ := Bg.Poincare.proof
  refine ⟨√C + 1, by positivity, fun l hl f p h => ?_⟩
  have h0 : 0 < l := by linarith
  set m := ⨍ y in openSquare 0 l, f y with hm
  have h1 := LocalSpace.isH1_smul (-m)
    (LocalSpace.isH1_of_contDiff (contDiff_const (c := (1 : ℝ))) 0 l)
  have h2 := LocalSpace.isH1_add h h1
  have e : LocalSpace.ofH1 h - m • LocalSpace.one l = LocalSpace.ofH1 h2 := by
    rw [ofH1_add h h1, ofH1_smul (-m) (LocalSpace.isH1_of_contDiff contDiff_const 0 l),
      sub_eq_add_neg,
      ← neg_smul]
    rfl
  have hg : ∇ (fun _ : Plane => (1 : ℝ)) = 0 := by ext1 x; simp [gradient]
  have e2 : p + (-m) • ∇ (fun _ : Plane => (1 : ℝ)) = p := by rw [hg]; simp
  refine (osc_le _ m).trans ?_
  rw [e]
  refine (norm_ofH1_le hl h2).trans ?_
  have h3 : l2 l (f + (-m) • fun _ => (1 : ℝ)) ≤ √C * l * l2 l p := by
    have h4 := (hP 0 l h0 f p).2 h
    have q1 : (l2 l (f + (-m) • fun _ => (1 : ℝ))) ^ 2 =
        ∫ x in openSquare 0 l, (f x - m) ^ 2 := by
      rw [l2, ← ENNReal.toReal_pow, HarnackProof.sq_eLpNorm_two_eq_ofReal h2.memLp,
        ENNReal.toReal_ofReal (integral_nonneg fun x => by positivity)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [sub_eq_add_neg]
    have q2 : (l2 l p) ^ 2 = ∫ x in openSquare 0 l, ‖p x‖ ^ 2 := by
      rw [l2, ← ENNReal.toReal_pow, HarnackProof.sq_eLpNorm_two_eq_ofReal h.gradMemLp,
        ENNReal.toReal_ofReal (integral_nonneg fun x => by positivity)]
    rw [← q1, ← q2] at h4
    refine le_of_sq_le_sq ?_ (by have := l2_nonneg l p; positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hC.le]
    exact h4
  rw [e2]
  linarith

theorem eLpNorm_source_le (u : SourceSpace) :
    eLpNorm u.fn 2 volume ≤ ENNReal.ofReal (3 * ‖u‖) := by
  rw [← eLpNorm_congr_ae (incl_fn u)]
  exact eLpNorm_fn_le (by norm_num) _

/-- A linear function as a datum. -/
theorem sum_coord (hB : Flow.SpaceBasic.Stmt) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Plane) :
    ∑ j, v j • LocalSpace.coord ℓ j =
      LocalSpace.ofContDiff ℓ (fun y => ⟪v, y⟫) (contDiff_const.inner ℝ contDiff_id) := by
  refine data_ext hB hℓ ?_
  rw [Fin.sum_univ_two]
  filter_upwards [fn_ofContDiff (l := ℓ) (f := fun y => ⟪v, y⟫)
      (contDiff_const.inner ℝ contDiff_id),
    fn_add (v 0 • LocalSpace.coord ℓ 0) (v 1 • LocalSpace.coord ℓ 1),
    fn_smul (v 0) (LocalSpace.coord ℓ 0), fn_smul (v 1) (LocalSpace.coord ℓ 1),
    fn_ofContDiff (l := ℓ) (f := fun y : Plane => y 0) (by fun_prop),
    fn_ofContDiff (l := ℓ) (f := fun y : Plane => y 1) (by fun_prop)]
    with x h1 h2 h3 h4 h5 h6 hx
  have h5' : (LocalSpace.coord ℓ 0).fn x = x 0 := by
    simpa [hx, LocalSpace.coord] using h5
  have h6' : (LocalSpace.coord ℓ 1).fn x = x 1 := by
    simpa [hx, LocalSpace.coord] using h6
  rw [h1, h2, h3, h4, h5', h6', indicator_of_mem hx, PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

end PlanarDrift.FlowBonds
