module

public import PlanarDrift.Statements.Model.Killed
import PlanarDrift.Proofs.Model.KilledB.Basic
import PlanarDrift.Proofs.Model.KilledB.Limit
import PlanarDrift.Proofs.Model.KilledB.Moments
import PlanarDrift.Proofs.Model.KilledB.Order

/-! Target `Killed.Difference` (`u.model.killed.order`, §7.1, §9.1, §11.4): for `U ⊆ V` the
function `P_r^V f - P_r^U f` is continuous in `U` and solves `(1+r²𝓛)h = 0` there. For the
truncations of `f` to disks both functions solve the same equation in `U`. The truncations converge
locally uniformly, by the moments of the resolvent in the plane, and `Limit.lean` applies. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace KilledB

variable {U V : Set Plane} {η r : ℝ} {b : Plane → Plane}

private theorem killedMean_props (hK : Killed.Solves.Stmt) (hU : IsOpen U) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) : ContinuousOn (killedMean U η b r f) U ∧
    ∃ p, IsH1Loc U (killedMean U η b r f) p ∧
      IsWeakDriftSol U η b (r ^ 2)⁻¹ (fun x => (r ^ 2)⁻¹ * f x) (killedMean U η b r f) p := by
  obtain ⟨-, -, hc, p, hp, he, -⟩ :=
    hK U η (r ^ 2)⁻¹ b hU (Or.inl (by positivity)) hb hb1 f hf
  have e := funext (killedMean_eq U η b r f)
  rw [e]
  exact ⟨continuousOn_const.mul hc, _, isH1Loc_const_mul (isH1Loc_of_isH1 hp.toIsH1) _,
    weakSol_const_mul _ he⟩

end KilledB

open KilledB

theorem Killed.Difference.proof_of (hK : Killed.Solves.Stmt) (hD : Killed.Data.Stmt)
    (hL : Resolvent.Law.Stmt) : Killed.Difference.Stmt := by
  intro U V η r b hU hV hUV hr hb hb1 f B n hf hB
  obtain ⟨K, hK0, hbd⟩ := exists_trunc_bound (η := η) hL hr hb hb1 hf hB
  set h : Plane → ℝ := fun x => killedMean V η b r f x - killedMean U η b r f x with hh
  set hs : ℕ → Plane → ℝ := fun k x =>
    killedMean V η b r (trunc f k) x - killedMean U η b r (trunc f k) x with hhs
  have hdiff : ∀ k x, |hs k x - h x| ≤ 2 * K * (1 + ‖x‖) ^ (n + 1) * (1 / ((k : ℝ) + 1)) :=
    fun k x => by
      have e : hs k x - h x = (killedMean V η b r (trunc f k) x - killedMean V η b r f x) -
          (killedMean U η b r (trunc f k) x - killedMean U η b r f x) := by
        simp only [hhs, hh]; ring
      rw [e]
      refine (abs_sub _ _).trans ((add_le_add (hbd V k x) (hbd U k x)).trans (le_of_eq ?_))
      rw [add_comm (k : ℝ) 1]
      ring
  have hzero : ∀ R : ℝ, Tendsto (fun k : ℕ => 2 * K * (1 + R) ^ (n + 1) * (1 / ((k : ℝ) + 1)))
      atTop (𝓝 0) := fun R => by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * K * (1 + R) ^ (n + 1))
  have hunif : ∀ R : ℝ, ∀ k x, ‖x‖ ≤ R →
      |hs k x - h x| ≤ 2 * K * (1 + R) ^ (n + 1) * (1 / ((k : ℝ) + 1)) := fun R k x hx => by
    refine (hdiff k x).trans ?_
    gcongr
  have props := fun k => killedMean_props (η := η) hK hU hr hb hb1 (memLp_trunc hf hB k U)
  have props' := fun k => killedMean_props (η := η) hK hV hr hb hb1 (memLp_trunc hf hB k V)
  have hsc : ∀ k, ContinuousOn (hs k) U := fun k => ((props' k).1.mono hUV).sub (props k).1
  have hc : ContinuousOn h U := by
    refine TendstoLocallyUniformlyOn.continuousOn (F := hs) (p := atTop) ?_
      (Frequently.of_forall hsc)
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x _
    refine ⟨Metric.ball x 1, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x one_pos), ?_⟩
    filter_upwards [(hzero (‖x‖ + 1)).eventually (gt_mem_nhds hε)] with k hk y hy
    rw [dist_comm, Real.dist_eq]
    refine (hunif _ k y ?_).trans_lt hk
    have h1 := norm_le_norm_add_norm_sub' y x
    have h2 := (mem_ball_iff_norm.1 hy).le
    linarith
  refine ⟨hc, ?_⟩
  choose q hq1 hq2 using fun k => (props k).2
  choose q' hq1' hq2' using fun k => (props' k).2
  refine exists_weakSol_of_tendsto (hs := hs) (ps := fun k x => q' k x - q k x) hD hU
    (by positivity) hb hb1 (fun k => isH1Loc_sub (fun z l hz => hq1' k z l (hz.trans hUV)) (hq1 k))
    (fun k => weakSol_sub hU hb hb1 (fun z l hz => hq1' k z l (hz.trans hUV)) (hq1 k)
      (weakSol_mono hUV (hq2' k)) (hq2 k)) fun W hW hWb hWU => ?_
  have hWU' : W ⊆ U := subset_closure.trans hWU
  obtain ⟨R, hR⟩ := hWb.exists_norm_le
  have hfin : volume W ≠ ⊤ := hWb.measure_lt_top.ne
  have hlim : Tendsto (fun k : ℕ => volume W ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (2 * K * (1 + R) ^ (n + 1) * (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := volume W ^ (1 / 2 : ℝ))
      (ENNReal.tendsto_ofReal (hzero R))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin))
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun k => ?_
  have hm : AEStronglyMeasurable (fun x => hs k x - h x) (volume.restrict W) :=
    (((hsc k).sub hc).mono hWU').aestronglyMeasurable hW.measurableSet
  have h2 := eLpNorm_le_of_ae_bound (p := 2) hm
    ((ae_restrict_mem hW.measurableSet).mono fun x hx => hunif R k x (hR x hx))
  simpa using h2

end PlanarDrift
