module

public import PlanarDrift.Statements.Bg.Regularity
import PlanarDrift.Proofs.Bg.Hoelder.Iterate
import PlanarDrift.Proofs.Bg.Hoelder.Morrey
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Spaces.Test
import PlanarDrift.Proofs.Elliptic.CoeffMono

/-! Proof of `Bg.InteriorHolder.Stmt` (node `b.interior.continuity`, §6.4): the energy decays by
hole filling (`Iterate.lean`), hence the averages of `u` over squares converge to a Hölder
continuous function (`Morrey.lean`). The version is the limit of the averages, for all squares the
same. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace Hoelder

theorem openSquare_subset_closedBall (y : Plane) (l : ℝ) :
    openSquare y l ⊆ Metric.closedBall y l := fun x hx => by
  have h0 := hx 0
  have h1 := hx 1
  have hl : 0 ≤ l := by linarith [abs_nonneg (x 0 - y 0)]
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨hl, ?_⟩
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]

/-- Around each point of an open set there is a square with closure in the set. -/
theorem exists_closure_openSquare_subset {U : Set Plane} (hU : IsOpen U) {y : Plane} (hy : y ∈ U) :
    ∃ l, 0 < l ∧ closure (openSquare y l) ⊆ U := by
  obtain ⟨l, hl, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hy)
  exact ⟨l, hl, (closure_minimal (openSquare_subset_closedBall y l)
    Metric.isClosed_closedBall).trans h⟩

/-- The limit of the averages over squares is a version of `u`. -/
theorem ae_eq_limUnder {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : ∀ z l, closure (openSquare z l) ⊆ U → MemLp u 2 (volume.restrict (openSquare z l))) :
    (fun y => limUnder (𝓝[>] (0 : ℝ)) fun s => ⨍ x in openSquare y s, u x)
      =ᵐ[volume.restrict U] u := by
  rw [EventuallyEq, ae_restrict_iff' hU.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun y hy => ?_
  have hyU : y ∈ U := by
    by_contra h
    exact hy fun h' => absurd h' h
  obtain ⟨l, hl, hsub⟩ := exists_closure_openSquare_subset hU hyU
  have hQ := Spaces.isOpen_openSquare y l
  have : IsFiniteMeasure (volume.restrict (openSquare y l)) := Spaces.isFiniteMeasure_openSquare _ _
  have hint : Integrable ((openSquare y l).indicator u) volume :=
    (integrable_indicator_iff hQ.measurableSet).2 ((hu y l hsub).integrable (by simp))
  have hae := ae_tendsto_average_openSquare hint
  refine ⟨_, inter_mem_nhdsWithin _ (hQ.mem_nhds (self_mem_openSquare y hl)), ?_⟩
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
  obtain ⟨hx1, hx2⟩ := hx
  intro hx3
  refine hx1 fun _ => ?_
  have t := hx3 (fun _ => x) 1 one_pos fun s hs _ => self_mem_openSquare x hs
  rw [indicator_of_mem hx2] at t
  refine Tendsto.limUnder_eq (t.congr' ?_)
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hQ.mem_nhds hx2)
  filter_upwards [Ioc_mem_nhdsGT hr] with s hs
  rw [setAverage_eq, setAverage_eq]
  congr 1
  refine setIntegral_congr_fun (Spaces.isOpen_openSquare _ _).measurableSet fun w hw => ?_
  exact indicator_of_mem (hr' (Metric.closedBall_subset_closedBall hs.2
    (openSquare_subset_closedBall _ _ hw))) _

/-- A function which is Hölder continuous in small squares is continuous. -/
theorem continuousOn_of_holder {U : Set Plane} (hU : IsOpen U) {v : Plane → ℝ} {α : ℝ} (hα : 0 < α)
    (h : ∀ z l, 0 < l → closure (openSquare z l) ⊆ U → ∃ A, ∀ x ∈ openSquare z (l / 2),
      ∀ y ∈ openSquare z (l / 2), |v x - v y| ≤ A * (‖x - y‖ / l) ^ α) : ContinuousOn v U := by
  intro y hy
  obtain ⟨l, hl, hsub⟩ := exists_closure_openSquare_subset hU hy
  obtain ⟨A, hA⟩ := h y l hl hsub
  have hy2 := self_mem_openSquare y (half_pos hl)
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have t : Tendsto (fun x => A * (‖x - y‖ / l) ^ α) (𝓝 y) (𝓝 0) := by
    have c : ContinuousAt (fun x => A * (‖x - y‖ / l) ^ α) y :=
      continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr hα.le))
    have := c.tendsto
    rwa [sub_self, norm_zero, zero_div, Real.zero_rpow hα.ne', mul_zero] at this
  refine squeeze_zero' (.of_forall fun x => dist_nonneg) ?_ t
  filter_upwards [(Spaces.isOpen_openSquare _ _).mem_nhds hy2] with x hx
  rw [Real.dist_eq]
  exact hA x hx y hy2

end Hoelder

open Hoelder

theorem Bg.InteriorHolder.proof : Bg.InteriorHolder.Stmt := by
  intro lam P hlam hlam1 hP
  obtain ⟨α, C₁, hα, hα1, hC₁, hdecay⟩ := exists_energy_decay hlam hlam1 hP
  obtain ⟨C₂, hC₂, hmor⟩ := exists_holder_of_decay hα hα1
  set E := √(1 + C₁) with hE
  have hE1 : 1 ≤ E := Real.one_le_sqrt.2 (by linarith)
  have hE2 : E ^ 2 = 1 + C₁ := Real.sq_sqrt (by positivity)
  refine ⟨α, C₂ * E, hα, hα1, fun U ρ k u q p g hU hc hb hu hgq h => ?_⟩
  let v : Plane → ℝ := fun y => limUnder (𝓝[>] (0 : ℝ)) fun s => ⨍ x in openSquare y s, u x
  have main (z : Plane) (l N : ℝ) (hl : 0 < l) (hsub : closure (openSquare z l) ⊆ U)
      (hN : N = √(∫ x in openSquare z l, ‖p x‖ ^ 2) + l * √(∫ x in openSquare z l, q x ^ 2) +
          l ^ (1 - 2 / P) *
            (eLpNorm g (ENNReal.ofReal P) (volume.restrict (openSquare z l))).toReal) :
      ∀ x ∈ openSquare z (l / 2), ∀ y ∈ openSquare z (l / 2),
        |v x - v y| ≤ C₂ * E * N * (‖x - y‖ / l) ^ α ∧
        |v x| ≤ C₂ * E * (l⁻¹ * √(∫ x' in openSquare z l, u x' ^ 2) + N) := by
    have hs := subset_closure.trans hsub
    obtain ⟨hg, hq⟩ := hgq z l hsub
    have huz := hu z l hsub
    have hd := hdecay z l N ρ k u q p g hl (IsCoeff.mono hc hs)
      (ae_restrict_of_ae_restrict_of_subset hs hb) huz hg hq
      (isWeakSol_mono h hU.measurableSet hs) hN
    have hI : 0 ≤ ∫ x in openSquare z l, ‖p x‖ ^ 2 := integral_nonneg fun x => by positivity
    have hN1 : √(∫ x in openSquare z l, ‖p x‖ ^ 2) ≤ N := by
      have : 0 ≤ l ^ (1 - 2 / P) *
          (eLpNorm g (ENNReal.ofReal P) (volume.restrict (openSquare z l))).toReal := by positivity
      have : 0 ≤ l * √(∫ x in openSquare z l, q x ^ 2) := by positivity
      linarith
    have hN0 : 0 ≤ N := (Real.sqrt_nonneg _).trans hN1
    have hN2 : ∫ x in openSquare z l, ‖p x‖ ^ 2 ≤ N ^ 2 := (Real.sqrt_le_left hN0).1 hN1
    obtain ⟨w, hw1, hw2⟩ := hmor z l (E * N) u p hl (by positivity) huz
      (by
        rw [mul_pow, hE2]
        have := mul_nonneg hC₁.le (sq_nonneg N)
        linarith)
      (fun y hy s hs hsl => (hd y hy s hs hsl).trans (by
        rw [mul_pow, hE2]
        gcongr
        linarith))
    have hvw (y) (hy : y ∈ openSquare z (l / 2)) : v y = w y := (hw1 y hy).limUnder_eq
    intro x hx y hy
    obtain ⟨a, b⟩ := hw2 x hx y hy
    rw [hvw x hx, hvw y hy]
    refine ⟨a.trans (le_of_eq (by ring)), b.trans ?_⟩
    have : 0 ≤ l⁻¹ * √(∫ x' in openSquare z l, u x' ^ 2) := by positivity
    rw [mul_assoc C₂ E]
    gcongr
    rw [mul_add]
    linarith [mul_le_mul_of_nonneg_right hE1 this]
  refine ⟨v, continuousOn_of_holder hU hα fun z l hl hsub => ⟨_, fun x hx y hy =>
    (main z l _ hl hsub rfl x hx y hy).1⟩, ae_eq_limUnder hU fun z l hsub => (hu z l hsub).memLp,
    fun z l N hl hsub hN => main z l N hl hsub hN⟩

end PlanarDrift
