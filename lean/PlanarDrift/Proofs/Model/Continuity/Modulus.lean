module

public import PlanarDrift.Defs.Coarse
import PlanarDrift.Proofs.Bg.Hoelder.DriftHolder
import Mathlib.MeasureTheory.Covering.Besicovitch

/-! A common modulus of continuity at a point for the solutions of linear equations with bounded
drifts, from `Bg.DriftHolder` (`b.hoelder.classical`). Tool for `Model.Continuous`,
`Killed.Continuous` and `Model.PositiveCompact` (`u.model.cont`, `u.model.compact`). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.ModelCont

theorem exists_square {U : Set Plane} (hU : IsOpen U) {x : Plane} (hx : x ∈ U) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ closure (openSquare x l) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  refine ⟨min δ 1, by positivity, min_le_right _ _,
    (closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall).trans hsub⟩
  have hl : 0 < min δ 1 := by positivity
  refine Metric.closedBall_subset_closedBall (min_le_left δ 1) ?_
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.sqrt_le_left hl.le]
  have h0 := hy 0
  have h1 := hy 1
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [abs_lt] at h0 h1
  nlinarith

theorem ball_subset_openSquare (x : Plane) (l : ℝ) : Metric.ball x (l / 2) ⊆ openSquare x l := by
  intro y hy i
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h1 := (PiLp.norm_apply_le (y - x) i).trans_lt hy
  simpa using h1

theorem exists_holder_modulus {α : ℝ} (hα : 0 < α) (M l : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ → M * (t / l) ^ α < ε := by
  have h1 : Tendsto (fun t : ℝ => M * (t / l) ^ α) (𝓝 0) (𝓝 0) := by
    have h2 : ContinuousAt (fun t : ℝ => M * (t / l) ^ α) 0 :=
      ((continuousAt_id.div_const l).rpow_const (Or.inr hα.le)).const_mul M
    simpa [ContinuousAt, Real.zero_rpow hα.ne'] using h2
  obtain ⟨δ, hδ, H⟩ := Metric.tendsto_nhds_nhds.1 h1 ε hε
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  have h2 := H (x := t) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht])
  rw [Real.dist_eq, sub_zero] at h2
  exact (le_abs_self _).trans_lt h2

/-- The modulus of continuity at `x` depends on bounds for the drifts, the solutions and the right
sides only. -/
theorem exists_modulus_square {U : Set Plane} (hU : IsOpen U) {x : Plane} {l : ℝ} (hl : 0 < l)
    (hlU : closure (openSquare x l) ⊆ U) (B N₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (b₁ b₂ p : Plane → Plane) (u f : Plane → ℝ),
      AEStronglyMeasurable b₁ (volume.restrict U) → AEStronglyMeasurable b₂ (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict U, ‖b₁ x‖ ≤ B ∧ ‖b₂ x‖ ≤ B) → IsH1Loc U u p → ContinuousOn u U →
      (∀ z l, closure (openSquare z l) ⊆ U → MemLp f 2 (volume.restrict (openSquare z l))) →
      (∀ φ, IsTest U φ →
        ∫ x in U, (⟪p x + u x • b₁ x, ∇ φ x⟫ + ⟪b₂ x, p x⟫ * φ x) = ∫ x in U, f x * φ x) →
      √(∫ y in openSquare x l, u y ^ 2) ≤ N₀ → √(∫ y in openSquare x l, f y ^ 2) ≤ N₀ →
      ∀ y, dist y x < δ → |u y - u x| < ε := by
  obtain ⟨α, C, hα, -, H⟩ := Bg.DriftHolder.proof (B * l)
  obtain ⟨δ, hδ, h1⟩ := exists_holder_modulus hα (|C| * (l⁻¹ * N₀ + l * N₀)) l hε
  refine ⟨min δ (l / 2 / 2), by positivity, fun b₁ b₂ p u f m1 m2 hb hu hc hf he n1 n2 y hy => ?_⟩
  obtain ⟨v, hv, hvu, hv2⟩ := H U b₁ b₂ p u f B hU m1 m2 hb hu hf he
  have hE : EqOn v u U := Measure.eqOn_open_of_ae_eq hvu hU hv hc
  have hyS : y ∈ openSquare x (l / 2) :=
    ball_subset_openSquare x (l / 2) (hy.trans_le (min_le_right _ _))
  have hxS : x ∈ openSquare x (l / 2) :=
    ball_subset_openSquare x (l / 2) (Metric.mem_ball_self (by positivity))
  have hsub : openSquare x (l / 2) ⊆ U := fun z hz => hlU (subset_closure fun i =>
    (hz i).trans (by linarith))
  have h2 := (hv2 x l _ hl hlU le_rfl rfl y hyS x hxS).2
  rw [hE (hsub hyS), hE (hsub hxS)] at h2
  refine h2.trans_lt (lt_of_le_of_lt ?_ (h1 ‖y - x‖ (norm_nonneg _)
    (by rw [← dist_eq_norm]; exact hy.trans_le (min_le_left _ _))))
  gcongr
  exact le_abs_self C

theorem exists_modulus {U : Set Plane} (hU : IsOpen U) {x : Plane} (hx : x ∈ U) (B N₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (b₁ b₂ p : Plane → Plane) (u f : Plane → ℝ),
      AEStronglyMeasurable b₁ (volume.restrict U) → AEStronglyMeasurable b₂ (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict U, ‖b₁ x‖ ≤ B ∧ ‖b₂ x‖ ≤ B) → IsH1Loc U u p → ContinuousOn u U →
      (∀ z l, closure (openSquare z l) ⊆ U → MemLp f 2 (volume.restrict (openSquare z l))) →
      (∀ φ, IsTest U φ →
        ∫ x in U, (⟪p x + u x • b₁ x, ∇ φ x⟫ + ⟪b₂ x, p x⟫ * φ x) = ∫ x in U, f x * φ x) →
      (∀ l ≤ 1, closure (openSquare x l) ⊆ U →
        √(∫ y in openSquare x l, u y ^ 2) ≤ N₀ ∧ √(∫ y in openSquare x l, f y ^ 2) ≤ N₀) →
      ∀ y, dist y x < δ → |u y - u x| < ε := by
  obtain ⟨l, hl, hl1, hlU⟩ := exists_square hU hx
  obtain ⟨δ, hδ, H⟩ := exists_modulus_square hU hl hlU B N₀ hε
  exact ⟨δ, hδ, fun b₁ b₂ p u f m1 m2 hb hu hc hf he hN =>
    H b₁ b₂ p u f m1 m2 hb hu hc hf he (hN l hl1 hlU).1 (hN l hl1 hlU).2⟩

end PlanarDrift.ModelCont
