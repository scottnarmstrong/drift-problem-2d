module

public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
public import PlanarDrift.Proofs.Bg.SpacesNew.Chain

/-! For the target `Density.Truncation` (§10.1): an equation whose lower order term is only
integrable, such as `F·∇v`, may be tested with bounded functions in `H¹₀`. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensityDisk

open Spaces DirichletAux

/-- A smooth bounded function which is the identity on `[-M, M]`. -/
theorem exists_smooth_truncation (M : ℝ) : ∃ (H H' : ℝ → ℝ) (B : ℝ), ContDiff ℝ (⊤ : ℕ∞) H ∧
    Continuous H' ∧ (∀ t, HasDerivAt H (H' t) t ∧ |H' t| ≤ B) ∧ (∀ t, |H t| ≤ B) ∧ H 0 = 0 ∧
    ∀ t, |t| ≤ M → H t = t ∧ H' t = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨|M| + 1, |M| + 2, by positivity, by linarith⟩
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun t => t * f t := contDiff_id.mul f.contDiff
  have hc : HasCompactSupport fun t => t * f t := f.hasCompactSupport.mul_left
  have hd : Continuous (deriv fun t => t * f t) := hs.continuous_deriv (by simp)
  obtain ⟨B₁, h₁⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨B₂, h₂⟩ := hc.deriv.exists_bound_of_continuous hd
  refine ⟨_, _, max B₁ B₂, hs, hd, fun t => ⟨(hs.differentiable (by simp) t).hasDerivAt,
    (h₂ t).trans (le_max_right _ _)⟩, fun t => (h₁ t).trans (le_max_left _ _), by simp,
    fun t ht => ?_⟩
  have hin : t ∈ Metric.ball (0 : ℝ) f.rIn := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact lt_of_le_of_lt (ht.trans (le_abs_self M)) (lt_add_one |M|)
  have he : (fun t => t * f t) =ᶠ[𝓝 t] fun t => t :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hin) fun s hs => by
      simp only [f.one_of_mem_closedBall (Metric.ball_subset_closedBall hs), mul_one]
  exact ⟨he.self_of_nhds, by rw [he.deriv_eq, deriv_id'']⟩

/-- An equation with a flux in `L²` and an integrable lower order term which holds for test
functions holds for bounded functions in `H¹₀(U)`. -/
theorem eq_zero_of_bounded {U : Set Plane} {G : Plane → Plane} {a : Plane → ℝ}
    (hG : MemLp G 2 (volume.restrict U)) (ha : Integrable a (volume.restrict U))
    (heq : ∀ φ, IsTest U φ → ∫ x in U, (⟪G x, ∇ φ x⟫ + a x * φ x) = 0) {T : Plane → ℝ}
    {s : Plane → Plane} (hT : IsH10 U T s) {M : ℝ} (hM : ∀ᵐ x ∂volume.restrict U, |T x| ≤ M) :
    ∫ x in U, (⟪G x, s x⟫ + a x * T x) = 0 := by
  obtain ⟨H, H', B, hH, hH', hd, hB, h0, h1⟩ := exists_smooth_truncation M
  obtain ⟨φ, hφ, t1, t2⟩ := hT.approx
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero t1).exists_seq_tendsto_ae
  have hTm := hT.memLp.aestronglyMeasurable
  have hm : ∀ n, AEStronglyMeasurable (φ (ns n)) (volume.restrict U) := fun n =>
    (hφ _).continuous.aestronglyMeasurable
  have hψ : ∀ n, IsTest U fun x => H (φ (ns n) x) := fun n =>
    ⟨hH.comp (hφ _).contDiff, (hφ _).compact.comp_left h0,
      (tsupport_comp_subset h0 _).trans (hφ _).support⟩
  have hgr : ∀ n x, ∇ (fun x => H (φ (ns n) x)) x = H' (φ (ns n) x) • ∇ (φ (ns n)) x := by
    intro n x
    have h : HasFDerivAt (fun x => H (φ (ns n) x)) (H' (φ (ns n) x) • fderiv ℝ (φ (ns n)) x) x :=
      (hd _).1.comp_hasFDerivAt x ((hφ _).differentiable x).hasFDerivAt
    ext i
    rw [gradient_apply, h.fderiv, PiLp.smul_apply, gradient_apply]
    rfl
  have l2 : Tendsto (fun n => eLpNorm (fun x => ∇ (fun x => H (φ (ns n) x)) x - s x) 2
      (volume.restrict U)) atTop (𝓝 0) := by
    have a1 : Tendsto (fun n => eLpNorm (fun x => H' (φ (ns n) x) • (∇ (φ (ns n)) x - s x)) 2
        (volume.restrict U)) atTop (𝓝 0) :=
      tendsto_eLpNorm_of_norm_le B
        (fun n => (hH'.comp_aestronglyMeasurable (hm n)).smul
          ((hφ _).continuous_gradient.aestronglyMeasurable.sub hT.gradMemLp.aestronglyMeasurable))
        (fun n x => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hd _).2 (norm_nonneg _)) (t2.comp hns.tendsto_atTop)
    have a2 := tendsto_eLpNorm_comp_sub_smul hH' (fun t => (hd t).2) hTm hT.gradMemLp hm hae
    refine (tendsto_eLpNorm_add one_le_two a1 a2).congr fun n =>
      eLpNorm_congr_ae (hM.mono fun x hx => ?_)
    simp only [Pi.add_apply]
    rw [hgr, (h1 _ hx).2, smul_sub, sub_smul, one_smul]
    abel
  have lim1 := tendsto_integral_inner (fun n => (hψ n).memLp_gradient 2 _) hT.gradMemLp hG l2
  have lim2 : Tendsto (fun n => ∫ x in U, a x * H (φ (ns n) x)) atTop
      (𝓝 (∫ x in U, a x * T x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖a x‖ * B)
      (fun n => ha.1.mul (hH.continuous.comp_aestronglyMeasurable (hm n))) (ha.norm.mul_const B)
      (fun n => .of_forall fun x => ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    · filter_upwards [hae, hM] with x hx hx2
      have h := ((hH.continuous.tendsto (T x)).comp hx).const_mul (a x)
      rwa [(h1 _ hx2).1] at h
  have i1 : ∀ n, Integrable (fun x => a x * H (φ (ns n) x)) (volume.restrict U) := fun n =>
    ha.mul_bdd (hH.continuous.comp_aestronglyMeasurable (hm n)) (.of_forall fun x => hB _)
  have i2 : Integrable (fun x => a x * T x) (volume.restrict U) := ha.mul_bdd hTm hM
  rw [integral_add (integrable_inner hG hT.gradMemLp) i2]
  refine tendsto_nhds_unique (lim1.add lim2) (tendsto_const_nhds.congr fun n => ?_)
  rw [← heq _ (hψ n), integral_add (integrable_inner hG ((hψ n).memLp_gradient 2 _)) (i1 n)]

end PlanarDrift.DensityDisk
