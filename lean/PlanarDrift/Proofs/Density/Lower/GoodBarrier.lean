module

public import PlanarDrift.Proofs.Density.Lower.Explicit
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Good.Exit
import PlanarDrift.Proofs.Bg.Dirichlet.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! The functions of comparison of Lemma 10.2 (ii) in a good square, §10.1: the mean exit time
and the solution in an annulus of Proposition 8.8 (ii), (iii). -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensLower

variable {η σ r δ δ₀ S s c : ℝ} {b : Drift} {z : Plane}

theorem DiskBarrier.mono {β : Plane → Plane} {c' : ℝ} (h : DiskBarrier η β z s c) (hc : c' ≤ c) :
    DiskBarrier η β z s c' := by
  obtain ⟨τ, p, h1, h2, h3⟩ := h
  exact ⟨τ, p, h1, h2, h3.mono fun y hy => le_trans (by gcongr) hy⟩

theorem driftForm_eq_of_weakSol {U : Set Plane} {β p : Plane → Plane} {f u : Plane → ℝ}
    (h : IsWeakDriftSol U η β 0 f u p) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    driftForm U η β p φ = ∫ x in U, f x * φ x := by
  have h1 := h φ hφ
  simp only [zero_mul, add_zero] at h1
  exact h1

/-- Proposition 8.8 (ii) gives the function for the first disk. -/
theorem diskBarrier_of_good (hS : Killed.Solves.Stmt)
    (hE : ∀ (τ : Plane → ℝ) (p : Plane → Plane), IsH10 (ball z (4 * s)) τ p →
      IsWeakDriftSol (ball z (4 * s)) η b 0 (fun _ => 1) τ p →
      ∀ᵐ y ∂volume.restrict (ball z s), c * s ^ 2 ≤ τ y) : DiskBarrier η b z s c := by
  have hfin : IsFiniteMeasure (volume.restrict (ball z (4 * s))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨-, -, -, p, hp, he, -⟩ := hS (ball z (4 * s)) η 0 b isOpen_ball
    (Or.inr ⟨le_rfl, isBounded_ball⟩) b.measurable_coe b.norm_value_le (fun _ => 1) (memLp_const 1)
  refine ⟨_, p, hp, fun φ hφ _ => ?_, hE _ p hp he⟩
  rw [driftForm_eq_of_weakSol he hφ]
  simp only [one_mul, le_refl]

/-- Proposition 8.8 (iii) gives the function for an annulus. -/
theorem ringBarrier_of_good (hS : Killed.Solves.Stmt) (hs : 0 < s)
    (hE : ∀ (u h : Plane → ℝ) (p q : Plane → Plane), IsTest (ball z (2 * s)) h →
      (∀ y ∈ closedBall z (s / 2), h y = 1) → IsH1 (annulus z (s / 2) (2 * s)) u p →
      IsH10 (annulus z (s / 2) (2 * s)) (fun y => u y - h y) q →
      IsWeakDriftSol (annulus z (s / 2) (2 * s)) η b 0 0 u p →
      ContinuousOn u (annulus z (s / 2) (2 * s)) → ∀ y, dist y z = s → 1 / 4 ≤ u y) :
    RingBarrier η b z s := by
  obtain ⟨h, hh, hh1⟩ := exists_ring_test z hs
  have hb := b.measurable_coe
  have hb1 := b.norm_value_le
  set A := annulus z (s / 2) (2 * s) with hA
  have hAo : IsOpen A := isOpen_annulus _ _ _
  have hAb : A ⊆ ball z (2 * s) := fun y hy => hy.2
  have hgc : ContDiff ℝ 1 (∇ h) :=
    (InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp (hh.contDiff.fderiv_right (by simp))
  have hg2 : MemLp (∇ h) 2 (volume.restrict A) := hh.memLp_gradient 2 _
  have hdc : Continuous (divergence (∇ h)) := by
    have hc : ∀ v : Plane, Continuous fun x => fderiv ℝ (∇ h) x v := fun v =>
      (hgc.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((by fun_prop : Continuous fun y : Plane => y 0).comp (hc _)).add
      ((by fun_prop : Continuous fun y : Plane => y 1).comp (hc _))
  have hd2 : MemLp (divergence (∇ h)) 2 (volume.restrict A) :=
    memLp_of_continuousOn (isCompact_closedBall z (2 * s)) (hAb.trans ball_subset_closedBall)
      hdc.continuousOn
  have hr2 := KilledB.memLp_drift hb hb1 hg2 η
  obtain ⟨-, -, hkc, p, hp, he, -⟩ := hS A η 0 b hAo
    (Or.inr ⟨le_rfl, isBounded_ball.subset hAb⟩) hb hb1 _ (hd2.sub hr2)
  set k := killedSol A η b 0 (divergence (∇ h) - fun x => η * ⟪b x, ∇ h x⟫) with hk
  have hform : ∀ φ, IsTest A φ → driftForm A η b (∇ h + p) φ = 0 := fun φ hφ => by
    have hφ2 := hφ.memLp 2 (volume.restrict A)
    have e1 := driftForm_sub (η := η) hb hb1 (hg2.add hp.gradMemLp) hp.gradMemLp hφ
    rw [add_sub_cancel_right, driftForm_eq_of_weakSol he hφ] at e1
    have i1 := DirichletAux.integrable_inner hg2 (hφ.memLp_gradient 2 _)
    have i2 : Integrable (fun x => η * ⟪b x, ∇ h x⟫ * φ x) (volume.restrict A) :=
      hr2.integrable_mul hφ2
    have i3 : Integrable (fun x => divergence (∇ h) x * φ x) (volume.restrict A) :=
      hd2.integrable_mul hφ2
    have e2 : driftForm A η b (∇ h) φ =
        -∫ x in A, (divergence (∇ h) - fun x => η * ⟪b x, ∇ h x⟫) x * φ x := by
      rw [driftForm, integral_add i1 i2, integral_inner_field hAo hgc.contDiffOn hφ]
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub i3 i2]
      ring
    linarith
  have hu1 : IsH1 A (h + k) (∇ h + p) := ((hh.isH1 _ Subset.rfl).mono hAo hAb).add hp.toIsH1
  have hu2 : IsH10 A (fun y => (h + k) y - h y) p := by
    have e : (fun y => (h + k) y - h y) = k := by funext y; simp
    rw [e]; exact hp
  have hu3 : ContinuousOn (h + k) A := hh.continuous.continuousOn.add hkc
  refine ⟨h + k, h, ∇ h + p, p, hh, hh1, hu1, hu2, fun φ hφ _ => (hform φ hφ).le, hu3,
    fun y hy => le_trans (by norm_num) (hE _ h _ p hh hh1 hu1 hu2 (fun φ hφ => ?_) hu3 y hy)⟩
  have h1 := hform φ hφ
  simp only [zero_mul, add_zero, Pi.zero_apply, integral_zero]
  exact h1

end PlanarDrift.DensLower
