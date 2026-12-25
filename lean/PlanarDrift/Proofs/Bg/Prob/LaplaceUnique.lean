module

public import PlanarDrift.Statements.Bg.ProbLaplace
import PlanarDrift.Proofs.Bg.Prob.Laplace

/-! Proof of `PlanarDrift.Bg.LaplaceUnique.Stmt`, node `b.laplace.unique`, used for the particle
(§1.4). The case `Λ = 1` is `Prob.ae_eq_zero_of_laplace`; apply it to
`t ↦ exp(-(Λ-1)t) g(t)`. -/

public section

open MeasureTheory Set

namespace PlanarDrift

theorem Bg.LaplaceUnique.proof : Bg.LaplaceUnique.Stmt := by
  intro g Λ hint hzero
  set k : ℝ → ℝ := fun t => Real.exp (-(Λ - 1) * t) * g t with hk
  have hshift : ∀ lam t : ℝ,
      Real.exp (-lam * t) * k t = Real.exp (-(lam + Λ - 1) * t) * g t := by
    intro lam t
    simp only [hk]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have hki : IntegrableOn (fun t => Real.exp (-t) * k t) (Ioi 0) := by
    refine hint.congr_fun (fun t _ => ?_) measurableSet_Ioi
    have h := hshift 1 t
    rw [neg_one_mul, add_sub_cancel_left] at h
    exact h.symm
  have hkz : ∀ lam : ℝ, 1 ≤ lam → ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * k t = 0 := by
    intro lam hlam
    simp only [hshift]
    exact hzero _ (by linarith)
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), g t = 0 := by
    filter_upwards [Prob.ae_eq_zero_of_laplace hki hkz] with t ht
    exact (mul_eq_zero.1 ht).resolve_left (Real.exp_ne_zero _)
  refine ⟨hae, fun hc t ht => ?_⟩
  by_contra hne
  have h1 : ∀ᶠ s in nhdsWithin t (Ici t), g s ≠ 0 := (hc t ht).eventually_ne hne
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h1
  have h2 : volume.restrict (Ioi (0 : ℝ)) (Ioo t u) = 0 :=
    measure_mono_null (fun s hs h0 => hsub ⟨hs.1.le, hs.2⟩ h0) (ae_iff.1 hae)
  have h3 : Ioo t u ∩ Ioi 0 = Ioo t u :=
    Set.inter_eq_left.2 fun s hs => lt_of_le_of_lt ht hs.1
  rw [Measure.restrict_apply measurableSet_Ioo, h3, Real.volume_Ioo,
    ENNReal.ofReal_eq_zero] at h2
  exact absurd (mem_Ioi.1 hu) (by linarith)

end PlanarDrift
