module

public import PlanarDrift.Proofs.Bg.Spaces.Facts

/-! For the target `Bg.WeakPotential`, node `b.h1` (§6.2): the gradients of the functions in `H¹`
of a square form a closed subspace of `L²`, by Poincaré's inequality for the difference to the
mean. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.Spaces

/-- A limit in `L²` of gradients on a square is a gradient. -/
theorem exists_isH1_of_tendsto {z : Plane} {l : ℝ} (hl : 0 < l)
    {v : ℕ → Plane → ℝ} {G : ℕ → Plane → Plane} {F : Plane → Plane}
    (hv : ∀ n, IsH1 (openSquare z l) (v n) (G n))
    (hF : MemLp F 2 (volume.restrict (openSquare z l)))
    (h : Tendsto (fun n => eLpNorm (fun x => G n x - F x) 2 (volume.restrict (openSquare z l)))
      atTop (𝓝 0)) : ∃ u, IsH1 (openSquare z l) u F := by
  have hfin : IsFiniteMeasure (volume.restrict (openSquare z l)) := isFiniteMeasure_openSquare z l
  obtain ⟨C, hC, H⟩ := Bg.Poincare.proof
  set μ := volume.restrict (openSquare z l) with hμ
  set w : ℕ → Plane → ℝ := fun n x => v n x - ⨍ y in openSquare z l, v n y with hw
  have hwH : ∀ n, IsH1 (openSquare z l) (w n) (G n) := fun n => by
    have h1 := (hv n).sub (IsH1.const (⨍ y in openSquare z l, v n y))
    rw [sub_zero] at h1
    exact h1
  have hle : ∀ n m, ‖(hwH n).memLp.toLp (w n) - (hwH m).memLp.toLp (w m)‖ ≤
      √(C * l ^ 2) * ‖(hv n).gradMemLp.toLp (G n) - (hv m).gradMemLp.toLp (G m)‖ := fun n m => by
    have h1 := (H z l hl _ _).2 ((hv n).sub (hv m))
    have havg : ⨍ y in openSquare z l, (v n - v m) y =
        (⨍ y in openSquare z l, v n y) - ⨍ y in openSquare z l, v m y := by
      rw [average_eq, average_eq, average_eq, ← smul_sub]
      congr 1
      exact integral_sub ((hv n).memLp.integrable one_le_two) ((hv m).memLp.integrable one_le_two)
    have h2 : ∫ x in openSquare z l, ((v n - v m) x - ⨍ y in openSquare z l, (v n - v m) y) ^ 2 =
        ‖(hwH n).memLp.toLp (w n) - (hwH m).memLp.toLp (w m)‖ ^ 2 := by
      rw [← MemLp.toLp_sub, norm_toLp_sq, havg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hw, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      ring
    have h3 : ∫ x in openSquare z l, ‖(G n - G m) x‖ ^ 2 =
        ‖(hv n).gradMemLp.toLp (G n) - (hv m).gradMemLp.toLp (G m)‖ ^ 2 := by
      rw [← MemLp.toLp_sub, norm_toLp_sq]
    rw [h2, h3] at h1
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  have hGc : CauchySeq fun n => (hv n).gradMemLp.toLp (G n) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G (fun n => (hv n).gradMemLp) F hF).2 h).cauchySeq
  have hwc : CauchySeq fun n => (hwH n).memLp.toLp (w n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hGc ⊢
    have h4 := hGc.const_mul (√(C * l ^ 2))
    rw [mul_zero] at h4
    refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) h4
    rw [dist_eq_norm, dist_eq_norm]
    exact hle q.1 q.2
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hwc
  have hu' : Tendsto (fun n => (hwH n).memLp.toLp (w n)) atTop
      (𝓝 ((Lp.memLp u).toLp u)) := by rwa [Lp.toLp_coeFn]
  exact ⟨u, IsH1.of_tendsto hwH (Lp.memLp u) hF
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' w (fun n => (hwH n).memLp) u (Lp.memLp u)).1 hu') h⟩

end PlanarDrift.Spaces
