module

public import PlanarDrift.Proofs.Bg.Lipschitz.Energy
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Bounds for the competitor `η (W(·-h) - W)` in the proof of `Bg.LipLayer` (§8.2): the
cutoff function, the energy, and the integral with the weight `dist^{-s}`. -/

public section

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Gradient

namespace PlanarDrift.Lip

/-- A cutoff function of a chart, with a bound for its gradient. -/
theorem exists_cutoff (x : Plane) {l : ℝ} (hl : 0 < l) : ∃ (η : Plane → ℝ) (M : ℝ),
    IsTest univ η ∧ 0 ≤ M ∧ (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧ (∀ y ∈ ball x (l / 4), η y = 1) ∧
    tsupport η ⊆ closedBall x (l / 2) ∧ (∀ y, ‖∇ η y‖ ≤ M) ∧
    ∀ y h, η (y + h) - η y ≤ M * ‖h‖ := by
  let b : ContDiffBump x := ⟨l / 4, l / 2, by linarith, by linarith⟩
  have ht : IsTest univ b := ⟨b.contDiff, b.hasCompactSupport, subset_univ _⟩
  obtain ⟨M, hM⟩ := ht.continuous_gradient.bounded_above_of_compact_support
    ht.hasCompactSupport_gradient
  refine ⟨b, M, ht, (norm_nonneg _).trans (hM x), fun y => ⟨b.nonneg, b.le_one⟩,
    fun y hy => b.one_of_mem_closedBall (ball_subset_closedBall hy), b.tsupport_eq.subset, hM,
    fun y h => ?_⟩
  have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := b) (C := M)
    (fun z _ => ht.differentiable z) (fun z _ => by
      have := hM z
      rwa [gradient, LinearIsometryEquiv.norm_map] at this) (mem_univ y) (mem_univ (y + h))
  rw [add_sub_cancel_left] at h1
  exact (le_abs_self _).trans h1

private theorem norm_sq_add_le (a b c : Plane) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ‖η • (a - b) + c‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  have e1 : ‖η • (a - b) + c‖ ≤ (‖a‖ + ‖b‖) + ‖c‖ := by
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (norm_sub_le _ _)
  have e2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ + ‖b‖ - ‖c‖)]

/-- The energy of the competitor: `q` is the gradient of `W` and `G` that of the cutoff. -/
theorem competitor_energy {W η : Plane → ℝ} {q G : Plane → Plane} {M a : ℝ} {h : Plane}
    (hW : MemLp W 2 volume) (hq : MemLp q 2 volume) (hη : Continuous η)
    (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) (hG : Continuous G) (hGM : ∀ y, ‖G y‖ ≤ M)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hδ : ∫ y, (W (y - h) - W y) ^ 2 ≤ a ^ 2 * ∫ y, ‖q y‖ ^ 2) :
    MemLp (fun y => (W (y - h) - W y) • G y) 2 volume ∧
    ∫ y, ‖(W (y - h) - W y) • G y‖ ^ 2 ≤ (M * a) ^ 2 * ∫ y, ‖q y‖ ^ 2 ∧
    ∫ y, ‖η y • (q (y - h) - q y) + (W (y - h) - W y) • G y‖ ^ 2 ≤
      (8 + 2 * M ^ 2) * ∫ y, ‖q y‖ ^ 2 ∧
    MemLp (fun y => η y • (q (y - h) - q y) + (W (y - h) - W y) • G y) 2 volume := by
  have mp := measurePreserving_sub_right (volume : Measure Plane) h
  have hδm : MemLp (fun y => W (y - h) - W y) 2 volume := (hW.comp_measurePreserving mp).sub hW
  have hq' : MemLp (fun y => q (y - h)) 2 volume := hq.comp_measurePreserving mp
  have hBm : MemLp (fun y => (W (y - h) - W y) • G y) 2 volume :=
    hδm.of_le_mul (c := M) (hδm.aestronglyMeasurable.smul hG.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hGM y) (norm_nonneg _))
  have hB : ∫ y, ‖(W (y - h) - W y) • G y‖ ^ 2 ≤ (M * a) ^ 2 * ∫ y, ‖q y‖ ^ 2 := by
    calc _ ≤ ∫ y, M ^ 2 * (W (y - h) - W y) ^ 2 := by
          refine integral_mono (hBm.integrable_norm_pow two_ne_zero)
            (hδm.integrable_sq.const_mul _) fun y => ?_
          dsimp only
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
          gcongr
          exact hGM y
      _ = M ^ 2 * ∫ y, (W (y - h) - W y) ^ 2 := integral_const_mul _ _
      _ ≤ M ^ 2 * (a ^ 2 * ∫ y, ‖q y‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hDm : MemLp (fun y => η y • (q (y - h) - q y) + (W (y - h) - W y) • G y) 2 volume := by
    refine MemLp.add (f := fun y => η y • (q (y - h) - q y)) ?_ hBm
    refine (hq'.sub hq).of_le (hη.aestronglyMeasurable.smul (hq'.sub hq).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hη01 y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη01 y).2
  refine ⟨hBm, hB, ?_, hDm⟩
  have i1 : Integrable (fun y => 4 * ‖q (y - h)‖ ^ 2) volume :=
    (hq'.integrable_norm_pow two_ne_zero).const_mul 4
  have i2 : Integrable (fun y => 4 * ‖q y‖ ^ 2) volume :=
    (hq.integrable_norm_pow two_ne_zero).const_mul 4
  have i3 : Integrable (fun y => 2 * ‖(W (y - h) - W y) • G y‖ ^ 2) volume :=
    (hBm.integrable_norm_pow two_ne_zero).const_mul 2
  have i12 : Integrable (fun y => 4 * ‖q (y - h)‖ ^ 2 + 4 * ‖q y‖ ^ 2) volume := i1.add i2
  have hs : ∫ y, ‖q (y - h)‖ ^ 2 = ∫ y, ‖q y‖ ^ 2 :=
    integral_sub_right_eq_self (fun y => ‖q y‖ ^ 2) h
  have hQ : 0 ≤ ∫ y, ‖q y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  calc _ ≤ ∫ y, (4 * ‖q (y - h)‖ ^ 2 + 4 * ‖q y‖ ^ 2 + 2 * ‖(W (y - h) - W y) • G y‖ ^ 2) :=
        integral_mono (hDm.integrable_norm_pow two_ne_zero) (i12.add i3)
          fun y => norm_sq_add_le _ _ _ (hη01 y).1 (hη01 y).2
    _ = 4 * (∫ y, ‖q y‖ ^ 2) + 4 * (∫ y, ‖q y‖ ^ 2) +
        2 * ∫ y, ‖(W (y - h) - W y) • G y‖ ^ 2 := by
        rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
          integral_const_mul, hs]
    _ ≤ _ := by
        have : (M * a) ^ 2 * (∫ y, ‖q y‖ ^ 2) ≤ M ^ 2 * ∫ y, ‖q y‖ ^ 2 := by
          rw [mul_pow]
          gcongr
          exact mul_le_of_le_one_right (sq_nonneg M) (pow_le_one₀ ha0 ha1)
        linarith

/-- The integral with the weight: in the layer of width `t` and outside it. -/
theorem weighted_split {U : Set Plane} (hU : IsOpen U) {s t : ℝ} (hs0 : 0 ≤ s) (ht : 0 < t)
    {v δ : Plane → ℝ} (hv : IntegrableOn (fun y => infDist y Uᶜ ^ (-s) * v y ^ 2) U)
    (hδ : Integrable (fun y => δ y ^ 2) volume) (hle : ∀ y, v y ^ 2 ≤ δ y ^ 2) :
    ∫ y in U, infDist y Uᶜ ^ (-s) * v y ^ 2 ≤
      (∫ y in layer U t, infDist y Uᶜ ^ (-s) * v y ^ 2) + t ^ (-s) * ∫ y, δ y ^ 2 := by
  have hLm := (isOpen_layer hU t).measurableSet
  have hsub : layer U t ⊆ U := sep_subset _ _
  have hsplit := setIntegral_union (disjoint_sdiff_right (s := layer U t) (t := U))
    (hU.measurableSet.diff hLm) (hv.mono_set hsub) (hv.mono_set sdiff_subset)
  rw [union_sdiff_cancel hsub] at hsplit
  rw [hsplit]
  refine add_le_add_right ?_ _
  calc _ ≤ ∫ y in U \ layer U t, t ^ (-s) * δ y ^ 2 := by
        refine setIntegral_mono_on (hv.mono_set sdiff_subset)
          (hδ.const_mul _).integrableOn (hU.measurableSet.diff hLm) fun y hy => ?_
        have hd : t ≤ infDist y Uᶜ := not_lt.1 fun h => hy.2 ⟨hy.1, h⟩
        exact mul_le_mul (Real.rpow_le_rpow_of_nonpos ht hd (neg_nonpos.2 hs0)) (hle y)
          (sq_nonneg _) (by positivity)
    _ ≤ ∫ y, t ^ (-s) * δ y ^ 2 :=
        setIntegral_le_integral (hδ.const_mul _) (ae_of_all _ fun y => by positivity)
    _ = _ := integral_const_mul _ _

/-- The arithmetic of the right side `√E √(∫ dist^{-s} v²)` of the equation. -/
theorem pair_le {s t a E K C X Y : ℝ} (ht : 0 < t) (hta : t ≤ a) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hX : X ≤ K * t ^ (2 - s) * (C * E)) (hY : |Y| ≤ √E * √X) :
    -(a * (t ^ (-(s / 2)) * (E * √(K * C)))) ≤ Y := by
  have h3 : √X ≤ √(K * C) * √E * t ^ (1 - s / 2) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ t ^ (1 - s / 2)),
      ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt (hX.trans_eq ?_)
    have e1 : (t ^ (1 - s / 2)) ^ 2 = t ^ (2 - s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
    rw [e1]
    ring
  have h4 := hY.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
  have h5 : √E * (√(K * C) * √E * t ^ (1 - s / 2)) = E * √(K * C) * t ^ (1 - s / 2) := by
    rw [show √E * (√(K * C) * √E * t ^ (1 - s / 2)) =
      (√E * √E) * √(K * C) * t ^ (1 - s / 2) by ring, Real.mul_self_sqrt hE]
  have h6 : t ^ (1 - s / 2) ≤ a * t ^ (-(s / 2)) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]; gcongr
  have h7 : E * √(K * C) * t ^ (1 - s / 2) ≤ a * (t ^ (-(s / 2)) * (E * √(K * C))) := by
    calc _ ≤ E * √(K * C) * (a * t ^ (-(s / 2))) := by gcongr
      _ = _ := by ring
  rw [h5] at h4
  linarith [(abs_le.1 h4).1]

end PlanarDrift.Lip
