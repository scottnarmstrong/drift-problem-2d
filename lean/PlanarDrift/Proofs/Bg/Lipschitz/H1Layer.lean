module

public import PlanarDrift.Proofs.Bg.Lipschitz.Column

/-! Target `Bg.LipH1Layer`, node `b.lip.h1layer` (§8.2). In a chart the vertical lines meet
the layer of width `t` in sets of length at most `A t`, and the translations upwards of a compact
part of the layer stay in a compact subset of `U`. -/

public section

open MeasureTheory Set Metric Filter Topology

namespace PlanarDrift

open Lip

theorem Bg.LipH1Layer.proof : Bg.LipH1Layer.Stmt := by
  intro U hU
  have hc := compl_nonempty hU.isBounded
  let α := {a : (Plane → ℝ) × (Plane → Plane) // IsH1 U a.1 a.2}
  have hi : ∀ a : α, IntegrableOn (fun x => a.1.1 x ^ 2) U := fun a => a.2.memLp.integrable_sq
  have hi' : ∀ a : α, IntegrableOn (fun x => ‖a.1.2 x‖ ^ 2) U := fun a =>
    a.2.gradMemLp.integrable_norm_pow two_ne_zero
  have hN : ∀ a : α, 0 ≤ ∫ x in U, (a.1.1 x ^ 2 + ‖a.1.2 x‖ ^ 2) := fun a =>
    integral_nonneg fun _ => by positivity
  have h1 : ∀ a : α, ∫ x in U, a.1.1 x ^ 2 ≤ ∫ x in U, (a.1.1 x ^ 2 + ‖a.1.2 x‖ ^ 2) := fun a =>
    integral_mono (hi a) ((hi a).add (hi' a)) fun x => le_add_of_nonneg_right (sq_nonneg _)
  have h2 : ∀ a : α, ∫ x in U, ‖a.1.2 x‖ ^ 2 ≤ ∫ x in U, (a.1.1 x ^ 2 + ‖a.1.2 x‖ ^ 2) :=
    fun a => integral_mono (hi' a) ((hi a).add (hi' a)) fun x =>
      le_add_of_nonneg_left (sq_nonneg _)
  have hex := exists_layer_bound (α := α) hU.isBounded
    (F := fun a x => a.1.1 x ^ 2)
    (N := fun a t => t * ∫ x in U, (a.1.1 x ^ 2 + ‖a.1.2 x‖ ^ 2))
    (fun _ _ => sq_nonneg _) hi (fun a t ht => mul_nonneg ht.le (hN a))
  refine (hex ?_ ?_).elim fun C hC => ?_
  rotate_left 2
  · refine ⟨C, fun g p h t ht => ?_⟩
    rw [mul_assoc]
    exact hC ⟨(g, p), h⟩ t ht
  · intro x hx
    obtain ⟨e, l, A, H, hch⟩ := exists_isChart hU hx
    have hl := hch.pos
    have hA : 0 < A := zero_lt_one.trans_le hch.one_le
    refine ⟨l / 4, by linarith, l / 4, by linarith, A * (2 / (l / 4) + 2 * (l / 4)),
      fun a t ht htl => ?_⟩
    have hSo : IsOpen (layer U t ∩ ball x (l / 4)) := (isOpen_layer hU.isOpen t).inter isOpen_ball
    obtain ⟨F, hF, hFS, hFU, hFm⟩ := hSo.exists_iUnion_isClosed
    have hSU : layer U t ∩ ball x (l / 4) ⊆ U := inter_subset_left.trans (sep_subset _ _)
    have hlim := tendsto_setIntegral_of_monotone (μ := volume) (f := fun y => a.1.1 y ^ 2)
      (fun n => (hF n).measurableSet) hFm (by rw [hFU]; exact (hi a).mono_set hSU)
    rw [hFU] at hlim
    refine le_of_tendsto' hlim fun n => ?_
    have hK : IsCompact (F n) := isCompact_of_isClosed_isBounded (hF n)
      (hU.isBounded.subset ((hFS n).trans hSU))
    have hW : IsCompact ((fun q : Plane × ℝ => q.1 + q.2 • e) '' (F n ×ˢ Icc 0 (l / 4))) :=
      (hK.prod isCompact_Icc).image (by fun_prop)
    have hWU : (fun q : Plane × ℝ => q.1 + q.2 • e) '' (F n ×ˢ Icc 0 (l / 4)) ⊆ U := by
      rintro _ ⟨⟨y, τ⟩, ⟨hy, hτ⟩, rfl⟩
      have hyx : dist y x < l / 4 := (hFS n hy).2
      refine hch.shift_mem hτ.1 (by linarith) (hSU (hFS n hy)) ?_
      have h3 : dist (y + τ • e) y ≤ l / 4 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hch.norm_e, mul_one,
          Real.norm_of_nonneg hτ.1]
        exact hτ.2
      linarith [dist_triangle (y + τ • e) y x]
    have hth : ∀ y, volume {τ : ℝ | y - τ • e ∈ F n} ≤ ENNReal.ofReal (A * t) := fun y => by
      have hs : {τ : ℝ | y - τ • e ∈ F n} ⊆ Ioo (H y - A * t) (H y) := fun τ hτ => by
        have h3 := hFS n hτ
        have h4 : H (y - τ • e) = H y - τ := by
          rw [sub_eq_add_neg, ← neg_smul, hch.shift, sub_eq_add_neg]
        have h5 := (hch.mem_iff _ ((mem_ball.1 h3.2).trans (by linarith))).1 (hSU h3)
        have h6 := hch.height_lt hc h3.2 htl.le h3.1.2
        rw [h4] at h5 h6
        exact ⟨by linarith, by linarith⟩
      refine (measure_mono hs).trans_eq ?_
      rw [Real.volume_Ioo, sub_sub_cancel]
    have hcol := isH1_column_le hU.isOpen a.2 (hF n).measurableSet hW hWU hch.norm_e
      (ℓ := l / 4) (by positivity) (by positivity) (fun y hy τ hτ => ⟨(y, τ), ⟨hy, hτ⟩, rfl⟩) hth
    refine hcol.trans ?_
    have b1 := (setIntegral_mono_set (hi a) (ae_of_all _ fun _ => sq_nonneg _)
      hWU.eventuallyLE).trans (h1 a)
    have b2 := (setIntegral_mono_set (hi' a) (ae_of_all _ fun _ => sq_nonneg _)
      hWU.eventuallyLE).trans (h2 a)
    calc _ ≤ A * t * (2 / (l / 4) * (∫ x in U, (a.1.1 x ^ 2 + ‖a.1.2 x‖ ^ 2)) +
          2 * (l / 4) * ∫ x in U, (a.1.1 x ^ 2 + ‖a.1.2 x‖ ^ 2)) := by
          gcongr
          exacts [b1, b2]
      _ = _ := by ring
  · intro τ hτ
    refine ⟨1 / τ, fun a t ht => (h1 a).trans ?_⟩
    calc _ ≤ (t / τ) * ∫ x in U, (a.1.1 x ^ 2 + ‖a.1.2 x‖ ^ 2) :=
          le_mul_of_one_le_left (hN a) ((one_le_div hτ).2 ht)
      _ = _ := by ring

end PlanarDrift
