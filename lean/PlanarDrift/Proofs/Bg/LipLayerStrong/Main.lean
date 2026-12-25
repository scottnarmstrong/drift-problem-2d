module

public import PlanarDrift.Statements.Bg.Layer
public import PlanarDrift.Proofs.Bg.Whitney.Translation
public import PlanarDrift.Proofs.Bg.Lipschitz.Competitor
public import PlanarDrift.Proofs.Bg.Lipschitz.Increment
public import PlanarDrift.Proofs.Bg.Lipschitz.H10Layer

/-! Target `Bg.LipLayerStrong` (Section 13, §13.3): the energy in the layer of width `t` of the
solution of `-Δw = g dist^{-s}` with zero boundary values, for all `0 ≤ s < 2`. In a chart the
competitor `η (w(·-h) - w)` with a translation upwards by `h`, `|h| = A t`, is admissible, and
`Bg.TranslationCore` bounds the increment of the gradient. In the layer the increment is the
gradient itself. The right side is bounded by the weighted inequality for the competitor. -/

public section

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Gradient

namespace PlanarDrift

open Lip

/-- The bound of the energy in the layer near one point of the boundary. -/
private theorem local_bound {U : Set Plane}
    (hU : IsLipschitzDomain U) {s : ℝ} (hs0 : 0 ≤ s) {K C : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH10 U v p → ∀ t : ℝ, 0 < t →
      IntegrableOn (fun x => infDist x Uᶜ ^ (-s) * v x ^ 2) (layer U t) ∧
      ∫ x in layer U t, infDist x Uᶜ ^ (-s) * v x ^ 2 ≤ K * t ^ (2 - s) * ∫ x in U, ‖p x‖ ^ 2)
    (hC0 : 0 ≤ C) (hC : ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH10 U v p →
      IntegrableOn (fun x => infDist x Uᶜ ^ (-s) * v x ^ 2) U ∧
      ∫ x in U, infDist x Uᶜ ^ (-s) * v x ^ 2 ≤ C * ∫ x in U, ‖p x‖ ^ 2)
    {x e : Plane} {l A : ℝ} {H : Plane → ℝ} (hch : IsChart U x e l A H) {η : Plane → ℝ} {M : ℝ}
    (hη : IsTest univ η) (hM0 : 0 ≤ M) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hη1 : ∀ y ∈ ball x (l / 4), η y = 1) (hηs : tsupport η ⊆ closedBall x (l / 2))
    (hηM : ∀ y, ‖∇ η y‖ ≤ M) (hηL : ∀ y h, η (y + h) - η y ≤ M * ‖h‖)
    {g w : Plane → ℝ} {r : Plane → Plane} (hg : AEStronglyMeasurable g (volume.restrict U))
    (hi : IntegrableOn (fun x => g x ^ 2 * infDist x Uᶜ ^ (-s)) U) (hw : IsH10 U w r)
    (eqn : ∀ φ, IsTest U φ →
      ∫ x in U, ⟪r x, ∇ φ x⟫ = ∫ x in U, g x * infDist x Uᶜ ^ (-s) * φ x)
    {t : ℝ} (ht : 0 < t) (hal : A * t ≤ l / 4) (ha1 : A * t ≤ 1) :
    ∫ y in layer U t ∩ ball x (l / 4), ‖r y‖ ^ 2 ≤
      A * ((2 + 4 * M + 6 * M ^ 2) * C + 4 * √((K * (8 + 2 * M ^ 2) + A ^ 2) * C)) *
        (t ^ (1 - s / 2) * ∫ x in U, g x ^ 2 * infDist x Uᶜ ^ (-s)) := by
  have hUm := hU.isOpen.measurableSet
  have hc := compl_nonempty hU.isBounded
  have hA : 0 < A := zero_lt_one.trans_le hch.one_le
  have hl := hch.pos
  have hta : t ≤ A * t := le_mul_of_one_le_left ht.le hch.one_le
  have hEn : 0 ≤ ∫ x in U, g x ^ 2 * infDist x Uᶜ ^ (-s) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg infDist_nonneg _)
  have hen := energy_le hC0 hC hg hi hw eqn
  have ha0 : 0 < A * t := by positivity
  have hh : ‖(A * t) • e‖ = A * t := by
    rw [norm_smul, hch.norm_e, mul_one, Real.norm_of_nonneg ha0.le]
  have hadm : ∀ y ∈ tsupport η, y - (A * t) • e ∈ U → y ∈ U := fun y hy hyU => by
    have h1 : dist y x ≤ l / 2 := hηs hy
    have h2 : dist (y - (A * t) • e) y = A * t := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hh]
    have h3 := hch.shift_mem ha0.le
      (by linarith [dist_triangle (y - (A * t) • e) y x]) hyU (by rw [sub_add_cancel]; linarith)
    rwa [sub_add_cancel] at h3
  have hv := isH10_competitor hU.isOpen hw hη hadm
  have hWm : MemLp (U.indicator w) 2 volume := (memLp_indicator_iff_restrict hUm).2 hw.memLp
  have hqm : MemLp (U.indicator r) 2 volume :=
    (memLp_indicator_iff_restrict hUm).2 hw.gradMemLp
  have hqQ : ∫ y, ‖U.indicator r y‖ ^ 2 = ∫ x in U, ‖r x‖ ^ 2 := by
    rw [← integral_indicator hUm]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ U <;> simp [hy]
  have hδ := Bg.H10Increment.proof U hU.isOpen w r hw ((A * t) • e)
  rw [hh, ← hqQ] at hδ
  obtain ⟨hBm, hB, hDQ, hDm⟩ := competitor_energy hWm hqm hη.continuous hη01 hη.continuous_gradient
    hηM ha0.le ha1 hδ
  -- the weighted bound of the competitor
  have mp := measurePreserving_sub_right (volume : Measure Plane) ((A * t) • e)
  have hvw := weighted_split hU.isOpen hs0 ht (hC _ _ hv).1
    ((hWm.comp_measurePreserving mp).sub hWm).integrable_sq fun y => by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hη01 y).1 (hη01 y).2)
  have hDU := setIntegral_le_integral (s := U) (hDm.integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun _ => sq_nonneg _)
  have hDU' := hDU.trans hDQ
  rw [hqQ] at hDU' hδ
  have hk := (hK _ _ hv t ht).2
  have hvw' : ∫ y in U, infDist y Uᶜ ^ (-s) *
      (η y * (U.indicator w (y - (A * t) • e) - U.indicator w y)) ^ 2 ≤
      (K * (8 + 2 * M ^ 2) + A ^ 2) * t ^ (2 - s) *
        (C * ∫ x in U, g x ^ 2 * infDist x Uᶜ ^ (-s)) := by
    have h1 := mul_le_mul_of_nonneg_left hDU' (show 0 ≤ K * t ^ (2 - s) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hδ (show 0 ≤ t ^ (-s) by positivity)
    have h3 : t ^ (-s) * ((A * t) ^ 2 * ∫ x in U, ‖r x‖ ^ 2) =
        A ^ 2 * t ^ (2 - s) * ∫ x in U, ‖r x‖ ^ 2 := by
      rw [show 2 - s = -s + (2 : ℕ) by push_cast; ring, Real.rpow_add_natCast ht.ne']
      ring
    have h4 := mul_le_mul_of_nonneg_left hen
      (show 0 ≤ (K * (8 + 2 * M ^ 2) + A ^ 2) * t ^ (2 - s) by positivity)
    refine le_trans ?_ h4
    refine (hvw.trans (add_le_add (hk.trans h1) h2)).trans_eq ?_
    rw [h3]
    ring
  -- the equation, tested with the competitor
  have hpair := pair_le ht hta hEn (by positivity) hC0 hvw'
    (weighted_pair hg hi hv.memLp.aestronglyMeasurable (hC _ _ hv).1).2
  rw [← eqn_isH10 hC hg hi hw.gradMemLp eqn hv] at hpair
  have hinn : ∫ y in U, ⟪r y, η y • (U.indicator r (y - (A * t) • e) - U.indicator r y) +
        (U.indicator w (y - (A * t) • e) - U.indicator w y) • ∇ η y⟫ =
      ∫ y, ⟪U.indicator r y, η y • (U.indicator r (y - (A * t) • e) - U.indicator r y) +
        (U.indicator w (y - (A * t) • e) - U.indicator w y) • ∇ η y⟫ := by
    rw [← integral_indicator hUm]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ U <;> simp [hy]
  rw [hinn] at hpair
  have hcore := Bg.TranslationCore.proof _ _ η M (A * t) _ ((A * t) • e) hqm hBm hη.continuous
    hη01 hM0 ha0 ha1 (fun y => (hηL y _).trans_eq (by rw [hh])) hB hpair
  rw [hqQ] at hcore
  -- in the layer the increment is the gradient
  have hSm : MeasurableSet (layer U t ∩ ball x (l / 4)) :=
    ((isOpen_layer hU.isOpen t).inter isOpen_ball).measurableSet
  have hinci : Integrable (fun y =>
      ‖η y • (U.indicator r (y - (A * t) • e) - U.indicator r y)‖ ^ 2) volume := by
    have := (hDm.sub hBm).integrable_norm_pow two_ne_zero
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply, add_sub_cancel_right]
  have hloc : ∫ y in layer U t ∩ ball x (l / 4), ‖r y‖ ^ 2 ≤
      ∫ y, ‖η y • (U.indicator r (y - (A * t) • e) - U.indicator r y)‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (setIntegral_le_integral
      (s := layer U t ∩ ball x (l / 4)) hinci (ae_of_all _ fun _ => sq_nonneg _))
    exact setIntegral_congr_fun hSm fun y hy => by
      simp [hch.shift_notMem hc hy.2 ht hal hy.1.2, hy.1.1, hη1 y hy.2]
  refine (hloc.trans hcore).trans ?_
  generalize ∫ x in U, g x ^ 2 * infDist x Uᶜ ^ (-s) = E at *
  generalize ∫ x in U, ‖r x‖ ^ 2 = Q at *
  generalize √((K * (8 + 2 * M ^ 2) + A ^ 2) * C) = k at *
  have hk0 : 0 ≤ (2 + 4 * M + 6 * M ^ 2) * C * E := by positivity
  have htt : t ≤ t ^ (1 - s / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht (hta.trans ha1)
      (show 1 - s / 2 ≤ 1 by linarith)
  calc _ ≤ A * t * ((2 + 4 * M + 6 * M ^ 2) * (C * E) + 4 * (t ^ (-(s / 2)) * (E * k))) := by
        gcongr
    _ = A * ((2 + 4 * M + 6 * M ^ 2) * C * E * t + 4 * k * E * t ^ (1 - s / 2)) := by
        rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]; ring
    _ ≤ A * ((2 + 4 * M + 6 * M ^ 2) * C * E * t ^ (1 - s / 2) +
        4 * k * E * t ^ (1 - s / 2)) := by gcongr
    _ = _ := by ring

theorem Bg.LipLayerStrong.proof : Bg.LipLayerStrong.Stmt := by
  intro U hU s hs0 hs2
  obtain ⟨K, hK0, hK⟩ := exists_hardy Bg.LipH10Layer.proof hU hs0 hs2
  obtain ⟨T, hT, hTU⟩ := exists_layer_eq hU.isBounded
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH10 U v p →
      IntegrableOn (fun x => infDist x Uᶜ ^ (-s) * v x ^ 2) U ∧
      ∫ x in U, infDist x Uᶜ ^ (-s) * v x ^ 2 ≤ C * ∫ x in U, ‖p x‖ ^ 2 := by
    refine ⟨K * T ^ (2 - s), by positivity, fun v p h => ?_⟩
    have := hK v p h T hT
    rwa [hTU] at this
  have hdn : ∀ x, 0 ≤ infDist x Uᶜ ^ (-s) := fun x => Real.rpow_nonneg infDist_nonneg _
  let α := {a : (Plane → ℝ) × (Plane → ℝ) × (Plane → Plane) //
    AEStronglyMeasurable a.1 (volume.restrict U) ∧
    IntegrableOn (fun x => a.1 x ^ 2 * infDist x Uᶜ ^ (-s)) U ∧ IsH10 U a.2.1 a.2.2 ∧
    ∀ φ, IsTest U φ →
      ∫ x in U, ⟪a.2.2 x, ∇ φ x⟫ = ∫ x in U, a.1 x * infDist x Uᶜ ^ (-s) * φ x}
  have hE0 : ∀ g : Plane → ℝ, 0 ≤ ∫ x in U, g x ^ 2 * infDist x Uᶜ ^ (-s) := fun g =>
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hdn x)
  have hex := Lip.exists_layer_bound (α := α) hU.isBounded
    (F := fun a x => ‖a.1.2.2 x‖ ^ 2)
    (N := fun a t => t ^ (1 - s / 2) * ∫ x in U, a.1.1 x ^ 2 * infDist x Uᶜ ^ (-s))
    (fun _ _ => sq_nonneg _)
    (fun a => a.2.2.2.1.gradMemLp.integrable_norm_pow two_ne_zero)
    (fun a t ht => mul_nonneg (by positivity) (hE0 _))
  refine (hex ?_ ?_).elim fun C' hC' => ?_
  rotate_left 2
  · refine ⟨C', fun g w r hg hi hw eqn t ht => ?_⟩
    rw [mul_assoc]
    exact hC' ⟨(g, w, r), hg, hi, hw, eqn⟩ t ht
  · intro x hx
    obtain ⟨e, l, A, H, hch⟩ := Lip.exists_isChart hU hx
    have hl := hch.pos
    have hA : 0 < A := zero_lt_one.trans_le hch.one_le
    obtain ⟨η, M, hη, hM0, hη01, hη1, hηs, hηM, hηL⟩ := exists_cutoff x hl
    refine ⟨l / 4, by linarith, min (l / 4) 1 / A, by positivity,
      A * ((2 + 4 * M + 6 * M ^ 2) * C + 4 * √((K * (8 + 2 * M ^ 2) + A ^ 2) * C)), ?_⟩
    rintro ⟨⟨g, w, r⟩, hg, hi, hw, eqn⟩ t ht htl
    dsimp only at hg hi hw eqn ⊢
    rw [lt_div_iff₀ hA, mul_comm, lt_min_iff] at htl
    obtain ⟨hal, ha1⟩ := htl
    exact local_bound hU hs0 hK0 hK hC0 hC hch hη hM0 hη01 hη1 hηs hηM hηL hg hi hw
      eqn ht hal.le ha1.le
  · intro τ hτ
    refine ⟨C / τ ^ (1 - s / 2), ?_⟩
    rintro ⟨⟨g, w, r⟩, hg, hi, hw, eqn⟩ t ht
    dsimp only at hg hi hw eqn ⊢
    refine (energy_le hC0 hC hg hi hw eqn).trans ?_
    have h1 : 1 ≤ t ^ (1 - s / 2) / τ ^ (1 - s / 2) := by
      rw [one_le_div (by positivity)]
      exact Real.rpow_le_rpow hτ.le ht (by linarith)
    calc _ ≤ (C * ∫ x in U, g x ^ 2 * infDist x Uᶜ ^ (-s)) *
          (t ^ (1 - s / 2) / τ ^ (1 - s / 2)) :=
          le_mul_of_one_le_right (mul_nonneg hC0 (hE0 g)) h1
      _ = _ := by ring

end PlanarDrift
