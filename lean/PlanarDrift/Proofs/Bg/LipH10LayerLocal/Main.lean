module

public import PlanarDrift.Statements.Bg.Layer
public import PlanarDrift.Proofs.Bg.Lipschitz.Charts
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Bg.LipH10LayerLocal.Shift

/-! Target `Bg.LipH10LayerLocal`, background for §13.3. In a chart the translation downwards by
`A t` takes the layer of width `t` out of the domain, and the segments stay in the layer of width
`(1 + A) t`. Finitely many charts give the bound for small `t`; for large `t` the layer on the right
side is `U`, and Poincaré's inequality is enough. -/

public section

open MeasureTheory Set Metric Filter

namespace PlanarDrift

namespace LipH10LayerLocal

open Lip

private theorem layer_mono (U : Set Plane) {s t : ℝ} (h : s ≤ t) : layer U s ⊆ layer U t :=
  fun _ hx => ⟨hx.1, hx.2.trans_le h⟩

private theorem energy_mono {U A B : Set Plane} {v : Plane → ℝ} {p : Plane → Plane}
    (h : IsH10 U v p) (hAB : A ⊆ B) (hB : B ⊆ U) :
    ∫ x in A, ‖p x‖ ^ 2 ≤ ∫ x in B, ‖p x‖ ^ 2 :=
  setIntegral_mono_set ((h.gradMemLp.integrable_norm_pow two_ne_zero).mono_measure
    (Measure.restrict_mono_set _ hB)) (ae_of_all _ fun _ => sq_nonneg _) hAB.eventuallyLE

/-- The bound in the set `V`, for small widths. -/
private def Good (U V : Set Plane) (τ C K : ℝ) : Prop :=
  ∀ (v : Plane → ℝ) (p : Plane → Plane), IsH10 U v p → ∀ t : ℝ, 0 < t → t < τ →
    ∫ y in layer U t ∩ V, v y ^ 2 ≤ C * t ^ 2 * ∫ y in layer U (K * t), ‖p y‖ ^ 2

private theorem good_chart {U : Set Plane} (hU : IsLipschitzDomain U) {x e : Plane} {l A : ℝ}
    {H : Plane → ℝ} (hch : IsChart U x e l A H) :
    Good U (ball x (l / 4)) (l / 4 / A) (A ^ 2) (A + 1) := by
  intro v p h t ht htl
  have hA : 0 < A := zero_lt_one.trans_le hch.one_le
  have hAt : A * t ≤ l / 4 := by rw [lt_div_iff₀ hA] at htl; linarith
  have hAt0 : 0 < A * t := mul_pos hA ht
  have hn : ‖(A * t) • e‖ = A * t := by
    rw [norm_smul, hch.norm_e, mul_one, Real.norm_of_nonneg hAt0.le]
  have h0 : ∀ y ∈ layer U t ∩ ball x (l / 4), y - (A * t) • e ∉ U := fun y hy =>
    hch.shift_notMem (compl_nonempty hU.isBounded) hy.2 ht hAt hy.1.2
  have key := setIntegral_sq_le h ((isOpen_layer hU.isOpen t).inter isOpen_ball).measurableSet
    (isOpen_layer hU.isOpen ((A + 1) * t)).measurableSet
    (inter_subset_left.trans (sep_subset _ _)) (sep_subset _ _) h0 fun y hy s hs hsU => by
      refine ⟨hsU, (infDist_le_dist_of_mem (h0 y hy)).trans_lt ?_⟩
      have e1 : y - s • (A * t) • e - (y - (A * t) • e) = (1 - s) • (A * t) • e := by
        rw [sub_smul, one_smul]; abel
      rw [dist_eq_norm, e1, norm_smul, hn, Real.norm_of_nonneg (by linarith [hs.2])]
      nlinarith [mul_pos hs.1 hAt0]
  rwa [hn, mul_pow] at key

private theorem Good.union {U V V' : Set Plane} {τ τ' C C' K K' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (h : Good U V τ C K) (h' : Good U V' τ' C' K') :
    Good U (V ∪ V') (min τ τ') (C + C') (max K K') := by
  intro v p hv t ht htt
  have hi : ∀ W, IntegrableOn (fun y => v y ^ 2) (layer U t ∩ W) := fun W =>
    IntegrableOn.mono_set hv.memLp.integrable_sq (inter_subset_left.trans (sep_subset _ _))
  have h3 : ∫ y in layer U t ∩ (V ∪ V'), v y ^ 2 ≤
      (∫ y in layer U t ∩ V, v y ^ 2) + ∫ y in layer U t ∩ V', v y ^ 2 := by
    rw [← integral_add_measure (hi V) (hi V'), inter_union_distrib_left]
    exact integral_mono_measure (Measure.restrict_union_le _ _)
      (Eventually.of_forall fun _ => sq_nonneg _) (Integrable.add_measure (hi V) (hi V'))
  have h1 := (h v p hv t ht (htt.trans_le (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_left (energy_mono hv (layer_mono U (mul_le_mul_of_nonneg_right
      (le_max_left K K') ht.le)) (sep_subset _ _)) (by positivity))
  have h2 := (h' v p hv t ht (htt.trans_le (min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_left (energy_mono hv (layer_mono U (mul_le_mul_of_nonneg_right
      (le_max_right K K') ht.le)) (sep_subset _ _)) (by positivity))
  linarith

/-- The bound in the layer for small widths. -/
private theorem exists_small {U : Set Plane} (hU : IsLipschitzDomain U) :
    ∃ τ > 0, ∃ C K : ℝ, 0 ≤ C ∧ Good U univ τ C K := by
  have hb := hU.isBounded
  have hK : IsCompact (frontier U) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hb.closure.subset frontier_subset_closure)
  have key : ∃ V, IsOpen V ∧ frontier U ⊆ V ∧ ∃ τ > 0, ∃ C K : ℝ, 0 ≤ C ∧ Good U V τ C K := by
    refine hK.induction_on (p := fun s => ∃ V, IsOpen V ∧ s ⊆ V ∧ ∃ τ > 0, ∃ C K : ℝ,
      0 ≤ C ∧ Good U V τ C K) ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, le_rfl, 1, one_pos, 0, 1, le_rfl, fun v p _ t _ _ => by simp⟩
    · rintro s s' hs ⟨V, hV, hsV, h⟩
      exact ⟨V, hV, hs.trans hsV, h⟩
    · rintro s s' ⟨V, hV, hsV, τ, hτ, C, K, hC, h⟩ ⟨V', hV', hsV', τ', hτ', C', K', hC', h'⟩
      exact ⟨V ∪ V', hV.union hV', union_subset_union hsV hsV', _, lt_min hτ hτ', _, _,
        add_nonneg hC hC', h.union hC hC' h'⟩
    · intro x hx
      obtain ⟨e, l, A, H, hch⟩ := exists_isChart hU hx
      have hl := hch.pos
      have hA : 0 < A := zero_lt_one.trans_le hch.one_le
      exact ⟨ball x (l / 4), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)),
        ball x (l / 4), isOpen_ball, le_rfl, _, by positivity, _, _, sq_nonneg A,
        good_chart hU hch⟩
  obtain ⟨V, hV, hUV, τ, hτ, C, K, hC, h⟩ := key
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open hV hUV
  refine ⟨min τ δ, lt_min hτ hδ, C, K, hC, fun v p hv t ht htt => ?_⟩
  have e : layer U t ∩ V = layer U t := inter_eq_left.2 fun y hy => by
    obtain ⟨z, hz, hyz⟩ := exists_mem_frontier_infDist_compl_eq_dist hy.1
      (nonempty_compl.1 (compl_nonempty hb))
    exact hδV (mem_thickening_iff.2 ⟨z, hz, hyz ▸ hy.2.trans (htt.trans_le (min_le_right _ _))⟩)
  have h2 := h v p hv t ht (htt.trans_le (min_le_left _ _))
  rwa [e, ← inter_univ (layer U t)] at h2

end LipH10LayerLocal

open LipH10LayerLocal Lip in
theorem Bg.LipH10LayerLocal.proof : Bg.LipH10LayerLocal.Stmt := by
  intro U hU
  obtain ⟨τ, hτ, C, K, hC, h⟩ := exists_small hU
  obtain ⟨T, hT, hTU⟩ := exists_layer_eq hU.isBounded
  obtain ⟨R, hR, hUR⟩ := Spaces.exists_subset_openSquare hU.isBounded
  obtain ⟨P, hP, hPoin⟩ := Bg.Poincare.proof
  have hD : 0 ≤ P * R ^ 2 / τ ^ 2 := by positivity
  refine ⟨C + P * R ^ 2 / τ ^ 2 + 1, max (max K 1) (T / τ), by positivity,
    (le_max_right _ _).trans (le_max_left _ _), fun v p hv t ht => ?_⟩
  have hE : ∀ s : Set Plane, 0 ≤ ∫ x in s, ‖p x‖ ^ 2 := fun s => integral_nonneg fun _ =>
    sq_nonneg _
  rcases lt_or_ge t τ with h1 | h1
  · have h2 := h v p hv t ht h1
    rw [inter_univ] at h2
    refine h2.trans (mul_le_mul (by gcongr; linarith) (energy_mono hv (layer_mono U ?_)
      (sep_subset _ _)) (hE _) (by positivity))
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) ht.le
  · have hTt : T ≤ max (max K 1) (T / τ) * t := by
      calc T = T / τ * τ := by field_simp
        _ ≤ _ := mul_le_mul (le_max_right _ _) h1 hτ.le (by positivity)
    have hUe : layer U (max (max K 1) (T / τ) * t) = U :=
      (sep_subset _ _).antisymm (hTU.symm.subset.trans (layer_mono U hTt))
    have h3 : 1 ≤ t ^ 2 / τ ^ 2 := by
      rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hτ.le h1 2
    rw [show {x ∈ U | infDist x Uᶜ < max (max K 1) (T / τ) * t} = U from hUe]
    calc ∫ x in {x ∈ U | infDist x Uᶜ < t}, v x ^ 2
        ≤ ∫ x in U, v x ^ 2 := setIntegral_mono_set hv.memLp.integrable_sq
          (ae_of_all _ fun _ => sq_nonneg _) (sep_subset _ _).eventuallyLE
      _ ≤ P * R ^ 2 * ∫ x in U, ‖p x‖ ^ 2 := (hPoin 0 R hR v p).1 U hU.isOpen hUR hv
      _ ≤ (P * R ^ 2 * ∫ x in U, ‖p x‖ ^ 2) * (t ^ 2 / τ ^ 2) :=
          le_mul_of_one_le_right (mul_nonneg (by positivity) (hE _)) h3
      _ = P * R ^ 2 / τ ^ 2 * t ^ 2 * ∫ x in U, ‖p x‖ ^ 2 := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (hE _)
          gcongr
          linarith

end PlanarDrift
