module

public import PlanarDrift.Defs.Sobolev

/-! Charts of a Lipschitz domain and the reduction of a bound in the boundary layer to charts, for
the targets of `Statements/Bg/Lipschitz.lean` (§8.2). A chart is used only through the height
above the graph: it grows with slope one in a fixed direction and is Lipschitz. -/

public section

open MeasureTheory Set Metric Topology Filter

namespace PlanarDrift.Lip

/-- The layer of width `t` at the boundary of `U`. -/
abbrev layer (U : Set Plane) (t : ℝ) : Set Plane := {x ∈ U | infDist x Uᶜ < t}

/-- A chart at `x`: the function `H` is the height above the graph and `e` points upwards. -/
structure IsChart (U : Set Plane) (x e : Plane) (l A : ℝ) (H : Plane → ℝ) : Prop where
  pos : 0 < l
  one_le : 1 ≤ A
  norm_e : ‖e‖ = 1
  mem_iff : ∀ y, dist y x < l → (y ∈ U ↔ 0 < H y)
  shift : ∀ y t, H (y + t • e) = H y + t
  lip : ∀ y z, H y - H z ≤ A * dist y z

theorem exists_isChart {U : Set Plane} (hU : IsLipschitzDomain U) {x : Plane}
    (hx : x ∈ frontier U) : ∃ e l A H, IsChart U x e l A H := by
  obtain ⟨O, l, L, γ, hl, hγ, h⟩ := hU.graph x hx
  refine ⟨O.symm (EuclideanSpace.single 1 1), l, 1 + L,
    fun y => O (y - x) 1 - γ (O (y - x) 0), hl, by simp, by simp, fun y hy => ?_,
    fun y t => ?_, fun y z => ?_⟩
  · rw [h y hy, sub_pos]
  · have e : y + t • O.symm (EuclideanSpace.single 1 1) - x =
        (y - x) + t • O.symm (EuclideanSpace.single 1 1) := by abel
    simp only [e, map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]
    simp
    ring
  · have hd (i : Fin 2) : |O (y - x) i - O (z - x) i| ≤ dist y z := by
      have := PiLp.norm_apply_le (O (y - x) - O (z - x)) i
      rw [← map_sub, O.norm_map, sub_sub_sub_cancel_right, ← dist_eq_norm] at this
      simpa using this
    have h2 := hγ.dist_le_mul (O (y - x) 0) (O (z - x) 0)
    rw [Real.dist_eq, Real.dist_eq] at h2
    have h3 := mul_le_mul_of_nonneg_left (hd 0) L.coe_nonneg
    have h4 := abs_le.1 (hd 1)
    have h5 := abs_le.1 (h2.trans h3)
    linarith [h4.2, h5.1]

namespace IsChart

variable {U : Set Plane} {x e : Plane} {l A : ℝ} {H : Plane → ℝ}

theorem shift_mem (h : IsChart U x e l A H) {y : Plane} {t : ℝ} (ht : 0 ≤ t)
    (hy : dist y x < l) (hyU : y ∈ U) (hy' : dist (y + t • e) x < l) : y + t • e ∈ U := by
  rw [h.mem_iff _ hy', h.shift]
  linarith [(h.mem_iff y hy).1 hyU]

/-- In the layer of width `t` the height is at most `A t`. -/
theorem height_lt (h : IsChart U x e l A H) (hc : Uᶜ.Nonempty) {y : Plane} {t : ℝ}
    (hy : dist y x < l / 4) (ht : t ≤ l / 4) (hyt : infDist y Uᶜ < t) : H y < A * t := by
  obtain ⟨z, hz, hyz⟩ := (infDist_lt_iff hc).1 hyt
  have hzx : dist z x < l := by
    linarith [dist_triangle z y x, dist_comm z y, h.pos]
  have h1 : H z ≤ 0 := not_lt.1 fun h0 => hz ((h.mem_iff z hzx).2 h0)
  have h2 := mul_lt_mul_of_pos_left hyz (zero_lt_one.trans_le h.one_le)
  linarith [h.lip y z]

/-- A point of the layer leaves the domain by a short translation downwards. -/
theorem shift_notMem (h : IsChart U x e l A H) (hc : Uᶜ.Nonempty) {y : Plane} {t : ℝ}
    (hy : dist y x < l / 4) (ht0 : 0 < t) (ht : A * t ≤ l / 4) (hyt : infDist y Uᶜ < t) :
    y - (A * t) • e ∉ U := by
  have h1 : t ≤ l / 4 := (le_mul_of_one_le_left ht0.le h.one_le).trans ht
  have e1 : y - (A * t) • e = y + (-(A * t)) • e := by rw [neg_smul, sub_eq_add_neg]
  have h2 : dist (y - (A * t) • e) y ≤ A * t := by
    have : 0 ≤ A * t := by nlinarith [h.one_le]
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, h.norm_e, mul_one,
      Real.norm_of_nonneg this]
  have h3 : dist (y - (A * t) • e) x < l := by
    linarith [dist_triangle (y - (A * t) • e) y x, h.pos]
  rw [h.mem_iff _ h3, e1, h.shift]
  linarith [h.height_lt hc hy h1 hyt]

end IsChart

theorem compl_nonempty {U : Set Plane} (hb : Bornology.IsBounded U) : Uᶜ.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
  exact NormedSpace.unbounded_univ ℝ Plane (h ▸ hb)

theorem isOpen_layer {U : Set Plane} (hU : IsOpen U) (t : ℝ) : IsOpen (layer U t) :=
  hU.inter (isOpen_lt (continuous_infDist_pt _) continuous_const)

/-- The distance to the complement is bounded in a bounded set. -/
theorem exists_layer_eq {U : Set Plane} (hb : Bornology.IsBounded U) :
    ∃ T : ℝ, 0 < T ∧ layer U T = U := by
  obtain ⟨z, hz⟩ := compl_nonempty hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall z
  refine ⟨|R| + 1, by positivity, sep_eq_self_iff_mem_true.2 fun x hx => ?_⟩
  have := mem_closedBall.1 (hR hx)
  linarith [infDist_le_dist_of_mem (x := x) hz, le_abs_self R]

/-- A bound of an integral in the layer follows from bounds in a neighbourhood of each point of the
boundary for small `t` and from a bound of the integral over `U` for large `t`. The constant is the
same for all members of a family. -/
theorem exists_layer_bound {α : Type*} {U : Set Plane}
    (hb : Bornology.IsBounded U) {F : α → Plane → ℝ} {N : α → ℝ → ℝ} (hF0 : ∀ a x, 0 ≤ F a x)
    (hFi : ∀ a, IntegrableOn (F a) U) (hN : ∀ a t, 0 < t → 0 ≤ N a t)
    (hloc : ∀ x ∈ frontier U, ∃ ρ > 0, ∃ τ > 0, ∃ C : ℝ, ∀ a t, 0 < t → t < τ →
      ∫ y in layer U t ∩ ball x ρ, F a y ≤ C * N a t)
    (hglob : ∀ τ > 0, ∃ C : ℝ, ∀ a t, τ ≤ t → ∫ y in U, F a y ≤ C * N a t) :
    ∃ C : ℝ, ∀ a t, 0 < t → ∫ y in layer U t, F a y ≤ C * N a t := by
  have hK : IsCompact (frontier U) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hb.closure.subset frontier_subset_closure)
  have key : ∃ V, IsOpen V ∧ frontier U ⊆ V ∧ ∃ τ > 0, ∃ C : ℝ, ∀ a t, 0 < t → t < τ →
      ∫ y in layer U t ∩ V, F a y ≤ C * N a t := by
    refine hK.induction_on (p := fun s => ∃ V, IsOpen V ∧ s ⊆ V ∧ ∃ τ > 0, ∃ C : ℝ,
      ∀ a t, 0 < t → t < τ → ∫ y in layer U t ∩ V, F a y ≤ C * N a t) ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, le_rfl, 1, one_pos, 0, fun a t _ _ => by simp⟩
    · rintro s s' hs ⟨V, hV, hsV, h⟩
      exact ⟨V, hV, hs.trans hsV, h⟩
    · rintro s s' ⟨V, hV, hsV, τ, hτ, C, h⟩ ⟨V', hV', hsV', τ', hτ', C', h'⟩
      refine ⟨V ∪ V', hV.union hV', union_subset_union hsV hsV', min τ τ', lt_min hτ hτ', C + C',
        fun a t ht htt => ?_⟩
      have i1 : IntegrableOn (F a) (layer U t ∩ V) :=
        (hFi a).mono_set (inter_subset_left.trans (sep_subset _ _))
      have i2 : IntegrableOn (F a) (layer U t ∩ V') :=
        (hFi a).mono_set (inter_subset_left.trans (sep_subset _ _))
      have h3 : ∫ y in layer U t ∩ (V ∪ V'), F a y ≤
          (∫ y in layer U t ∩ V, F a y) + ∫ y in layer U t ∩ V', F a y := by
        rw [← integral_add_measure i1 i2, inter_union_distrib_left]
        exact integral_mono_measure (Measure.restrict_union_le _ _)
          (Eventually.of_forall (hF0 a)) (Integrable.add_measure i1 i2)
      rw [add_mul]
      linarith [h a t ht (htt.trans_le (min_le_left _ _)),
        h' a t ht (htt.trans_le (min_le_right _ _))]
    · intro x hx
      obtain ⟨ρ, hρ, h⟩ := hloc x hx
      exact ⟨ball x ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hρ), ball x ρ, isOpen_ball,
        le_rfl, h⟩
  obtain ⟨V, hV, hUV, τ, hτ, C, h⟩ := key
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open hV hUV
  obtain ⟨C', h'⟩ := hglob (min τ δ) (lt_min hτ hδ)
  refine ⟨max C C', fun a t ht => ?_⟩
  rcases lt_or_ge t (min τ δ) with h1 | h1
  · have e : layer U t ∩ V = layer U t := inter_eq_left.2 fun y hy => by
      obtain ⟨z, hz, hyz⟩ := exists_mem_frontier_infDist_compl_eq_dist hy.1
        (nonempty_compl.1 (compl_nonempty hb))
      exact hδV (mem_thickening_iff.2 ⟨z, hz, hyz ▸ hy.2.trans (h1.trans_le (min_le_right _ _))⟩)
    have h2 := h a t ht (h1.trans_le (min_le_left _ _))
    rw [e] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hN a t ht))
  · refine (setIntegral_mono_set (hFi a) (Eventually.of_forall (hF0 a))
      (sep_subset _ _).eventuallyLE).trans ((h' a t h1).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hN a t ht)

end PlanarDrift.Lip
