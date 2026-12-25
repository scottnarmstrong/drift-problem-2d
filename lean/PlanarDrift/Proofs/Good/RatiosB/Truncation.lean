module

public import PlanarDrift.Proofs.Bg.Harnack.Main
public import PlanarDrift.Proofs.Good.AssemblyRatios

/-! Section 8, tools for `Good.Ranges` (§8.5): the truncation `φ` of the quotient, which is
constant inside a circle and zero outside a larger one, is in `H¹` of the disk. The truncation is
`K(f)` with `K' = κ` continuous and supported in `[α', α]`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.RatiosB

/-! ### Truncations of numbers -/

/-- The primitive of `κ` which vanishes at `α'`. -/
@[expose] noncomputable def trunc (κ : ℝ → ℝ) (α' t : ℝ) : ℝ := ∫ u in α'..t, κ u

section Trunc

variable {κ : ℝ → ℝ} {α α' : ℝ}

theorem hasDerivAt_trunc (hκ : Continuous κ) (t : ℝ) : HasDerivAt (trunc κ α') (κ t) t :=
  intervalIntegral.integral_hasDerivAt_right (hκ.intervalIntegrable _ _)
    (hκ.stronglyMeasurableAtFilter _ _) hκ.continuousAt

theorem trunc_eq_zero (h0 : ∀ u, u ≤ α' → κ u = 0) {t : ℝ} (ht : t ≤ α') :
    trunc κ α' t = 0 := by
  rw [trunc, intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro u hu
  rw [uIcc_of_ge ht] at hu
  exact h0 u hu.2

theorem trunc_eq_const (hκ : Continuous κ) (h1 : ∀ u, α ≤ u → κ u = 0) {t : ℝ} (ht : α ≤ t) :
    trunc κ α' t = trunc κ α' α := by
  rw [trunc, trunc, ← intervalIntegral.integral_add_adjacent_intervals
    (hκ.intervalIntegrable α' α) (hκ.intervalIntegrable α t),
    intervalIntegral.integral_congr (a := α) (g := fun _ => 0), intervalIntegral.integral_zero,
    add_zero]
  intro u hu
  rw [uIcc_of_le ht] at hu
  exact h1 u hu.1

theorem exists_bound (hκ : Continuous κ) (h0 : ∀ u, u ≤ α' → κ u = 0)
    (h1 : ∀ u, α ≤ u → κ u = 0) : ∃ B, 0 ≤ B ∧ ∀ u, |κ u| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := α') (b := α)).exists_bound_of_continuousOn
    hκ.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun u => ?_⟩
  rcases le_total u α' with h | h
  · simp [h0 u h]
  · rcases le_total α u with h' | h'
    · simp [h1 u h']
    · exact (hB u ⟨h, h'⟩).trans (le_max_left _ _)

theorem abs_trunc_le {B : ℝ} (hB : ∀ u, |κ u| ≤ B) (t : ℝ) :
    |trunc κ α' t| ≤ B * |t - α'| := by
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hB u

/-- The chain rule for the truncation. -/
theorem isH1_trunc {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ} {q : Plane → Plane}
    [IsFiniteMeasure (volume.restrict U)] (hf : IsH1 U f q) (hκ : Continuous κ)
    (h0 : ∀ u, u ≤ α' → κ u = 0) (h1 : ∀ u, α ≤ u → κ u = 0) :
    IsH1 U (fun x => trunc κ α' (f x)) fun x => κ (f x) • q x := by
  obtain ⟨B, hB0, hB⟩ := exists_bound hκ h0 h1
  have hc : Continuous (trunc κ α') :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_trunc hκ t).continuousAt
  refine (Bg.H1Chain.proof U hU f q hf (trunc κ α') κ B ?_).1
    (fun t => ⟨hasDerivAt_trunc hκ t, hB t⟩) hκ
  exact (hf.memLp.sub (memLp_const α')).of_le_mul (c := B)
    (hc.comp_aestronglyMeasurable hf.memLp.aestronglyMeasurable)
    (.of_forall fun x => abs_trunc_le hB (f x))

end Trunc

/-! ### Gluing -/

theorem annulus_subset_ball (a : Plane) (t t' : ℝ) : annulus a t t' ⊆ ball a t' :=
  fun _ hx => mem_ball.2 hx.2

theorem isFiniteMeasure_of_subset_ball {V : Set Plane} {a : Plane} {r : ℝ} (hV : V ⊆ ball a r) :
    IsFiniteMeasure (volume.restrict V) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_ball.subset hV).measure_lt_top⟩

/-- A function in an annulus which is constant near the inner circle and zero near the outer circle
gives a function in `H¹` of the disk. -/
theorem isH1_glue {a : Plane} {t s s' t' dp c : ℝ} (hts : t < s) (hst : s' < t')
    (hdp : s' < dp) (hss : s < s') {G : Plane → ℝ} {q : Plane → Plane}
    (hG : IsH1 (annulus a t t') G q)
    {U₁ U₂ : Set Plane} (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) (hs₁ : sphere a s ⊆ U₁)
    (hs₂ : sphere a s' ⊆ U₂) (hc₁ : ∀ x ∈ U₁, G x = c ∧ q x = 0)
    (hc₂ : ∀ x ∈ U₂, G x = 0 ∧ q x = 0) :
    IsH1 (ball a dp)
      (fun x => (closedBall a s).indicator (fun _ => c) x + (annulus a s s').indicator G x)
      ((annulus a s s').indicator q) := by
  have hsub : annulus a s s' ⊆ annulus a t t' := fun x hx => ⟨hts.trans hx.1, hx.2.trans hst⟩
  have hAm : MeasurableSet (annulus a s s') := (isOpen_annulus a s s').measurableSet
  have hmem : ∀ {E : Type} [NormedAddCommGroup E] {g : Plane → E},
      MemLp g 2 (volume.restrict (annulus a t t')) →
      MemLp ((annulus a s s').indicator g) 2 (volume.restrict (ball a dp)) := by
    intro E _ g hg
    exact ((memLp_indicator_iff_restrict hAm).2
      (hg.mono_measure (Measure.restrict_mono hsub le_rfl))).restrict _
  have := isFiniteMeasure_of_subset_ball (subset_rfl : ball a dp ⊆ ball a dp)
  have hconst : ∀ (V : Set Plane) (d : ℝ), V ⊆ ball a dp → IsH1 V (fun _ => d) 0 := by
    intro V d hV
    have := isFiniteMeasure_of_subset_ball hV
    exact IsH1.const d
  refine Bg.H1Local.proof _ isOpen_ball _ _ ?_ (hmem hG.gradMemLp) fun x hx => ?_
  · exact MemLp.add (((memLp_const c).indicator measurableSet_closedBall)) (hmem hG.memLp)
  -- pointwise values
  have vin : ∀ y, dist y a ≤ s → (closedBall a s).indicator (fun _ => c) y +
      (annulus a s s').indicator G y = c ∧ (annulus a s s').indicator q y = 0 := fun y hy => by
    have : y ∉ annulus a s s' := fun h => absurd h.1 (not_lt.2 hy)
    simp [this, hy]
  have vmid : ∀ y ∈ annulus a s s', (closedBall a s).indicator (fun _ => c) y +
      (annulus a s s').indicator G y = G y ∧ (annulus a s s').indicator q y = q y := fun y hy => by
    have : ¬ dist y a ≤ s := not_le.2 hy.1
    simp [this, hy]
  have vout : ∀ y, s' ≤ dist y a → (closedBall a s).indicator (fun _ => c) y +
      (annulus a s s').indicator G y = 0 ∧ (annulus a s s').indicator q y = 0 := fun y hy => by
    have h1 : ¬ dist y a ≤ s := not_le.2 (hss.trans_le hy)
    have h2 : y ∉ annulus a s s' := fun h => absurd h.2 (not_lt.2 hy)
    simp [h1, h2]
  have congr : ∀ {V : Set Plane} {u : Plane → ℝ} {r : Plane → Plane}, IsOpen V → IsH1 V u r →
      (∀ y ∈ V, (closedBall a s).indicator (fun _ => c) y + (annulus a s s').indicator G y = u y ∧
        (annulus a s s').indicator q y = r y) →
      IsH1 V (fun x => (closedBall a s).indicator (fun _ => c) x + (annulus a s s').indicator G x)
        ((annulus a s s').indicator q) := fun hV h he =>
    h.congr_ae (ae_restrict_of_forall_mem hV.measurableSet fun y hy => (he y hy).1.symm)
      (ae_restrict_of_forall_mem hV.measurableSet fun y hy => (he y hy).2.symm)
  rcases lt_trichotomy (dist x a) s with h | h | h
  · have hV : ball a s ⊆ ball a dp := ball_subset_ball (hss.trans hdp).le
    exact ⟨ball a s, isOpen_ball, h, congr isOpen_ball (hconst _ c hV) fun y hy =>
      vin y (mem_ball.1 hy).le⟩
  · refine ⟨U₁ ∩ ball a s', h₁.inter isOpen_ball, ⟨hs₁ h, h.trans_lt hss⟩,
      congr (h₁.inter isOpen_ball)
        (hconst _ c (inter_subset_right.trans (ball_subset_ball hdp.le))) fun y hy => ?_⟩
    rcases le_or_gt (dist y a) s with h' | h'
    · exact vin y h'
    · have := vmid y ⟨h', hy.2⟩
      rw [this.1, this.2]
      exact hc₁ y hy.1
  · rcases lt_trichotomy (dist x a) s' with h' | h' | h'
    · exact ⟨annulus a s s', isOpen_annulus _ _ _, ⟨h, h'⟩, congr (isOpen_annulus _ _ _)
        (hG.mono (isOpen_annulus _ _ _) hsub) vmid⟩
    · have hV : IsOpen (U₂ ∩ annulus a s dp) := h₂.inter (isOpen_annulus _ _ _)
      refine ⟨_, hV, ⟨hs₂ h', h, hx⟩, congr hV (hconst _ 0 (inter_subset_right.trans
        (annulus_subset_ball _ _ _))) fun y hy => ?_⟩
      rcases lt_or_ge (dist y a) s' with h'' | h''
      · have := vmid y ⟨hy.2.1, h''⟩
        rw [this.1, this.2]
        exact hc₂ y hy.1
      · exact vout y h''
    · exact ⟨annulus a s' dp, isOpen_annulus _ _ _, ⟨h', hx⟩, congr (isOpen_annulus _ _ _)
        (hconst _ 0 (annulus_subset_ball _ _ _)) fun y hy => vout y hy.1.le⟩

end PlanarDrift.RatiosB
