module

public import PlanarDrift.Proofs.Bg.Harnack.Main
public import PlanarDrift.Proofs.Bg.Hoelder.SobolevW11
public import PlanarDrift.Proofs.Good.AssemblyMass
public import PlanarDrift.Proofs.Good.AssemblyRatios
public import PlanarDrift.Statements.Density.Suprema

/-! `u.s910.small`, (9.9): the classical Harnack inequality for `𝓛* w = 0` at lengths up to
a multiple of `1/η`, in disks and in compact subsets of connected open sets. Proof of
`Density.SmallHarnack.Stmt` from `Bg.Harnack`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensitySup

/-- Harnack's inequality for continuous nonnegative solutions, at every pair of points. -/
theorem harnack_disk (A : ℝ) : ∃ C : ℝ, ∀ (η r : ℝ) (b : Plane → Plane) (y : Plane)
    (w : Plane → ℝ) (p : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A → Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → IsAdjointSol η b (ball y (2 * r)) w p → (∀ x ∈ ball y (2 * r), 0 ≤ w x) →
    ∀ x ∈ ball y r, ∀ x' ∈ ball y r, w x ≤ C * w x' := by
  obtain ⟨C, hC⟩ := Bg.Harnack.proof_of Bg.SobolevW11.proof A
  refine ⟨C, fun η r b y w p hη hr hA hbm hb hw h0 => ?_⟩
  have h := hC y r η (fun x => η • b x) p w hr hA (hbm.const_smul η).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      refine ⟨?_, h0 x hx⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
      exact mul_le_of_le_one_right hη (hb x)) hw.h1Loc (fun φ hφ => by
      rw [← hw.eqn φ hφ]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [smul_smul, mul_comm η])
  have hsub : ball y r ⊆ ball y (2 * r) := ball_subset_ball (by linarith)
  have hc : ContinuousOn w (ball y r) := hw.continuousOn.mono hsub
  have h1 : ∀ x' ∈ ball y r, ∀ᵐ x ∂volume.restrict (ball y r), 0 ≤ C * w x' - w x := by
    intro x' hx'
    have h2 : ∀ᵐ x ∂volume.restrict (ball y r), ∀ x' ∈ ball y r, 0 ≤ C * w x' - w x := by
      filter_upwards [h] with x hx
      exact nonneg_of_ae_nonneg isOpen_ball ((continuousOn_const.mul hc).sub continuousOn_const)
        (hx.mono fun x' h => sub_nonneg.2 h)
    exact h2.mono fun x hx => hx x' hx'
  exact fun x hx x' hx' => sub_nonneg.1
    (nonneg_of_ae_nonneg isOpen_ball (continuousOn_const.sub hc) (h1 x' hx') x hx)

theorem isAdjointSol_mono {η : ℝ} {b p : Plane → Plane} {U V : Set Plane} (hU : IsOpen U)
    (hVU : V ⊆ U) {w : Plane → ℝ} (hp : IsAdjointSol η b U w p) : IsAdjointSol η b V w p := by
  refine ⟨hp.continuousOn.mono hVU, fun z l h => hp.h1Loc z l (h.trans hVU), fun φ hφ => ?_⟩
  rw [setIntegral_fluxTest_mono hU.measurableSet hVU hφ.isFluxTest]
  exact hp.eqn φ (hφ.mono hVU)

/-- Around each point of an open set, Harnack's inequality holds in a small disk. -/
theorem harnack_local {η : ℝ} {V : Set Plane} (hη : 0 ≤ η) (hV : IsOpen V) {x : Plane}
    (hx : x ∈ V) : ∃ r C : ℝ, 0 < r ∧ ball x (2 * r) ⊆ V ∧
      ∀ (b : Plane → Plane) (w : Plane → ℝ) (p : Plane → Plane), Measurable b → (∀ x, ‖b x‖ ≤ 1) →
      IsAdjointSol η b V w p → (∀ x ∈ V, 0 ≤ w x) →
      ∀ y ∈ ball x r, ∀ y' ∈ ball x r, w y ≤ C * w y' := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x hx
  obtain ⟨C, hC⟩ := harnack_disk (η * (ε / 2))
  have hb2 : ball x (2 * (ε / 2)) ⊆ V := by rwa [mul_div_cancel₀ ε two_ne_zero]
  exact ⟨ε / 2, C, by linarith, hb2, fun b w p hbm hb hw h0 y hy y' hy' =>
    hC η (ε / 2) b x w p hη (by linarith) le_rfl hbm hb (isAdjointSol_mono hV hb2 hw)
      (fun x hx => h0 x (hb2 hx)) y hy y' hy'⟩

theorem harnack_pair {η : ℝ} {V : Set Plane} (hη : 0 ≤ η) (hV : IsOpen V) (hc : IsPreconnected V)
    {x x' : Plane} (hx : x ∈ V) (hx' : x' ∈ V) : ∃ C : ℝ, ∀ b : Plane → Plane, Measurable b →
      (∀ x, ‖b x‖ ≤ 1) → ∀ w ∈ posSols η b V, w x ≤ C * w x' ∧ w x' ≤ C * w x := by
  refine hc.induction₂ (fun x x' => ∃ C : ℝ, ∀ b : Plane → Plane, Measurable b →
      (∀ x, ‖b x‖ ≤ 1) → ∀ w ∈ posSols η b V, w x ≤ C * w x' ∧ w x' ≤ C * w x) ?_ ?_ ?_ hx hx'
  · intro x hx
    obtain ⟨r, C, hr, -, hC⟩ := harnack_local hη hV hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy
    refine ⟨C, fun b hbm hb w ⟨⟨p, hp⟩, hpos⟩ => ?_⟩
    have h := hC b w p hbm hb hp fun x hx => (hpos x hx).le
    exact ⟨h _ (mem_ball_self hr) _ hy, h _ hy _ (mem_ball_self hr)⟩
  · rintro x y z hx hy hz ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨max C 0 * max C' 0, fun b hbm hb w hw => ?_⟩
    have p1 := (hw.2 x hx).le
    have p2 := (hw.2 y hy).le
    have p3 := (hw.2 z hz).le
    obtain ⟨h1, h2⟩ := hC b hbm hb w hw
    obtain ⟨h3, h4⟩ := hC' b hbm hb w hw
    have m : ∀ (c : ℝ) {t : ℝ}, 0 ≤ t → c * t ≤ max c 0 * t := fun c t ht =>
      mul_le_mul_of_nonneg_right (le_max_left _ _) ht
    constructor
    · rw [mul_assoc]
      exact (h1.trans (m C p2)).trans
        (mul_le_mul_of_nonneg_left (h3.trans (m C' p3)) (le_max_right _ _))
    · rw [mul_comm (max C 0), mul_assoc]
      exact (h4.trans (m C' p2)).trans
        (mul_le_mul_of_nonneg_left (h2.trans (m C p1)) (le_max_right _ _))
  · rintro x y hx hy ⟨C, hC⟩
    exact ⟨C, fun b hbm hb w hw => (hC b hbm hb w hw).symm⟩

theorem harnack_compact {η : ℝ} {V K : Set Plane} (hη : 0 ≤ η) (hV : IsOpen V)
    (hc : IsPreconnected V) (hK : IsCompact K) (hKV : K ⊆ V) {x₀ : Plane} (hx₀ : x₀ ∈ V) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Plane → Plane, Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ w ∈ posSols η b V,
      ∀ x ∈ K, w x ≤ C * w x₀ ∧ w x₀ ≤ C * w x := by
  refine hK.induction_on (p := fun K => ∃ C : ℝ, 0 < C ∧ ∀ b : Plane → Plane, Measurable b →
    (∀ x, ‖b x‖ ≤ 1) → ∀ w ∈ posSols η b V, ∀ x ∈ K, x ∈ V → w x ≤ C * w x₀ ∧ w x₀ ≤ C * w x)
    ?_ ?_ ?_ ?_ |>.imp fun C h => ⟨h.1, fun b hbm hb w hw x hx => h.2 b hbm hb w hw x hx (hKV hx)⟩
  · exact ⟨1, one_pos, fun _ _ _ _ _ x hx => hx.elim⟩
  · rintro s t hst ⟨C, h0, hC⟩
    exact ⟨C, h0, fun b hbm hb w hw x hx => hC b hbm hb w hw x (hst hx)⟩
  · rintro s t ⟨C, h0, hC⟩ ⟨C', h0', hC'⟩
    refine ⟨max C C', lt_max_of_lt_left h0, fun b hbm hb w hw x hx hxV => ?_⟩
    have p1 := (hw.2 x hxV).le
    have p2 := (hw.2 x₀ hx₀).le
    rcases hx with hx | hx
    · obtain ⟨h1, h2⟩ := hC b hbm hb w hw x hx hxV
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) p2),
        h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) p1)⟩
    · obtain ⟨h1, h2⟩ := hC' b hbm hb w hw x hx hxV
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) p2),
        h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) p1)⟩
  · intro x hx
    obtain ⟨r, C, hr, hsub, hC⟩ := harnack_local hη hV (hKV hx)
    obtain ⟨C', hC'⟩ := harnack_pair hη hV hc (hKV hx) hx₀
    refine ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), max C 1 * max C' 1,
      by positivity, fun b hbm hb w hw y hy hyV => ?_⟩
    obtain ⟨⟨p, hp⟩, hpos⟩ := hw
    have h := hC b w p hbm hb hp fun x hx => (hpos x hx).le
    obtain ⟨h3, h4⟩ := hC' b hbm hb w ⟨⟨p, hp⟩, hpos⟩
    have h1 := h _ hy _ (mem_ball_self hr)
    have h2 := h _ (mem_ball_self hr) _ hy
    have m : ∀ (c : ℝ) {t : ℝ}, 0 ≤ t → c * t ≤ max c 1 * t := fun c t ht =>
      mul_le_mul_of_nonneg_right (le_max_left _ _) ht
    have p1 := (hpos y hyV).le
    have p2 := (hpos x (hKV hx)).le
    have p3 := (hpos x₀ hx₀).le
    constructor
    · rw [mul_assoc]
      exact (h1.trans (m C p2)).trans
        (mul_le_mul_of_nonneg_left (h3.trans (m C' p3)) (by positivity))
    · rw [mul_comm (max C 1), mul_assoc]
      exact (h4.trans (m C' p2)).trans
        (mul_le_mul_of_nonneg_left (h2.trans (m C p1)) (by positivity))

theorem zero_or_pos {η : ℝ} {V : Set Plane} {b : Plane → Plane} {w : Plane → ℝ}
    {p : Plane → Plane} (hη : 0 ≤ η) (hV : IsOpen V) (hc : IsPreconnected V) (hbm : Measurable b)
    (hb : ∀ x, ‖b x‖ ≤ 1) (hw : IsAdjointSol η b V w p) (h0 : ∀ x ∈ V, 0 ≤ w x) :
    (∀ x ∈ V, w x = 0) ∨ ∀ x ∈ V, 0 < w x := by
  have key : ∀ x ∈ V, ∀ y ∈ V, (w x = 0 ↔ w y = 0) := fun x hx y hy => by
    refine hc.induction₂ (fun x y => w x = 0 ↔ w y = 0) (fun x hx => ?_)
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hx hy
    obtain ⟨r, C, hr, hsub, hC⟩ := harnack_local hη hV hx
    have hs : ball x r ⊆ V := (ball_subset_ball (by linarith)).trans hsub
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy
    have h := hC b w p hbm hb hw h0
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have := h _ hy _ (mem_ball_self hr)
      rw [h1, mul_zero] at this
      exact le_antisymm this (h0 y (hs hy))
    · have := h _ (mem_ball_self hr) _ hy
      rw [h1, mul_zero] at this
      exact le_antisymm this (h0 x hx)
  by_cases h : ∃ x ∈ V, w x = 0
  · obtain ⟨x, hx, hx0⟩ := h
    exact Or.inl fun y hy => (key x hx y hy).1 hx0
  · push Not at h
    exact Or.inr fun x hx => (h0 x hx).lt_of_ne' (h x hx)

end DensitySup

open DensitySup in
/-- `u.s910.small`, (9.9). -/
theorem Density.SmallHarnack.proof : Density.SmallHarnack.Stmt := by
  refine ⟨fun A => ?_, fun η V K hη hV hc hK hKV => ?_, fun η V b w p hη hV hc hbm hb hw h0 =>
    zero_or_pos hη hV hc hbm hb hw h0⟩
  · obtain ⟨C, hC⟩ := harnack_disk A
    exact ⟨C, fun η r b y hη hr hA hbm hb w ⟨⟨p, hp⟩, hpos⟩ =>
      hC η r b y w p hη hr hA hbm hb hp fun x hx => (hpos x hx).le⟩
  · rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨0, fun _ _ _ _ _ x hx => hx.elim⟩
    · obtain ⟨C, h0, hC⟩ := harnack_compact hη hV hc hK hKV (hKV hx₀)
      refine ⟨C * C, fun b hbm hb w hw x hx x' hx' => ?_⟩
      rw [mul_assoc]
      exact (hC b hbm hb w hw x hx).1.trans
        (mul_le_mul_of_nonneg_left (hC b hbm hb w hw x' hx').2 h0.le)

end PlanarDrift
