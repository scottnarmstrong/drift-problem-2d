module

public import PlanarDrift.Proofs.Good.AssemblyBasic
public import PlanarDrift.Statements.Good.Gauge

/-! Section 8, assembly of Theorem 8.9 for gauged squares, Step 3 of the proof, §8.4:
from `Good.HarnackMass` in small squares, with a chain of squares. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### Weak solutions in a smaller set -/

theorem setIntegral_test_mono {U V : Set Plane} (hU : MeasurableSet U) (hVU : V ⊆ U) {φ : Plane → ℝ}
    (hφ : IsTest V φ) {F : Plane → ℝ} (hF : ∀ x, φ x = 0 → ∇ φ x = 0 → F x = 0) :
    ∫ x in V, F x = ∫ x in U, F x :=
  (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hVU fun x hx =>
    hF x (IsTest.eq_zero_of_notMem hφ hx.2)
      (IsTest.gradient_eq_zero_of_notMem hφ hx.2)).symm

theorem IsWeakSol.mono {U V : Set Plane} (hU : MeasurableSet U) (hVU : V ⊆ U) {ρ k q : Plane → ℝ}
    {g p : Plane → Plane} (h : IsWeakSol U ρ k g q p) : IsWeakSol V ρ k g q p := by
  intro φ hφ
  rw [setIntegral_test_mono hU hVU hφ fun x _ h1 => by simp [h1],
    setIntegral_test_mono hU hVU hφ fun x h0 h1 => by simp [h0, h1]]
  exact h φ (IsTest.mono hφ hVU)

theorem IsQuotientSol.mono {U V : Set Plane} (hU : MeasurableSet U) (hVU : V ⊆ U)
    {ρ k q ζ : Plane → ℝ} {e g p : Plane → Plane} {θ : ℝ} (h : IsQuotientSol U ρ k e θ g q ζ p) :
    IsQuotientSol V ρ k e θ g q ζ p := IsWeakSol.mono hU hVU h

/-- A solution of `𝓛* w = 0` is a solution of `(θ+𝓛*)w = f` for `θ = 0`, `f = 0`. -/
theorem IsAdjointSol.isWeakAdjointSol {η : ℝ} {b p : Plane → Plane} {V : Set Plane} {w : Plane → ℝ}
    (h : IsAdjointSol η b V w p) : IsWeakAdjointSol V η b 0 0 w p := by
  intro φ hφ
  simpa using h.eqn φ hφ

/-- The quotient `w/ρ` of a positive solution of `𝓛* w = 0`, (3.8). -/
theorem posSols.exists_quotient (hP : Good.GaugeProduct.Stmt) (hA : Good.GaugeAdjoint.Stmt)
    {U : Set Plane} (hU : IsOpen U) {η r : ℝ} {b e : Plane → Plane} {ρ k w : Plane → ℝ}
    (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) (hr : 0 < r) (hρ : ∀ x ∈ U, 0 < ρ x)
    (hg : IsLocalGauge U r (fun y => η • b y) ρ k e) (hw : w ∈ posSols η b U) :
    ∃ q, IsH1Loc U (fun x => w x / ρ x) q ∧
      IsQuotientSol U ρ k e 0 0 0 (fun x => w x / ρ x) q := by
  obtain ⟨⟨p, hp⟩, -⟩ := hw
  obtain ⟨q, hq⟩ := ((hP U η b ρ k e r hU hbm hb hr hg w p).2.2 hp.h1Loc hp.continuousOn).2
  refine ⟨q, hq, (hA U η b ρ k e r hU hbm hb hr hg 0 w _ 0 p q hp.h1Loc hq ?_
    MemLp.zero).1 hp.isWeakAdjointSol⟩
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  rw [mul_div_cancel₀ _ (hρ x hx).ne']

/-- `ρ = 1 + r² ∇·𝐞` is continuous. -/
theorem IsLocalGauge.continuousOn {U : Set Plane} {r : ℝ} {β e : Plane → Plane} {ρ k : Plane → ℝ}
    (h : IsLocalGauge U r β ρ k e) (hU : IsOpen U) : ContinuousOn ρ U := by
  have h1 : ContinuousOn (fun x => fderiv ℝ e x) U :=
    h.contDiffOn.continuousOn_fderiv_of_isOpen hU le_rfl
  have h2 : ContinuousOn (fun x => r ^ 2 * divergence e x + 1) U := by
    unfold divergence
    fun_prop
  exact h2.congr fun x hx => by have := h.divergence_eq x hx; simp only; linarith

/-- The density of a local gauge is positive at every point of the open set. -/
theorem IsLocalGauge.pos {U : Set Plane} {r : ℝ} {β e : Plane → Plane} {ρ k : Plane → ℝ}
    (h : IsLocalGauge U r β ρ k e) (hU : IsOpen U) {x : Plane} (hx : x ∈ U) : 0 < ρ x := by
  obtain ⟨M, hM, hb⟩ := h.isCoeff.bounds
  by_contra hneg
  have h1 : ∀ᶠ y in nhds x, y ∈ U ∧ ρ y < M⁻¹ :=
    (hU.eventually_mem hx).and
      (((h.continuousOn hU).continuousAt (hU.mem_nhds hx)).eventually_lt_const
      ((not_lt.1 hneg).trans_lt (inv_pos.2 hM)))
  obtain ⟨s, hs, hso, hxs⟩ := _root_.eventually_nhds_iff.1 h1
  have h2 : volume s = 0 := by
    have : ∀ᵐ y ∂volume.restrict U, y ∉ s := by
      filter_upwards [hb] with y hy hys
      exact absurd hy.1 (not_le.2 (hs y hys).2)
    rw [ae_restrict_iff' hU.measurableSet] at this
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 this)
    simpa using ⟨(hs y hy).1, hy⟩
  exact (hso.measure_pos volume ⟨x, hxs⟩).ne' h2

/-! ### The chain of squares -/

/-- Theorem 8.9 for gauged squares, Step 3. -/
theorem Good.HarnackGauged.proof_of (hS : Good.Smaller.Stmt) (hM : Good.HarnackMass.Stmt)
    (hc : Good.Chain.Stmt) (hP : Good.GaugeProduct.Stmt) (hA : Good.GaugeAdjoint.Stmt) :
    Good.HarnackGauged.Stmt := by
  intro D K hD hDc hD1 hK hKD
  obtain ⟨t, m, ht, ht1, hc⟩ := hc D K hD hDc hK hKD
  obtain ⟨δ₁, θ₀, C₁, hδ₁, hθ₀, hC₁, hM⟩ := hM
  set C := max C₁ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  refine ⟨δ₁ * t, C ^ (m + 1), by positivity, by positivity,
    fun η b ρ k e σ r δ z l hg hδ w hw y hy y' hy' => ?_⟩
  have hl := hg.side_pos
  set D' := (fun y => z + l • y) '' D with hD'
  have hDo : IsOpen D' := by
    have : D' = (fun x => l⁻¹ • (x - z)) ⁻¹' D := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [smul_smul, hl.ne'] using hu
      · intro hx
        exact ⟨_, hx, by simp [smul_smul, hl.ne']⟩
    rw [this]
    exact hD.preimage (by fun_prop)
  have hD'sub : D' ⊆ openSquare z l := by
    rw [← mul_one l, ← image_openSquare_unit z hl]
    exact image_mono hD1
  have hgl := hg.gauge.mono hDo hD'sub
  have hρ : ∀ x ∈ D', 0 < ρ x := fun x hx => hgl.pos hDo hx
  obtain ⟨q, hq, hqs⟩ :=
    posSols.exists_quotient hP hA hDo hg.measurable hg.norm_le hg.length_pos hρ hgl hw
  set ζ := fun x => w x / ρ x with hζ
  have hζ0 : ∀ x ∈ D', 0 < ζ x := fun x hx => div_pos (hw.2 x hx) (hρ x hx)
  have hζc : ContinuousOn ζ D' :=
    hw.1.choose_spec.continuousOn.div (hgl.continuousOn hDo) fun x hx => (hρ x hx).ne'
  -- one square
  have step : ∀ a : Plane, closure (openSquare a t) ⊆ D → ∀ u ∈ openSquare a (1 / 4 * t),
      ∀ v ∈ openSquare a (1 / 4 * t), ζ (z + l • u) ≤ C * ζ (z + l • v) := by
    intro a ha u hu v hv
    have hV : openSquare (z + l • a) (t * l) ⊆ D' := by
      intro x hx
      refine ⟨l⁻¹ • (x - z), ha (subset_closure ?_), by simp [smul_smul, hl.ne']⟩
      rw [← mem_openSquare_affine (x := z) hl]
      simpa [smul_smul, hl.ne', mul_comm t l] using hx
    have hg' := hS η b ρ k e σ r δ z (z + l • a) l t hg ⟨ht, ht1⟩ (hV.trans hD'sub)
    have htl : 0 < t * l := by positivity
    have hhalf : closure (openSquare (z + l • a) (1 / 2 * (t * l))) ⊆ D' :=
      (closure_openSquare_subset _ (by linarith)).trans hV
    have hsub := subset_closure.trans hhalf
    have key := hM η b ρ k e σ r (δ / t) (z + l • a) (t * l) hg' ((div_le_iff₀ ht).2 hδ) 0 le_rfl
      (by simpa using hθ₀.le) ζ q (hq _ _ hhalf) (hζc.mono hsub) (fun x hx => (hζ0 x (hsub hx)).le)
      (hqs.mono hDo.measurableSet hsub)
    have hmem : ∀ u ∈ openSquare a (1 / 4 * t),
        z + l • u ∈ openSquare (z + l • a) (1 / 4 * (t * l)) := by
      intro u hu
      rw [show 1 / 4 * (t * l) = l * (1 / 4 * t) by ring]
      exact (mem_openSquare_affine hl).2 hu
    have hv0 : 0 ≤ ζ (z + l • v) :=
      (hζ0 _ (hsub (openSquare_mono _ (by linarith) (hmem v hv)))).le
    exact (key _ (hmem u hu) _ (hmem v hv)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hv0)
  -- the chain
  obtain ⟨a, hya, hya', haD, hai⟩ := hc y hy y' hy'
  have chain : ∀ i ≤ m, ∀ v ∈ openSquare (a i) (1 / 4 * t),
      ζ (z + l • y) ≤ C ^ (i + 1) * ζ (z + l • v) := by
    intro i
    induction i with
    | zero =>
      intro _ v hv
      simpa using step (a 0) (haD 0 (Nat.zero_le _)) y hya v hv
    | succ i ih =>
      intro hi v hv
      obtain ⟨u, hu, hu'⟩ := hai i hi
      calc ζ (z + l • y) ≤ C ^ (i + 1) * ζ (z + l • u) := ih (Nat.le_of_succ_le hi) u hu
        _ ≤ C ^ (i + 1) * (C * ζ (z + l • v)) := by
            gcongr
            exact step (a (i + 1)) (haD _ hi) u hu' v hv
        _ = _ := by ring
  exact chain m le_rfl y' hya'

end PlanarDrift
