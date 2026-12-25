module

public import PlanarDrift.Proofs.Good.AssemblyMass
public import PlanarDrift.Statements.Model.Killed

/-! Targets `Good.PotentialOrder` (Lemma 8.7, second part, §8.3, proof §8.3) and
`Good.PotentialExists` (§8.3, §8.4), from the comparison principle for the quotient and the
adjoint resolvent in a bounded open set. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodPot

open Spaces

variable {U V : Set Plane} {η r θ : ℝ} {b e : Plane → Plane} {ρ k : Plane → ℝ}

/-- A drift with its gauge in a bounded open set, with a bounded residual: the hypotheses of the
comparison principle. -/
structure Setting (U : Set Plane) (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ)
    (e : Plane → Plane) (r : ℝ) : Prop where
  isOpen : IsOpen U
  bounded : Bornology.IsBounded U
  eta_pos : 0 < η
  measurable : Measurable b
  norm_le : ∀ x, ‖b x‖ ≤ 1
  length_pos : 0 < r
  gauge : IsLocalGauge U r (fun y => η • b y) ρ k e
  residual : MemLp e ∞ (volume.restrict U)

theorem Setting.mono (h : Setting V η b ρ k e r) (hU : IsOpen U) (hUV : U ⊆ V) :
    Setting U η b ρ k e r where
  isOpen := hU
  bounded := h.bounded.subset hUV
  eta_pos := h.eta_pos
  measurable := h.measurable
  norm_le := h.norm_le
  length_pos := h.length_pos
  gauge := h.gauge.mono hU hUV
  residual := h.residual.mono_measure (Measure.restrict_mono hUV le_rfl)

theorem Setting.of_square {σ δ l : ℝ} {z : Plane} (h : IsGaugedSquare η b ρ k e σ r δ z l) :
    Setting (openSquare z l) η b ρ k e r where
  isOpen := isOpen_openSquare z l
  bounded := isBounded_openSquare z l
  eta_pos := h.eta_pos
  measurable := h.measurable
  norm_le := h.norm_le
  length_pos := h.length_pos
  gauge := h.gauge
  residual := h.memLp_residual

/-- The comparison principle, in the setting. -/
theorem Setting.comparison (hC : Good.QuotientComparison.Stmt) (h : Setting U η b ρ k e r)
    (hθ : 0 ≤ θ) {ζ : Plane → ℝ} {p : Plane → Plane} (hζ : IsH1 U ζ p)
    (heq : ∀ φ, IsTest U φ → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in U, (⟪flux ρ (-k) p x + ζ x • e x, ∇ φ x⟫ + θ * (ρ x * ζ x) * φ x))
    (hn : ∃ r, IsH10 U (fun x => max (-ζ x) 0) r) : ∀ᵐ x ∂volume.restrict U, 0 ≤ ζ x :=
  hC U η b ρ k e r θ h.isOpen h.bounded h.eta_pos h.measurable h.norm_le h.length_pos h.gauge
    h.residual hθ ζ p hζ heq hn

/-- The potential of a nonnegative function is nonnegative. -/
theorem Setting.potential_nonneg (hC : Good.QuotientComparison.Stmt) (h : Setting U η b ρ k e r)
    (hθ : 0 ≤ θ) {q ζ : Plane → ℝ} {p : Plane → Plane} (hq : MemLp q 2 (volume.restrict U))
    (hq0 : ∀ᵐ x ∂volume.restrict U, 0 ≤ q x) (hζ : IsH10 U ζ p)
    (heq : IsQuotientSol U ρ k e θ 0 q ζ p) :
    ∀ᵐ x ∂volume.restrict U, 0 ≤ ζ x := by
  refine h.comparison hC hθ hζ.toIsH1 (fun φ hφ h0 => ?_) ⟨_, (IsH10.neg hζ).posPart h.isOpen⟩
  rw [heq.integral_eq h.gauge.isCoeff h.residual hζ.toIsH1 hq hφ]
  exact integral_nonneg_of_ae (hq0.mono fun x hx => mul_nonneg hx (h0 x))

/-- The comparison of two solutions with different sources and masses: if `ζ' ≥ 0` has the larger
source and the smaller mass, and `ζ ∈ H¹₀(U)`, `ζ ≥ 0`, then `ζ ≤ ζ'`. -/
theorem Setting.le_of_source_le (hC : Good.QuotientComparison.Stmt) (h : Setting U η b ρ k e r)
    {θ' : ℝ} (hθ' : 0 ≤ θ') (hθ : θ' ≤ θ) {q q' ζ ζ' : Plane → ℝ} {p p' : Plane → Plane}
    (hq : MemLp q 2 (volume.restrict U)) (hq' : MemLp q' 2 (volume.restrict U))
    (hqq : ∀ᵐ x ∂volume.restrict U, q x ≤ q' x) (hζ : IsH10 U ζ p)
    (heq : IsQuotientSol U ρ k e θ 0 q ζ p) (hζ' : IsH1 U ζ' p')
    (heq' : IsQuotientSol U ρ k e θ' 0 q' ζ' p') (h0 : ∀ᵐ x ∂volume.restrict U, 0 ≤ ζ x)
    (h0' : ∀ᵐ x ∂volume.restrict U, 0 ≤ ζ' x) :
    ∀ᵐ x ∂volume.restrict U, ζ x ≤ ζ' x := by
  have hc := h.gauge.isCoeff
  have he := h.residual
  have hd : IsH1 U (fun x => ζ' x - 1 * ζ x) (p' - (1 : ℝ) • p) := by
    simpa [Pi.sub_def] using IsH1.sub hζ' hζ.toIsH1
  have key := h.comparison hC (hθ'.trans hθ) hd (fun φ hφ hφ0 => ?_) ?_
  · filter_upwards [key] with x hx
    linarith
  · rw [integral_quotient_sub hc he hζ' hζ.toIsH1 1 hφ,
      heq.integral_eq hc he hζ.toIsH1 hq hφ]
    have i1 := integrable_quotient (θ := θ') hc he hζ' hφ
    have i2 := integrable_mul_test ((hc.memLp_mul hζ'.memLp).const_mul (θ - θ')) hφ
    have e1 : ∫ x in U, (⟪flux ρ (-k) p' x + ζ' x • e x, ∇ φ x⟫ + θ * (ρ x * ζ' x) * φ x) =
        (∫ x in U, q' x * φ x) + ∫ x in U, (θ - θ') * (ρ x * ζ' x) * φ x := by
      rw [← heq'.integral_eq hc he hζ' hq' hφ, ← integral_add i1 i2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    have h1 : ∫ x in U, q x * φ x ≤ ∫ x in U, q' x * φ x :=
      integral_mono_ae (integrable_mul_test hq hφ) (integrable_mul_test hq' hφ)
        (hqq.mono fun x hx => mul_le_mul_of_nonneg_right hx (hφ0 x))
    have h2 : 0 ≤ ∫ x in U, (θ - θ') * (ρ x * ζ' x) * φ x := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [h0', ae_restrict_mem h.isOpen.measurableSet] with x hx hxU
      have := h.gauge.pos h.isOpen hxU
      exact mul_nonneg (mul_nonneg (sub_nonneg.2 hθ) (mul_nonneg this.le hx)) (hφ0 x)
    rw [e1]
    linarith
  · refine ⟨_, Bg.H10Sandwich.proof U h.isOpen _ ζ _ p ((IsH1.neg hd).posPart h.isOpen) hζ ?_⟩
    filter_upwards [h0, h0'] with x hx hx'
    exact ⟨le_max_right _ _, max_le (by linarith) hx⟩

/-- The potential is unique. -/
theorem Setting.potential_unique (hC : Good.QuotientComparison.Stmt) (h : Setting U η b ρ k e r)
    (hθ : 0 ≤ θ) {q ζ ζ' : Plane → ℝ} {p p' : Plane → Plane} (hq : MemLp q 2 (volume.restrict U))
    (hζ : IsH10 U ζ p) (heq : IsQuotientSol U ρ k e θ 0 q ζ p) (hζ' : IsH10 U ζ' p')
    (heq' : IsQuotientSol U ρ k e θ 0 q ζ' p') : ζ' =ᵐ[volume.restrict U] ζ := by
  have hc := h.gauge.isCoeff
  have he := h.residual
  have key : ∀ {ζ₁ ζ₂ : Plane → ℝ} {p₁ p₂ : Plane → Plane}, IsH10 U ζ₁ p₁ → IsH10 U ζ₂ p₂ →
      IsQuotientSol U ρ k e θ 0 q ζ₁ p₁ → IsQuotientSol U ρ k e θ 0 q ζ₂ p₂ →
      ∀ᵐ x ∂volume.restrict U, ζ₂ x ≤ ζ₁ x := by
    intro ζ₁ ζ₂ p₁ p₂ h1 h2 e1 e2
    have hd : IsH10 U (fun x => ζ₁ x - 1 * ζ₂ x) (p₁ - (1 : ℝ) • p₂) := by
      simpa [Pi.sub_def] using IsH10.sub h1 h2
    have := h.comparison hC hθ hd.toIsH1 (fun φ hφ _ => ?_)
      ⟨_, (IsH10.neg hd).posPart h.isOpen⟩
    · filter_upwards [this] with x hx
      linarith
    · rw [integral_quotient_sub hc he h1.toIsH1 h2.toIsH1 1 hφ,
        e1.integral_eq hc he h1.toIsH1 hq hφ, e2.integral_eq hc he h2.toIsH1 hq hφ]
      simp
  filter_upwards [key hζ hζ' heq heq', key hζ' hζ heq' heq] with x h1 h2
  exact le_antisymm h1 h2

end GoodPot

open GoodPot Spaces

/-- Lemma 8.7, second part, §8.3, proof §8.3. -/
theorem Good.PotentialOrder.proof_of (hC : Good.QuotientComparison.Stmt) :
    Good.PotentialOrder.Stmt := by
  intro U V η b ρ k e r θ θ' hU hV hUV hVb hη hb hb1 hr hg he hθ' hθ q ζ ζ' p p' hq hq0 hζ heq
    hζ' heq'
  have hSV : Setting V η b ρ k e r := ⟨hV, hVb, hη, hb, hb1, hr, hg, he⟩
  have hSU := hSV.mono hU hUV
  have hqU := hq.mono_measure (Measure.restrict_mono hUV le_rfl)
  have h1 := hSU.potential_nonneg hC (hθ'.trans hθ) hqU (ae_of_all _ hq0) hζ heq
  have h2 := ae_restrict_of_ae_restrict_of_subset hUV
    (hSV.potential_nonneg hC hθ' hq (ae_of_all _ hq0) hζ' heq')
  have h3 := hSU.le_of_source_le hC hθ' hθ hqU hqU (ae_of_all _ fun _ => le_rfl) hζ heq
    (hζ'.toIsH1.mono hU hUV) (heq'.mono hV.measurableSet hUV) h1 h2
  filter_upwards [h1, h3] with x hx hx'
  exact ⟨hx, hx'⟩

/-- `x.s8.potential`, §8.3, §8.4. -/
theorem Good.PotentialExists.proof_of (hC : Good.QuotientComparison.Stmt)
    (hP : Good.GaugeProduct.Stmt) (hA : Good.GaugeAdjoint.Stmt) (hK : Killed.Adjoint.Stmt) :
    Good.PotentialExists.Stmt := by
  intro Ω η b ρ k e r θ hΩ hΩb hη hb hb1 hr hg he hθ q hq
  have hS : Setting Ω η b ρ k e r := ⟨hΩ, hΩb, hη, hb, hb1, hr, hg, he⟩
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hq2 : MemLp q 2 (volume.restrict Ω) := hq.mono_exponent le_top
  obtain ⟨-, -, hwc, P, hw, hweq, -⟩ := hK Ω η θ b hΩ (.inr ⟨hθ, hΩb⟩) hb hb1 q hq2
  set w := killedAdjoint Ω η b θ q
  obtain ⟨p, hp⟩ := ((hP Ω η b ρ k e r hΩ hb hb1 hr hg w P).1 hw).2
  have hpos : ∀ x ∈ Ω, 0 < ρ x := fun x hx => hg.pos hΩ hx
  have hloc : ∀ {u : Plane → ℝ} {s : Plane → Plane}, IsH1 Ω u s → IsH1Loc Ω u s :=
    fun h z l hz => h.mono (isOpen_openSquare z l) (subset_closure.trans hz)
  have heq : IsQuotientSol Ω ρ k e θ 0 q (fun x => w x / ρ x) p := by
    refine (hA Ω η b ρ k e r hΩ hb hb1 hr hg θ w _ q P p (hloc hw.toIsH1) (hloc hp.toIsH1) ?_
      hq2).1 hweq
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [mul_div_cancel₀ _ (hpos x hx).ne']
  exact ⟨_, p, hwc.div (hg.continuousOn hΩ) fun x hx => (hpos x hx).ne', hp, heq,
    fun ζ' p' h1 h2 => hS.potential_unique hC hθ hq2 hp heq h1 h2⟩

end PlanarDrift
