module

public import PlanarDrift.Proofs.Density.TileSums.Centre
public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Statements.Good.Harnack
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Comparisons for Step 4 of the proof of Proposition 9.3 (§9.2): two positive solutions in a
good square, averages of one solution in a good square, and the numbers `Γ_a(w)`. That the density
is positive where it is used follows here from its averages, by Harnack's inequality. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift.DensTiles

/-! ### Good squares -/

lemma goodSquare_mono {η σ r δ δ' : ℝ} {b : Drift} {x : Plane} {S : ℝ} (h : δ ≤ δ')
    (h1 : δ' ≤ 1) (hg : IsGoodSquare η σ r δ b x S) : IsGoodSquare η σ r δ' b x S :=
  ⟨hg.eta_pos, hg.length_pos, hg.length_le, hg.sigma_mem, ⟨hg.delta_mem.1.trans_le h, h1⟩,
    ⟨hg.good.residual.trans (ENNReal.ofReal_le_ofReal h), fun z hz =>
      (hg.good.excess z hz).trans (ENNReal.ofReal_le_ofReal h)⟩⟩

lemma closedBall_subset_square {x : Plane} {S t : ℝ} (h : t < S / 2) :
    closedBall x t ⊆ openSquare x S := fun y hy i => by
  rw [mem_closedBall, dist_eq_norm] at hy
  exact (Hoelder.abs_apply_le_norm (y - x) i).trans_lt (hy.trans_lt h)

/-- Harnack's inequality in the closed disk with the radius `9S/25` around the centre of a good
square of side `S`, with the positivity of the density. -/
lemma exists_harnack (hG : Good.RingDensity.Stmt) (hH : Good.Harnack.Stmt)
    (hA : Density.SmallAverage.Stmt) :
    ∃ δ₁ C : ℝ, 0 < δ₁ ∧ 1 ≤ C ∧ ∀ (η σ r δ : ℝ) (b : Drift) (x a : Plane) (S s : ℝ),
      IsGoodSquare η σ r δ b x S → δ ≤ δ₁ → r / 8 ≤ s → ball a s ⊆ closedBall x (9 / 25 * S) →
      ∫ y, density η b r y * ringDensity s (y - a) ∈ Icc (1 / 2 : ℝ) 2 ∧
      ∀ w ∈ posSols η b (openSquare x S),
        (∀ y ∈ closedBall x (9 / 25 * S), 0 < density η b r y) ∧
        ∀ y ∈ closedBall x (9 / 25 * S), ∀ y' ∈ closedBall x (9 / 25 * S),
          w y / density η b r y ≤ C * (w y' / density η b r y') := by
  have hconv : Convex ℝ (openSquare (0 : Plane) 1) := by
    intro p hp q hq s t hs ht hst i
    have h1 := abs_lt.1 (hp i)
    have h2 := abs_lt.1 (hq i)
    simp only [PiLp.zero_apply, sub_zero] at h1 h2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero]
    obtain rfl : t = 1 - s := by linarith
    rw [abs_lt]
    constructor <;> rcases hs.eq_or_lt with rfl | hs' <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨δ₁, C, hδ₁, hC, hH⟩ := hH (openSquare 0 1) (closedBall 0 (9 / 25))
    (Norms.isOpen_openSquare 0 1) hconv.isPreconnected subset_rfl (isCompact_closedBall _ _)
    (closedBall_subset_square (by norm_num))
  obtain ⟨-, δ₂, hδ₂, hA⟩ := hA
  refine ⟨min δ₁ δ₂, max C 1, lt_min hδ₁ hδ₂.1, le_max_right _ _,
    fun η σ r δ b x a S s hg hδ hs hsub => ?_⟩
  have hS : 0 < S := hg.length_pos.trans_le hg.length_le
  have hs0 : 0 < s := by linarith [hg.length_pos]
  have hint := hA η σ r b x a S s (goodSquare_mono (hδ.trans (min_le_right _ _)) hδ₂.2 hg) hs
    (hsub.trans (closedBall_subset_square (by linarith)))
  refine ⟨hint, fun w hw => ?_⟩
  have himg : (fun y => x + S • y) '' openSquare 0 1 = openSquare x S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ i
      have h1 := hz i
      simp only [PiLp.zero_apply, sub_zero] at h1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
        abs_of_pos hS]
      nlinarith
    · intro hy
      refine ⟨S⁻¹ • (y - x), fun i => ?_, ?_⟩
      · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply, sub_zero,
          abs_mul, abs_inv, abs_of_pos hS]
        rw [inv_mul_lt_iff₀ hS]
        linarith [hy i]
      · simp only [smul_smul, mul_inv_cancel₀ hS.ne', one_smul, add_sub_cancel]
  have hmem : ∀ y ∈ closedBall x (9 / 25 * S), S⁻¹ • (y - x) ∈ closedBall (0 : Plane) (9 / 25) ∧
      x + S • (S⁻¹ • (y - x)) = y := fun y hy => by
    rw [mem_closedBall, dist_eq_norm] at hy
    refine ⟨?_, by simp only [smul_smul, mul_inv_cancel₀ hS.ne', one_smul, add_sub_cancel]⟩
    rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hS.le,
      inv_mul_le_iff₀ hS]
    linarith
  have hq : ∀ y ∈ closedBall x (9 / 25 * S), ∀ y' ∈ closedBall x (9 / 25 * S),
      w y / density η b r y ≤ C * (w y' / density η b r y') := fun y hy y' hy' => by
    have h1 := hH η σ r δ b x S hg (hδ.trans (min_le_left _ _)) w (by rw [himg]; exact hw) _
      (hmem y hy).1 _ (hmem y' hy').1
    rwa [(hmem y hy).2, (hmem y' hy').2] at h1
  have hw0 : ∀ y ∈ closedBall x (9 / 25 * S), 0 < w y := fun y hy =>
    hw.2 y (closedBall_subset_square (by linarith) hy)
  have hpos : ∀ y ∈ closedBall x (9 / 25 * S), 0 < density η b r y := by
    intro y₀ hy₀
    by_contra hρ
    rw [not_lt] at hρ
    have h1 : ∀ y ∈ closedBall x (9 / 25 * S), density η b r y ≤ 0 := fun y hy => by
      by_contra h2
      rw [not_le] at h2
      have h3 := div_pos (hw0 y hy) h2
      have h4 := div_nonpos_of_nonneg_of_nonpos (hw0 y₀ hy₀).le hρ
      have h5 := hq y hy y₀ hy₀
      nlinarith
    have h2 : ∫ y, density η b r y * ringDensity s (y - a) ≤ 0 := by
      refine integral_nonpos fun y => ?_
      change density η b r y * ringDensity s (y - a) ≤ 0
      by_cases h3 : ringDensity s (y - a) = 0
      · rw [h3, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg
          (h1 y (hsub (dist_lt_of_ring_ne_zero hG hs0 h3))) ((hG s hs0).2.1 _)
    linarith [hint.1]
  refine ⟨hpos, fun y hy y' hy' => (hq y hy y' hy').trans ?_⟩
  have h1 := div_pos (hw0 y' hy') (hpos y' hy')
  gcongr
  exact le_max_left _ _

/-- The average of a solution with the weight `ψ_s(· - a)`. -/
@[expose] noncomputable def ringMean (s : ℝ) (a : Plane) (w : Plane → ℝ) : ℝ :=
  ∫ x, ringDensity s (x - a) * w x

lemma abs_log_ringMean_sub_le {η r s C : ℝ} {b : Drift} {a : Plane} {w : Plane → ℝ} {V : Set Plane}
    {q : ℝ} (hG : Good.RingDensity.Stmt) (hs : 0 < s) (hV : ball a s ⊆ V) (hC : 1 ≤ C)
    (hwc : ContinuousOn w (closedBall a s))
    (hint : ∫ y, density η b r y * ringDensity s (y - a) ∈ Icc (1 / 2 : ℝ) 2) (hq : 0 < q)
    (hpos : ∀ y ∈ V, 0 < density η b r y)
    (h1 : ∀ y ∈ V, w y / density η b r y ≤ C * q) (h2 : ∀ y ∈ V, q ≤ C * (w y / density η b r y)) :
    0 < ringMean s a w ∧ |Real.log (ringMean s a w) - Real.log q| ≤ Real.log (2 * C) := by
  have := isProbabilityMeasure_ringMeasure hG hs a
  have hC0 : 0 < C := by linarith
  have e1 : ringMean s a w = ∫ x, w x ∂ringMeasure s a := (integral_ringMeasure hG hs a w).symm
  have e2 : ∫ y, density η b r y * ringDensity s (y - a) =
      ∫ y, density η b r y ∂ringMeasure s a := by
    rw [integral_ringMeasure hG hs]
    simp only [mul_comm]
  rw [e2] at hint
  have hρ : Integrable (density η b r) (ringMeasure s a) := by
    by_contra h
    rw [integral_undef h] at hint
    linarith [hint.1]
  have hwi := integrable_ringMeasure hG hs a hwc
  have hae := ae_ringMeasure hG hs a
  have hup : ringMean s a w ≤ 2 * C * q := by
    rw [e1]
    calc _ ≤ ∫ y, C * q * density η b r y ∂ringMeasure s a := by
          refine integral_mono_ae hwi (hρ.const_mul _) (hae.mono fun y hy => ?_)
          have := h1 y (hV hy)
          rwa [div_le_iff₀ (hpos y (hV hy))] at this
      _ ≤ C * q * 2 := by
          rw [integral_const_mul]
          gcongr
          exact hint.2
      _ = _ := by ring
  have hlo : q ≤ 2 * C * ringMean s a w := by
    have h3 : q * (1 / 2) ≤ C * ringMean s a w := by
      calc q * (1 / 2) ≤ q * ∫ y, density η b r y ∂ringMeasure s a := by
            gcongr
            exact hint.1
        _ = ∫ y, q * density η b r y ∂ringMeasure s a := (integral_const_mul _ _).symm
        _ ≤ ∫ y, C * w y ∂ringMeasure s a := by
            refine integral_mono_ae (hρ.const_mul _) (hwi.const_mul _) (hae.mono fun y hy => ?_)
            have := h2 y (hV hy)
            rwa [← mul_div_assoc, le_div_iff₀ (hpos y (hV hy))] at this
        _ = _ := by rw [integral_const_mul, e1]
    linarith
  have hJ : 0 < ringMean s a w := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  refine ⟨hJ, ?_⟩
  have h3 := Real.log_le_log hJ hup
  have h4 := Real.log_le_log hq hlo
  rw [Real.log_mul (by positivity) hq.ne'] at h3
  rw [Real.log_mul (by positivity) hJ.ne'] at h4
  rw [abs_le]
  constructor <;> linarith

lemma ringMean_pos (hG : Good.RingDensity.Stmt) {s : ℝ} (hs : 0 < s) {a : Plane} {w : Plane → ℝ}
    (hw : ContinuousOn w (closedBall a s)) (h0 : ∀ x ∈ closedBall a s, 0 < w x) :
    0 < ringMean s a w := by
  have := isProbabilityMeasure_ringMeasure hG hs a
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall a s).exists_isMinOn
    (nonempty_closedBall.2 hs.le) hw
  rw [ringMean, ← integral_ringMeasure hG hs]
  calc 0 < w x₀ := h0 x₀ hx₀
    _ = ∫ _, w x₀ ∂ringMeasure s a := by simp
    _ ≤ _ := integral_mono_ae (integrable_const _) (integrable_ringMeasure hG hs a hw)
        ((ae_ringMeasure hG hs a).mono fun x hx => hmin (ball_subset_closedBall hx))

/-! ### The numbers `Γ_a(w)` -/

/-- `Γ_a(w)` is bounded where Harnack's inequality holds for `w`. -/
lemma abs_logGap_le (hG : Good.RingDensity.Stmt) (hL : Density.LocalTerm.Stmt) {h C : ℝ}
    (hh : 0 < h) (hC : 0 < C) {a : Plane} {w : Plane → ℝ} (hw : ContinuousOn w (closedBall a h))
    (h0 : ∀ x ∈ closedBall a h, 0 < w x)
    (hH : ∀ x ∈ ball a h, ∀ x' ∈ ball a h, w x ≤ C * w x') :
    |logGap h a w| ≤ 2 * Real.log C := by
  have ha : a ∈ ball a h := mem_ball_self hh
  have ha0 := h0 a (ball_subset_closedBall ha)
  have h1 := hL.1 h a w (fun _ => 1) (Real.log (w a) - Real.log C) (Real.log (w a) + Real.log C)
    hh hw continuousOn_const (fun x hx => ⟨h0 x hx, one_pos⟩) fun x hx => by
      have hx0 := h0 x (ball_subset_closedBall hx)
      have h2 := Real.log_le_log hx0 (hH x hx a ha)
      have h3 := Real.log_le_log ha0 (hH a ha x hx)
      rw [Real.log_mul hC.ne' ha0.ne'] at h2
      rw [Real.log_mul hC.ne' hx0.ne'] at h3
      rw [div_one]
      constructor <;> linarith
  have h2 : logGap h a (fun _ => 1) = 0 := by
    simp only [logGap, logMean, mul_one, Real.log_one]
    rw [integral_sub_right_eq_self (ringDensity h), (hG h hh).2.2.2.1]
    simp
  rw [h2, sub_zero] at h1
  linarith

/-- The numbers `Γ_a` of two solutions whose quotients by a density satisfy Harnack's inequality. -/
lemma abs_logGap_sub_le (hL : Density.LocalTerm.Stmt) {h C : ℝ} (hh : 0 < h) (hC : 0 < C)
    {a : Plane} {w w' ρ : Plane → ℝ} (hw : ContinuousOn w (closedBall a h))
    (hw' : ContinuousOn w' (closedBall a h)) (h0 : ∀ x ∈ closedBall a h, 0 < w x ∧ 0 < w' x)
    (hρ : ∀ x ∈ ball a h, 0 < ρ x)
    (hH : ∀ x ∈ ball a h, ∀ x' ∈ ball a h, w x / ρ x ≤ C * (w x' / ρ x'))
    (hH' : ∀ x ∈ ball a h, ∀ x' ∈ ball a h, w' x / ρ x ≤ C * (w' x' / ρ x')) :
    |logGap h a w - logGap h a w'| ≤ 4 * Real.log C := by
  have ha : a ∈ ball a h := mem_ball_self hh
  have hlog : ∀ v : Plane → ℝ, (∀ x ∈ ball a h, 0 < v x) →
      (∀ x ∈ ball a h, ∀ x' ∈ ball a h, v x / ρ x ≤ C * (v x' / ρ x')) →
      ∀ x ∈ ball a h, |(Real.log (v x) - Real.log (ρ x)) -
        (Real.log (v a) - Real.log (ρ a))| ≤ Real.log C := by
    intro v hv hvH x hx
    have hx1 := div_pos (hv x hx) (hρ x hx)
    have ha1 := div_pos (hv a ha) (hρ a ha)
    have h2 := Real.log_le_log hx1 (hvH x hx a ha)
    have h3 := Real.log_le_log ha1 (hvH a ha x hx)
    rw [Real.log_mul hC.ne' ha1.ne', Real.log_div (hv x hx).ne' (hρ x hx).ne',
      Real.log_div (hv a ha).ne' (hρ a ha).ne'] at h2
    rw [Real.log_mul hC.ne' hx1.ne', Real.log_div (hv x hx).ne' (hρ x hx).ne',
      Real.log_div (hv a ha).ne' (hρ a ha).ne'] at h3
    rw [abs_le]
    constructor <;> linarith
  have hsub := ball_subset_closedBall (x := a) (ε := h)
  have h1 := hL.1 h a w w' (Real.log (w a) - Real.log (w' a) - 2 * Real.log C)
    (Real.log (w a) - Real.log (w' a) + 2 * Real.log C) hh hw hw' h0 fun x hx => by
      have h2 := abs_le.1 (hlog w (fun x hx => (h0 x (hsub hx)).1) hH x hx)
      have h3 := abs_le.1 (hlog w' (fun x hx => (h0 x (hsub hx)).2) hH' x hx)
      rw [Real.log_div (h0 x (hsub hx)).1.ne' (h0 x (hsub hx)).2.ne']
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  linarith

/-! ### Two squares at a distance of at most one -/

lemma abs_logMean_shift_le {r C : ℝ} (hr : 0 < r) {w : Plane → ℝ} {V : Set Plane}
    (hwc : ContinuousOn w V) (h0 : ∀ x ∈ V, 0 < w x) (hC : 0 < C) {z z' : Plane}
    (hz : closedBall z (3 / 4 * r) ⊆ V) (hz' : closedBall z' (3 / 4 * r) ⊆ V)
    (hH : ∀ x ∈ openSquare 0 r, w (x + z) ≤ C * w (x + z') ∧ w (x + z') ≤ C * w (x + z)) :
    |logMean r z w - logMean r z' w| ≤ Real.log C := by
  have hmem : ∀ z : Plane, ∀ x ∈ openSquare (0 : Plane) r, x + z ∈ closedBall z (3 / 4 * r) :=
    fun z x hx => by
      have := dist_le_of_mem_square hx
      rw [mem_closedBall]
      simpa [dist_eq_norm] using this
  have hcont : ∀ z : Plane, closedBall z (3 / 4 * r) ⊆ V →
      IntegrableOn (fun x => Real.log (w (x + z))) (openSquare 0 r) := fun z hz => by
    refine integrableOn_log (w := fun x => w (x + z)) (V := closedBall 0 (3 / 4 * r))
      ((hwc.mono hz).comp (by fun_prop) fun x hx => ?_) (fun x hx => h0 _ (hz ?_)) subset_rfl
    · simpa [dist_eq_norm] using hx
    · simpa [dist_eq_norm] using hx
  have hvol : 0 < volume.real (openSquare (0 : Plane) r) := by
    rw [Hoelder.volume_real_openSquare 0 hr.le]; positivity
  have e : logMean r z w - logMean r z' w = (volume.real (openSquare (0 : Plane) r))⁻¹ *
      ∫ x in openSquare 0 r, (Real.log (w (x + z)) - Real.log (w (x + z'))) := by
    have e1 := logMean_shift r 0 z w
    have e2 := logMean_shift r 0 z' w
    rw [zero_add] at e1 e2
    rw [← e1, ← e2, logMean, logMean, setAverage_eq, setAverage_eq,
      integral_sub (hcont z hz) (hcont z' hz'), smul_eq_mul, smul_eq_mul, mul_sub]
  rw [e, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ hvol, mul_comm, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const (Spaces.volume_openSquare_ne_top 0 r).lt_top
      fun x hx => ?_
  have hx1 := h0 _ (hz (hmem z x hx))
  have hx2 := h0 _ (hz' (hmem z' x hx))
  have h2 := Real.log_le_log hx1 (hH x hx).1
  have h3 := Real.log_le_log hx2 (hH x hx).2
  rw [Real.log_mul hC.ne' hx2.ne'] at h2
  rw [Real.log_mul hC.ne' hx1.ne'] at h3
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

end PlanarDrift.DensTiles
