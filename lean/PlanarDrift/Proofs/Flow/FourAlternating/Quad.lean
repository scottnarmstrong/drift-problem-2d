module

public import PlanarDrift.Proofs.Flow.CouplingB.KitTerm

/-! For `Flow.FourAlternating.Stmt` (§7.6): one term with four corrections, as in
`Proofs/Flow/CouplingB/KitTerm.lean`, with a leading part which is a general linear combination of
the products `∫𝖣'_0 x_i ∫𝖣'_r x_j ∫𝖣'_s x_k ∫𝖣'_{s+w} x_l`. The expectation of the leading part,
summed over `r` and `w`, is `Z₀²` times the sum of the coefficients with `i = j` and `k = l`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FourAlt

open CouplingB

/-- The indices of four coordinates. -/
abbrev Idx : Type := Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- The product of the integrals of four corrections, applied to coordinates. -/
@[expose] noncomputable def quad {ℓ : ℕ} (I : SourceSpace →L[ℝ] ℝ) (q : Idx) (A A' B B' : Op ℓ) :
    ℝ :=
  (I (A (LocalSpace.coord ℓ q.1)) * I (A' (LocalSpace.coord ℓ q.2.1))) *
    (I (B (LocalSpace.coord ℓ q.2.2.1)) * I (B' (LocalSpace.coord ℓ q.2.2.2)))

/-- The leading part with the coefficients `m`. -/
@[expose] noncomputable def quadLead {ℓ : ℕ} (I : SourceSpace →L[ℝ] ℝ) (m : Idx → ℝ)
    (A A' B B' : Op ℓ) : ℝ := ∑ q, m q * quad I q A A' B B'

/-- The sum over the positions in the pairs of the expectation of the leading part. -/
@[expose] noncomputable def quadForm (Z : ℝ) (m : Idx → ℝ) : ℝ :=
  ∑ q, m q * ((if q.1 = q.2.1 then Z else 0) * if q.2.2.1 = q.2.2.2 then Z else 0)

variable {ℓ : ℕ} {a : ℝ} {μ : Measure Drift} [IsProbabilityMeasure μ]
  {c : Drift → (Fin 2 → ℤ) → Op ℓ}

theorem continuous_quad (I : SourceSpace →L[ℝ] ℝ) (q : Idx) :
    Continuous fun x : Op ℓ × Op ℓ × Op ℓ × Op ℓ => quad I q x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold quad
  fun_prop

theorem continuous_quadLead (I : SourceSpace →L[ℝ] ℝ) (m : Idx → ℝ) :
    Continuous fun x : Op ℓ × Op ℓ × Op ℓ × Op ℓ =>
      quadLead I m x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold quadLead
  exact continuous_finsetSum _ fun q _ => (continuous_quad I q).const_mul (m q)

/-- The expectation of the leading part. -/
theorem integral_quadLead (hc : Centred ℓ a μ c) {I : SourceSpace →L[ℝ] ℝ}
    (hI : ∀ u, I u = u.integral) (m : Idx → ℝ) (s r w : Fin 2 → ℤ) :
    ∫ q, quadLead I m (c q.1 0) (c q.1 r) (c q.2 s) (c q.2 (s + w)) ∂(μ.prod μ) =
      ∑ q, m q * (pairMoment μ c q.1 q.2.1 r * pairMoment μ c q.2.2.1 q.2.2.2 w) := by
  have key : ∀ {T : Op ℓ} (v : LocalSpace ℓ), ‖T‖ ≤ a →
      |I (T v)| ≤ ‖I‖ * (a * ‖v‖) := fun v hT => by
    rw [← Real.norm_eq_abs]
    exact (I.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_of_opNorm_le _ hT v) (norm_nonneg I))
  have hint : ∀ i : Idx, Integrable (fun q : Drift × Drift =>
      m i * quad I i (c q.1 0) (c q.1 r) (c q.2 s) (c q.2 (s + w))) (μ.prod μ) := fun i => by
    refine Integrable.const_mul (integrable_four hc (continuous_quad I i) r s (s + w)
      (M := (‖I‖ * (a * ‖LocalSpace.coord ℓ i.1‖)) * (‖I‖ * (a * ‖LocalSpace.coord ℓ i.2.1‖)) *
        ((‖I‖ * (a * ‖LocalSpace.coord ℓ i.2.2.1‖)) *
          (‖I‖ * (a * ‖LocalSpace.coord ℓ i.2.2.2‖))))
      fun A A' B B' h1 h2 h3 h4 _ _ _ _ => ?_) (m i)
    simp only [quad]
    rw [abs_mul, abs_mul, abs_mul]
    have n1 := key (LocalSpace.coord ℓ i.1) h1
    have n2 := key (LocalSpace.coord ℓ i.2.1) h2
    have n3 := key (LocalSpace.coord ℓ i.2.2.1) h3
    have n4 := key (LocalSpace.coord ℓ i.2.2.2) h4
    have p1 := (abs_nonneg _).trans n1
    have p3 := (abs_nonneg _).trans n3
    exact mul_le_mul (mul_le_mul n1 n2 (abs_nonneg _) p1) (mul_le_mul n3 n4 (abs_nonneg _) p3)
      (by positivity) (mul_nonneg p1 ((abs_nonneg _).trans n2))
  simp only [quadLead]
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  congr 1
  simp only [quad]
  rw [integral_prod_mul (fun b => I (c b 0 (LocalSpace.coord ℓ i.1)) *
    I (c b r (LocalSpace.coord ℓ i.2.1))) fun b => I (c b s (LocalSpace.coord ℓ i.2.2.1)) *
      I (c b (s + w) (LocalSpace.coord ℓ i.2.2.2)),
    hc.integral_shift (G := fun q => I (q.1 (LocalSpace.coord ℓ i.2.2.1)) *
      I (q.2 (LocalSpace.coord ℓ i.2.2.2))) (by fun_prop) s w]
  simp only [pairMoment, hI]

/-- One term: the sum over the positions of the difference between two lengths is that of the
leading part, up to the sum of the errors. -/
theorem sum_sub {Q A : ℝ} (hμ : IsDriftLaw μ Q) {D : Drift → Op ℓ}
    (hD : IsCorrection ℓ A D) (hc : Centred ℓ a μ (centredAt μ D))
    {I : SourceSpace →L[ℝ] ℝ} (hI : ∀ u, I u = u.integral) {F F' : TermFun ℓ} (hF : IsTerm a F)
    (hF' : IsTerm a F') {m m' : (Fin 2 → ℤ) → Idx → ℝ} {S δ ρ : (Fin 2 → ℤ) → ℝ}
    (hS0 : ∀ s, 0 ≤ S s) (hδ0 : ∀ s, 0 ≤ δ s) (hρ0 : ∀ s, 0 ≤ ρ s)
    (hS : Summable S) (hSS : Summable fun s => S s * δ s * ρ s)
    (h : ∀ s r w : Fin 2 → ℤ, ‖r‖ ≤ ℓ → ‖w‖ ≤ ℓ → ∀ A A' B B' : Op ℓ, ‖A‖ ≤ a → ‖A'‖ ≤ a →
      ‖B‖ ≤ a → ‖B'‖ ≤ a → A (LocalSpace.one ℓ) = 0 → A' (LocalSpace.one ℓ) = 0 →
      B (LocalSpace.one ℓ) = 0 → B' (LocalSpace.one ℓ) = 0 →
      Approx (S s) (δ s) (ρ s) (F s r w A A' B B') (F' s r w A A' B B')
        (quadLead I (m s) A A' B B') (quadLead I (m' s) A A' B B')) :
    Summable (expect μ (centredAt μ D) F) ∧ Summable (expect μ (centredAt μ D) F') ∧
    (Summable fun s => quadForm (leadingStrength μ D) (m' s) -
      quadForm (leadingStrength μ D) (m s)) ∧
    |(∑' p, expect μ (centredAt μ D) F' p - ∑' p, expect μ (centredAt μ D) F p) -
      ∑' s, (quadForm (leadingStrength μ D) (m' s) -
        quadForm (leadingStrength μ D) (m s))| ≤
      (2 * ℓ + 1) ^ 4 * ∑' s, S s * δ s * ρ s := by
  set c := centredAt μ D with hcdef
  let L : ((Fin 2 → ℤ) → Idx → ℝ) → (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ := fun m p =>
    ∑ q, m p.1 q * (pairMoment μ c q.1 q.2.1 p.2.1 * pairMoment μ c q.2.2.1 q.2.2.2 p.2.2)
  have hLz : ∀ t p, ¬(‖p.2.1‖ ≤ ℓ ∧ ‖p.2.2‖ ≤ ℓ) → L t p = 0 := fun t p hp => by
    have : ∀ j k j' k', pairMoment μ c j k p.2.1 * pairMoment μ c j' k' p.2.2 = 0 := by
      intro j k j' k'
      by_cases hr : ‖p.2.1‖ ≤ ℓ
      · rw [hc.pairMoment_far j' k' (not_le.1 fun hw => hp ⟨hr, hw⟩), mul_zero]
      · rw [hc.pairMoment_far j k (not_le.1 hr), zero_mul]
    simp only [L, this, mul_zero, Finset.sum_const_zero]
  -- the sum over `r` and `w`
  have hLs : ∀ t s, HasSum (fun q => L t (s, q)) (quadForm (leadingStrength μ D) (t s)) := by
    intro t s
    refine hasSum_sum fun e _ => HasSum.mul_left _ ?_
    have h1 : ∀ j k, HasSum (pairMoment μ c j k)
        (if j = k then leadingStrength μ D else 0) := fun j k => by
      rw [← sum_pairMoment hμ hD]
      exact (summable_of_hasFiniteSupport (hc.finite_support j k)).hasSum
    refine (h1 _ _).mul (h1 _ _) (summable_of_hasFiniteSupport ?_)
    refine ((hc.finite_support e.1 e.2.1).prod
      (hc.finite_support e.2.2.1 e.2.2.2)).subset fun q hq => ?_
    exact ⟨left_ne_zero_of_mul hq, right_ne_zero_of_mul hq⟩
  -- the bounds for fixed points
  have bd : ∀ {F : TermFun ℓ}, IsTerm a F → (∀ s r w : Fin 2 → ℤ, ‖r‖ ≤ ℓ → ‖w‖ ≤ ℓ →
      ∀ A A' B B' : Op ℓ, ‖A‖ ≤ a → ‖A'‖ ≤ a →
      ‖B‖ ≤ a → ‖B'‖ ≤ a → A (LocalSpace.one ℓ) = 0 → A' (LocalSpace.one ℓ) = 0 →
      B (LocalSpace.one ℓ) = 0 → B' (LocalSpace.one ℓ) = 0 → |F s r w A A' B B'| ≤ S s) →
      Summable (expect μ c F) := fun {F} hF hb => by
    refine (sum_box (ℓ := ℓ) hS hS0 (fun p hr hw => ?_) fun p hp => hF.expect_far hc hp).1
    rw [hF.expect_eq hc]
    exact abs_integral_le (fun q => hb p.1 p.2.1 p.2.2 hr hw (c q.1 0) (c q.1 p.2.1) (c q.2 p.1)
        (c q.2 (p.1 + p.2.2))
        (hc.bound _ _) (hc.bound _ _) (hc.bound _ _) (hc.bound _ _) (hc.one _ _)
        (hc.one _ _) (hc.one _ _) (hc.one _ _))
  have s1 := bd hF fun s r w hr hw A A' B B' h1 h2 h3 h4 h5 h6 h7 h8 =>
    (h s r w hr hw A A' B B' h1 h2 h3 h4 h5 h6 h7 h8).val
  have s2 := bd hF' fun s r w hr hw A A' B B' h1 h2 h3 h4 h5 h6 h7 h8 =>
    (h s r w hr hw A A' B B' h1 h2 h3 h4 h5 h6 h7 h8).val'
  obtain ⟨s3, s4⟩ := sum_box (ℓ := ℓ) (f := fun p => (expect μ c F' p - expect μ c F p) -
      (L m' p - L m p)) hSS (fun s => by have := hS0 s; have := hδ0 s; have := hρ0 s; positivity)
    (fun p hr hw => by
      have i1 := fun t M hM => integrable_four hc (continuous_quadLead I t) p.2.1 p.1 (p.1 + p.2.2)
        (M := M) hM
      have j1 := i1 (m p.1) (S p.1) fun A A' B B' h1 h2 h3 h4 h5 h6 h7 h8 =>
        (h p.1 p.2.1 p.2.2 hr hw A A' B B' h1 h2 h3 h4 h5 h6 h7 h8).main
      have j2 := i1 (m' p.1) (S p.1) fun A A' B B' h1 h2 h3 h4 h5 h6 h7 h8 =>
        (h p.1 p.2.1 p.2.2 hr hw A A' B B' h1 h2 h3 h4 h5 h6 h7 h8).main'
      have k1 := hF.integrable hc p
      have k2 := hF'.integrable hc p
      have e1 := integral_quadLead hc hI (m p.1) p.1 p.2.1 p.2.2
      have e2 := integral_quadLead hc hI (m' p.1) p.1 p.2.1 p.2.2
      simp only [L]
      rw [hF.expect_eq hc, hF'.expect_eq hc, ← e1, ← e2, ← integral_sub k2 k1, ← integral_sub j2 j1]
      refine (congrArg abs (integral_sub (k2.sub k1) (j2.sub j1))).symm.trans_le ?_
      exact abs_integral_le (fun q => (h p.1 p.2.1 p.2.2 hr hw (c q.1 0) (c q.1 p.2.1) (c q.2 p.1)
          (c q.2 (p.1 + p.2.2)) (hc.bound _ _) (hc.bound _ _) (hc.bound _ _) (hc.bound _ _)
          (hc.one _ _) (hc.one _ _) (hc.one _ _) (hc.one _ _)).abs_sub_le))
    fun p hp => by
      simp only [hF.expect_far hc hp, hF'.expect_far hc hp, hLz _ p hp, sub_zero]
  have s5 : Summable fun p => L m' p - L m p := by
    refine ((s2.sub s1).sub s3).congr fun p => ?_
    ring
  have hfib : ∀ s, HasSum (fun q => L m' (s, q) - L m (s, q))
      (quadForm (leadingStrength μ D) (m' s) - quadForm (leadingStrength μ D) (m s)) :=
    fun s => (hLs m' s).sub (hLs m s)
  have h6 := s5.hasSum.prod_fiberwise hfib
  refine ⟨s1, s2, h6.summable, ?_⟩
  rw [h6.tsum_eq, ← s2.tsum_sub s1, ← (s2.sub s1).tsum_sub s5]
  exact s4

end PlanarDrift.FourAlt
