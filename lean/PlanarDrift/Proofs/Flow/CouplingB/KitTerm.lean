module

public import PlanarDrift.Proofs.Flow.CouplingB.Approx
public import PlanarDrift.Proofs.Flow.CouplingB.KitProb

/-! For `Flow.FourLong.Stmt` (`u.s7.count`, §7.6): one of the four pairings, as a function of
the points `s`, `r`, `w`: the letters `A` are at `0` and `r`, the letters `B` at `s` and `s+w`. The
expectation vanishes unless `r` and `w` have norm at most `ℓ`; the leading part gives `Z₀²` times a
quadratic form in the slopes. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.CouplingB

/-- The operators from data to sources. -/
abbrev Op (ℓ : ℕ) : Type := LocalSpace ℓ →L[ℝ] SourceSpace

/-- The value of a pairing for the operators at `0`, `r`, `s`, `s+w`. -/
abbrev TermFun (ℓ : ℕ) : Type := (Fin 2 → ℤ) → (Fin 2 → ℤ) → (Fin 2 → ℤ) →
  Op ℓ → Op ℓ → Op ℓ → Op ℓ → ℝ

structure IsTerm {ℓ : ℕ} (a : ℝ) (F : TermFun ℓ) : Prop where
  cont : ∀ s r w, Continuous fun x : Op ℓ × Op ℓ × Op ℓ × Op ℓ =>
    F s r w x.1 x.2.1 x.2.2.1 x.2.2.2
  linA : ∀ s r w A B B', IsLinearIn fun A' => F s r w A A' B B'
  linB : ∀ s r w A A' B, IsLinearIn fun B' => F s r w A A' B B'
  bdd : ∀ s r w, ∃ M, ∀ A A' B B', ‖A‖ ≤ a → ‖A'‖ ≤ a → ‖B‖ ≤ a → ‖B'‖ ≤ a →
    |F s r w A A' B B'| ≤ M

/-- The expectation `𝔼'` for the points `s`, `r`, `w`. -/
@[expose] noncomputable def expect {ℓ : ℕ} (μ : Measure Drift) (c : Drift → (Fin 2 → ℤ) → Op ℓ)
    (F : TermFun ℓ) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  ∫ b, ∫ b', F p.1 p.2.1 p.2.2 (c b 0) (c b p.2.1) (c b' p.1) (c b' (p.1 + p.2.2)) ∂μ ∂μ

/-- The leading part of a pairing, for the slopes `t`. -/
@[expose] noncomputable def lead {ℓ : ℕ} (I : SourceSpace →L[ℝ] ℝ) (ς : ℝ)
    (e : Fin 2 → Fin 2 → Fin 2 × Fin 2 × Fin 2 × Fin 2) (t : Fin 2 → ℝ) (A A' B B' : Op ℓ) : ℝ :=
  ς * ∑ j, ∑ k, t j * t k * ((I (A (LocalSpace.coord ℓ (e j k).1)) *
    I (A' (LocalSpace.coord ℓ (e j k).2.1))) * (I (B (LocalSpace.coord ℓ (e j k).2.2.1)) *
      I (B' (LocalSpace.coord ℓ (e j k).2.2.2))))

/-- The quadratic form in the slopes, for the leading part. -/
@[expose] noncomputable def leadForm (Z ς : ℝ)
    (e : Fin 2 → Fin 2 → Fin 2 × Fin 2 × Fin 2 × Fin 2) (t : Fin 2 → ℝ) : ℝ :=
  ς * ∑ j, ∑ k, t j * t k * ((if (e j k).1 = (e j k).2.1 then Z else 0) *
    if (e j k).2.2.1 = (e j k).2.2.2 then Z else 0)

variable {ℓ : ℕ} {a : ℝ} {μ : Measure Drift} [IsProbabilityMeasure μ]
  {c : Drift → (Fin 2 → ℤ) → Op ℓ}

omit [IsProbabilityMeasure μ] in
theorem strong_four (hc : Centred ℓ a μ c) {G : Op ℓ × Op ℓ × Op ℓ × Op ℓ → ℝ}
    (hG : Continuous G) (r s v : Fin 2 → ℤ) :
    StronglyMeasurable fun q : Drift × Drift => G (c q.1 0, c q.1 r, c q.2 s, c q.2 v) :=
  hG.comp_stronglyMeasurable (((hc.meas 0).comp_measurable measurable_fst).prodMk
    (((hc.meas r).comp_measurable measurable_fst).prodMk
      (((hc.meas s).comp_measurable measurable_snd).prodMk
        ((hc.meas v).comp_measurable measurable_snd))))

theorem integrable_four (hc : Centred ℓ a μ c) {G : Op ℓ × Op ℓ × Op ℓ × Op ℓ → ℝ}
    (hG : Continuous G) (r s v : Fin 2 → ℤ) {M : ℝ}
    (hM : ∀ A A' B B' : Op ℓ, ‖A‖ ≤ a → ‖A'‖ ≤ a → ‖B‖ ≤ a → ‖B'‖ ≤ a → A (LocalSpace.one ℓ) = 0 →
      A' (LocalSpace.one ℓ) = 0 → B (LocalSpace.one ℓ) = 0 → B' (LocalSpace.one ℓ) = 0 →
      |G (A, A', B, B')| ≤ M) :
    Integrable (fun q : Drift × Drift => G (c q.1 0, c q.1 r, c q.2 s, c q.2 v)) (μ.prod μ) :=
  Integrable.of_bound (strong_four hc hG r s v).aestronglyMeasurable M (.of_forall fun _ =>
    hM _ _ _ _ (hc.bound _ _) (hc.bound _ _) (hc.bound _ _) (hc.bound _ _) (hc.one _ _)
      (hc.one _ _) (hc.one _ _) (hc.one _ _))

theorem IsTerm.integrable (hc : Centred ℓ a μ c) {F : TermFun ℓ} (hF : IsTerm a F)
    (p : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Integrable (fun q : Drift × Drift => F p.1 p.2.1 p.2.2 (c q.1 0) (c q.1 p.2.1) (c q.2 p.1)
      (c q.2 (p.1 + p.2.2))) (μ.prod μ) := by
  obtain ⟨M, hM⟩ := hF.bdd p.1 p.2.1 p.2.2
  exact integrable_four hc (hF.cont p.1 p.2.1 p.2.2) p.2.1 p.1 (p.1 + p.2.2)
    fun A A' B B' h1 h2 h3 h4 _ _ _ _ => hM A A' B B' h1 h2 h3 h4

theorem IsTerm.expect_eq (hc : Centred ℓ a μ c) {F : TermFun ℓ} (hF : IsTerm a F)
    (p : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    expect μ c F p = ∫ q, F p.1 p.2.1 p.2.2 (c q.1 0) (c q.1 p.2.1) (c q.2 p.1)
      (c q.2 (p.1 + p.2.2)) ∂(μ.prod μ) :=
  integral_integral (f := fun b b' => F p.1 p.2.1 p.2.2 (c b 0) (c b p.2.1) (c b' p.1)
      (c b' (p.1 + p.2.2))) (hF.integrable hc p)

/-- The pairs `A` and `B` are local. -/
theorem IsTerm.expect_far (hc : Centred ℓ a μ c) {F : TermFun ℓ} (hF : IsTerm a F)
    {p : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)} (h : ¬(‖p.2.1‖ ≤ ℓ ∧ ‖p.2.2‖ ≤ ℓ)) :
    expect μ c F p = 0 := by
  obtain ⟨s, r, w⟩ := p
  obtain ⟨M, hM⟩ := hF.bdd s r w
  have hC := hF.cont s r w
  by_cases hr : ‖r‖ ≤ ℓ
  · have hw : (ℓ : ℝ) < ‖w‖ := not_le.1 fun hw => h ⟨hr, hw⟩
    refine (integral_congr_ae (.of_forall fun b => ?_)).trans (integral_zero _ _)
    have hG : Continuous fun q : Op ℓ × Op ℓ => F s r w (c b 0) (c b r) q.1 q.2 :=
      hC.comp (f := fun q : Op ℓ × Op ℓ => (c b 0, c b r, q.1, q.2)) (by fun_prop)
    exact (hc.integral_shift hG s w).trans (hc.integral_far hG (fun B => hF.linB s r w _ _ B)
      (fun A B hA hB => hM _ _ _ _ (hc.bound _ _) (hc.bound _ _) hA hB) hw)
  · have e := integral_integral_swap (f := fun b b' => F s r w (c b 0) (c b r) (c b' s)
      (c b' (s + w))) (hF.integrable hc (s, r, w))
    refine e.trans ((integral_congr_ae (.of_forall fun b => ?_)).trans (integral_zero _ _))
    have hG : Continuous fun q : Op ℓ × Op ℓ => F s r w q.1 q.2 (c b s) (c b (s + w)) :=
      hC.comp (f := fun q : Op ℓ × Op ℓ => (q.1, q.2, c b s, c b (s + w))) (by fun_prop)
    exact hc.integral_far hG (fun A => hF.linA s r w A _ _)
      (fun A B hA hB => hM _ _ _ _ hA hB (hc.bound _ _) (hc.bound _ _)) (not_le.1 hr)

theorem continuous_lead (I : SourceSpace →L[ℝ] ℝ) (ς : ℝ)
    (e : Fin 2 → Fin 2 → Fin 2 × Fin 2 × Fin 2 × Fin 2) (t : Fin 2 → ℝ) :
    Continuous fun x : Op ℓ × Op ℓ × Op ℓ × Op ℓ => lead I ς e t x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold lead
  fun_prop

/-- The expectation of the leading part. -/
theorem integral_lead (hc : Centred ℓ a μ c) {I : SourceSpace →L[ℝ] ℝ}
    (hI : ∀ u, I u = u.integral) (ς : ℝ) (e : Fin 2 → Fin 2 → Fin 2 × Fin 2 × Fin 2 × Fin 2)
    (t : Fin 2 → ℝ) (s r w : Fin 2 → ℤ) :
    ∫ q, lead I ς e t (c q.1 0) (c q.1 r) (c q.2 s) (c q.2 (s + w)) ∂(μ.prod μ) =
      ς * ∑ j, ∑ k, t j * t k * (pairMoment μ c (e j k).1 (e j k).2.1 r *
        pairMoment μ c (e j k).2.2.1 (e j k).2.2.2 w) := by
  have key : ∀ {T : Op ℓ} (v : LocalSpace ℓ), ‖T‖ ≤ a →
      |I (T v)| ≤ ‖I‖ * (a * ‖v‖) := fun v hT => by
    rw [← Real.norm_eq_abs]
    exact (I.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_of_opNorm_le _ hT v) (norm_nonneg I))
  have hint : ∀ (i j k l : Fin 2) (C : ℝ), Integrable (fun q : Drift × Drift =>
      C * ((I (c q.1 0 (LocalSpace.coord ℓ i)) * I (c q.1 r (LocalSpace.coord ℓ j))) *
        (I (c q.2 s (LocalSpace.coord ℓ k)) * I (c q.2 (s + w) (LocalSpace.coord ℓ l)))))
        (μ.prod μ) := fun i j k l C => by
    refine Integrable.const_mul (integrable_four hc (G := fun x =>
      (I (x.1 (LocalSpace.coord ℓ i)) * I (x.2.1 (LocalSpace.coord ℓ j))) *
        (I (x.2.2.1 (LocalSpace.coord ℓ k)) * I (x.2.2.2 (LocalSpace.coord ℓ l)))) (by fun_prop)
      r s (s + w)
      (M := (‖I‖ * (a * ‖LocalSpace.coord ℓ i‖)) * (‖I‖ * (a * ‖LocalSpace.coord ℓ j‖)) *
        ((‖I‖ * (a * ‖LocalSpace.coord ℓ k‖)) * (‖I‖ * (a * ‖LocalSpace.coord ℓ l‖))))
      fun A A' B B' h1 h2 h3 h4 _ _ _ _ => ?_) C
    rw [abs_mul, abs_mul, abs_mul]
    have n1 := key (LocalSpace.coord ℓ i) h1
    have n2 := key (LocalSpace.coord ℓ j) h2
    have n3 := key (LocalSpace.coord ℓ k) h3
    have n4 := key (LocalSpace.coord ℓ l) h4
    have p1 := (abs_nonneg _).trans n1
    have p3 := (abs_nonneg _).trans n3
    exact mul_le_mul (mul_le_mul n1 n2 (abs_nonneg _) p1) (mul_le_mul n3 n4 (abs_nonneg _) p3)
      (by positivity) (mul_nonneg p1 ((abs_nonneg _).trans n2))
  have hval : ∀ i j k l : Fin 2, ∫ q : Drift × Drift,
      (I (c q.1 0 (LocalSpace.coord ℓ i)) * I (c q.1 r (LocalSpace.coord ℓ j))) *
        (I (c q.2 s (LocalSpace.coord ℓ k)) * I (c q.2 (s + w) (LocalSpace.coord ℓ l)))
        ∂(μ.prod μ) = pairMoment μ c i j r * pairMoment μ c k l w := fun i j k l => by
    rw [integral_prod_mul (fun b => I (c b 0 (LocalSpace.coord ℓ i)) *
      I (c b r (LocalSpace.coord ℓ j))) fun b => I (c b s (LocalSpace.coord ℓ k)) *
        I (c b (s + w) (LocalSpace.coord ℓ l)),
      hc.integral_shift (G := fun q => I (q.1 (LocalSpace.coord ℓ k)) *
        I (q.2 (LocalSpace.coord ℓ l))) (by fun_prop) s w]
    simp only [pairMoment, hI]
  simp only [lead]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    hint _ _ _ _ _]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hint _ _ _ _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, hval]

/-- The points of norm at most `ℓ`. -/
@[expose] def box (ℓ : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(ℓ : ℤ)) ℓ

theorem mem_box {z : Fin 2 → ℤ} : z ∈ box ℓ ↔ ‖z‖ ≤ ℓ := by
  rw [box, Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg ℓ)]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, Int.norm_eq_abs, ← abs_le]
  exact_mod_cast Iff.rfl

theorem card_box : ((box ℓ).card : ℝ) = (2 * ℓ + 1) ^ 2 := by
  have h : (box ℓ).card = (2 * ℓ + 1) ^ 2 := by
    rw [box, Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  rw [h]; push_cast; ring

/-- A sum over `s`, `r`, `w` with a bound which depends on `s` only and is zero unless `r`, `w` are
in the box. -/
theorem sum_box {f : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ} {h : (Fin 2 → ℤ) → ℝ}
    (hh : Summable h) (h0 : ∀ s, 0 ≤ h s)
    (hf : ∀ p, ‖p.2.1‖ ≤ ℓ → ‖p.2.2‖ ≤ ℓ → |f p| ≤ h p.1)
    (hz : ∀ p, ¬(‖p.2.1‖ ≤ ℓ ∧ ‖p.2.2‖ ≤ ℓ) → f p = 0) :
    Summable f ∧ |∑' p, f p| ≤ (2 * ℓ + 1) ^ 4 * ∑' s, h s := by
  classical
  let i : (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ := fun q => if q ∈ box ℓ ×ˢ box ℓ then 1 else 0
  have hi : HasSum i ((2 * ℓ + 1) ^ 4) := by
    have h1 : HasSum i (∑ q ∈ box ℓ ×ˢ box ℓ, i q) :=
      hasSum_sum_of_ne_finset_zero fun q hq => ite_eq_right hq
    have h2 : ∑ q ∈ box ℓ ×ˢ box ℓ, i q = (2 * ℓ + 1) ^ 4 := by
      rw [Finset.sum_congr rfl fun q hq => ite_eq_left hq, Finset.sum_const, Finset.card_product,
        nsmul_eq_mul, mul_one]
      push_cast
      rw [card_box]
      ring
    rwa [h2] at h1
  have i0 : ∀ q, 0 ≤ i q := fun q => by simp only [i]; split_ifs <;> norm_num
  have hs := hh.mul_of_nonneg hi.summable h0 i0
  have hb : ∀ p, ‖f p‖ ≤ h p.1 * i p.2 := fun p => by
    by_cases hp : ‖p.2.1‖ ≤ ℓ ∧ ‖p.2.2‖ ≤ ℓ
    · have : i p.2 = 1 := ite_eq_left (Finset.mem_product.2 ⟨mem_box.2 hp.1, mem_box.2 hp.2⟩)
      rw [this, mul_one]
      exact hf p hp.1 hp.2
    · rw [hz p hp, norm_zero]
      exact mul_nonneg (h0 _) (i0 _)
  refine ⟨Summable.of_norm_bounded hs hb, ?_⟩
  have h3 := tsum_of_norm_bounded (hh.hasSum.mul hi hs) hb
  rwa [mul_comm] at h3

theorem abs_integral_le {G : Drift × Drift → ℝ} {M : ℝ} (h : ∀ q, |G q| ≤ M) :
    |∫ q, G q ∂(μ.prod μ)| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := μ.prod μ) (f := G) (C := M) (.of_forall h)
  simpa using this

/-- One pairing: the sum over the positions of the difference between two lengths is that of the
leading part, up to the sum of the errors. -/
theorem IsTerm.sum_sub {Q A : ℝ} (hμ : IsDriftLaw μ Q) {D : Drift → Op ℓ}
    (hD : IsCorrection ℓ A D) (hc : Centred ℓ a μ (centredAt μ D))
    {I : SourceSpace →L[ℝ] ℝ} (hI : ∀ u, I u = u.integral) {F F' : TermFun ℓ} (hF : IsTerm a F)
    (hF' : IsTerm a F') {ς : ℝ} {e : Fin 2 → Fin 2 → Fin 2 × Fin 2 × Fin 2 × Fin 2}
    {t t' : (Fin 2 → ℤ) → Fin 2 → ℝ} {S δ ρ : (Fin 2 → ℤ) → ℝ}
    (hS0 : ∀ s, 0 ≤ S s) (hδ0 : ∀ s, 0 ≤ δ s) (hρ0 : ∀ s, 0 ≤ ρ s)
    (hS : Summable S) (hSS : Summable fun s => S s * δ s * ρ s)
    (h : ∀ s r w : Fin 2 → ℤ, ‖r‖ ≤ ℓ → ‖w‖ ≤ ℓ → ∀ A A' B B' : Op ℓ, ‖A‖ ≤ a → ‖A'‖ ≤ a →
      ‖B‖ ≤ a → ‖B'‖ ≤ a → A (LocalSpace.one ℓ) = 0 → A' (LocalSpace.one ℓ) = 0 →
      B (LocalSpace.one ℓ) = 0 → B' (LocalSpace.one ℓ) = 0 →
      Approx (S s) (δ s) (ρ s) (F s r w A A' B B') (F' s r w A A' B B')
        (lead I ς e (t s) A A' B B') (lead I ς e (t' s) A A' B B')) :
    (Summable fun s => leadForm (leadingStrength μ D) ς e (t' s) -
      leadForm (leadingStrength μ D) ς e (t s)) ∧
    |(∑' p, expect μ (centredAt μ D) F' p - ∑' p, expect μ (centredAt μ D) F p) -
      ∑' s, (leadForm (leadingStrength μ D) ς e (t' s) -
        leadForm (leadingStrength μ D) ς e (t s))| ≤
      (2 * ℓ + 1) ^ 4 * ∑' s, S s * δ s * ρ s := by
  set c := centredAt μ D with hcdef
  let L : ((Fin 2 → ℤ) → Fin 2 → ℝ) → (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ := fun t p =>
    ς * ∑ j, ∑ k, t p.1 j * t p.1 k * (pairMoment μ c (e j k).1 (e j k).2.1 p.2.1 *
        pairMoment μ c (e j k).2.2.1 (e j k).2.2.2 p.2.2)
  have hLz : ∀ t p, ¬(‖p.2.1‖ ≤ ℓ ∧ ‖p.2.2‖ ≤ ℓ) → L t p = 0 := fun t p hp => by
    have : ∀ j k j' k', pairMoment μ c j k p.2.1 * pairMoment μ c j' k' p.2.2 = 0 := by
      intro j k j' k'
      by_cases hr : ‖p.2.1‖ ≤ ℓ
      · rw [hc.pairMoment_far j' k' (not_le.1 fun hw => hp ⟨hr, hw⟩), mul_zero]
      · rw [hc.pairMoment_far j k (not_le.1 hr), zero_mul]
    simp only [L, this, mul_zero, Finset.sum_const_zero]
  -- the sum over `r` and `w`
  have hLs : ∀ t s, HasSum (fun q => L t (s, q)) (leadForm (leadingStrength μ D) ς e (t s)) := by
    intro t s
    refine HasSum.mul_left ς (hasSum_sum fun j _ => hasSum_sum fun k _ => HasSum.mul_left _ ?_)
    have h1 : ∀ j k, HasSum (pairMoment μ c j k)
        (if j = k then leadingStrength μ D else 0) := fun j k => by
      rw [← sum_pairMoment hμ hD]
      exact (summable_of_hasFiniteSupport (hc.finite_support j k)).hasSum
    refine (h1 _ _).mul (h1 _ _) (summable_of_hasFiniteSupport ?_)
    refine ((hc.finite_support (e j k).1 (e j k).2.1).prod
      (hc.finite_support (e j k).2.2.1 (e j k).2.2.2)).subset fun q hq => ?_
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
      (L t' p - L t p)) hSS (fun s => by have := hS0 s; have := hδ0 s; have := hρ0 s; positivity)
    (fun p hr hw => by
      have i1 := fun t M hM => integrable_four hc (continuous_lead I ς e t) p.2.1 p.1 (p.1 + p.2.2)
        (M := M) hM
      have j1 := i1 (t p.1) (S p.1) fun A A' B B' h1 h2 h3 h4 h5 h6 h7 h8 =>
        (h p.1 p.2.1 p.2.2 hr hw A A' B B' h1 h2 h3 h4 h5 h6 h7 h8).main
      have j2 := i1 (t' p.1) (S p.1) fun A A' B B' h1 h2 h3 h4 h5 h6 h7 h8 =>
        (h p.1 p.2.1 p.2.2 hr hw A A' B B' h1 h2 h3 h4 h5 h6 h7 h8).main'
      have k1 := hF.integrable hc p
      have k2 := hF'.integrable hc p
      have e1 := integral_lead hc hI ς e (t p.1) p.1 p.2.1 p.2.2
      have e2 := integral_lead hc hI ς e (t' p.1) p.1 p.2.1 p.2.2
      simp only [L]
      rw [hF.expect_eq hc, hF'.expect_eq hc, ← e1, ← e2, ← integral_sub k2 k1, ← integral_sub j2 j1]
      refine (congrArg abs (integral_sub (k2.sub k1) (j2.sub j1))).symm.trans_le ?_
      exact abs_integral_le (fun q => (h p.1 p.2.1 p.2.2 hr hw (c q.1 0) (c q.1 p.2.1) (c q.2 p.1)
          (c q.2 (p.1 + p.2.2)) (hc.bound _ _) (hc.bound _ _) (hc.bound _ _) (hc.bound _ _)
          (hc.one _ _) (hc.one _ _) (hc.one _ _) (hc.one _ _)).abs_sub_le))
    fun p hp => by
      simp only [hF.expect_far hc hp, hF'.expect_far hc hp, hLz _ p hp, sub_zero]
  have s5 : Summable fun p => L t' p - L t p := by
    refine ((s2.sub s1).sub s3).congr fun p => ?_
    ring
  have hfib : ∀ s, HasSum (fun q => L t' (s, q) - L t (s, q))
      (leadForm (leadingStrength μ D) ς e (t' s) - leadForm (leadingStrength μ D) ς e (t s)) :=
    fun s => (hLs t' s).sub (hLs t s)
  have h6 := s5.hasSum.prod_fiberwise hfib
  refine ⟨h6.summable, ?_⟩
  rw [h6.tsum_eq, ← s2.tsum_sub s1, ← (s2.sub s1).tsum_sub s5]
  exact s4

end PlanarDrift.CouplingB
