module

public import PlanarDrift.Proofs.Flow.CouplingB.FourSums
public import PlanarDrift.Proofs.Flow.CouplingB.LongBond
public import PlanarDrift.Proofs.Flow.Diffusivity.FourSecond
public import PlanarDrift.Proofs.Flow.FourReturn.Odd

/-! `Flow.FourReturn.Stmt`, §7.6: the difference between `K'` and `K` of the pairing `ABBA`
is at most `Λ (ε⁴ K⁻¹ + ε⁵ K)`. The leading parts of the two bonds between `A` and `B` are inserted
for all positions; the sum of the leading part is zero, and the errors are summed by
`CouplingB.exists_error_sum`. -/

public section

open MeasureTheory Set

namespace PlanarDrift.FourReturn

open CouplingB (slopeBond Approx OscApprox rate relErr)
open FlowDiff (Oper OscBd Cor Level Levels momOp pairOp LogBd)
open FourKit

/-- The points of `ABBA`: `(s, s + e, a)`. -/
@[expose] def abbaPts : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃ (Fin 3 → Fin 2 → ℤ) where
  toFun q := ![q.1, q.1 + q.2.2, q.2.1]
  invFun p := (p 0, p 2, p 1 - p 0)
  left_inv q := by simp
  right_inv p := by funext j; fin_cases j <;> simp

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}
  {G ε K K' : ℝ} {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

/-- The operator of `ABBA` at the points `0`, `s`, `s + e`, `a`. -/
theorem meanPaired_abbaPts (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T)
    (s a e : Fin 2 → ℤ) : FlowDiff.meanPaired μ D Rm pairABBA (abbaPts (s, a, e)) =
      pairedChain μ D pairABBA (pts s a e) ![Rm (0 - s), Rm (-e), Rm (s + e - a)] := by
  have e1 : s - (s + e) = -e := by abel
  rw [meanPaired_eq hc h, ← e1]
  rfl

/-- The expectation of `ABBA` and its leading part, for fixed positions. -/
theorem abba_approx (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Levels G ε K K' ℓ Rm Rm' T)
    {I : SourceSpace →L[ℝ] ℝ} {p w δ ρ : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) (hδ : 0 ≤ δ)
    (hρ : (K ^ 2)⁻¹ ≤ ρ) {s : Fin 2 → ℤ} {t t' : Fin 2 → ℝ}
    (hβ : ∀ (x : Fin 2 → ℤ) (c : ℝ), (c = 1 ∧ ‖x - s‖ ≤ 2 * ℓ ∨ c = -1 ∧ ‖x + s‖ ≤ 2 * ℓ) →
      OscApprox (p * w) δ ρ (Rm x) (Rm' x) (slopeBond ℓ I fun j => c * t j)
        (slopeBond ℓ I fun j => c * t' j)) {a e : Fin 2 → ℤ} (ha : ‖a‖ ≤ ℓ) (he : ‖e‖ ≤ ℓ) :
    Approx (48 * G ^ 2 * (2 * A) ^ 4 * p ^ 2 * w ^ 2) δ ρ
      (pairedChain μ D pairABBA (pts s a e) ![Rm (0 - s), Rm (-e), Rm (s + e - a)])
      (pairedChain μ D pairABBA (pts s a e) ![Rm' (0 - s), Rm' (-e), Rm' (s + e - a)])
      (pairedChain μ D pairABBA (pts s a e)
        ![slopeBond ℓ I fun j => -1 * t j, Rm (-e), slopeBond ℓ I fun j => 1 * t j])
      (pairedChain μ D pairABBA (pts s a e)
        ![slopeBond ℓ I fun j => -1 * t' j, Rm' (-e), slopeBond ℓ I fun j => 1 * t' j]) := by
  have hG := h.fst.one_le
  have hG0 : 0 ≤ G := by linarith
  have hK : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have hρ0 := hK.trans hρ
  have hℓ := h.fst.side
  have hG2 : G ≤ 3 * G ^ 2 := by nlinarith
  have b0 := hβ (0 - s) (-1) (.inr ⟨rfl, by simp⟩)
  have b2 := hβ (s + e - a) 1 (.inl ⟨rfl, by
    rw [show s + e - a - s = e - a by abel]
    linarith [norm_sub_le e a]⟩)
  have b1 : OscApprox (3 * G ^ 2) δ ρ (Rm (-e)) (Rm' (-e)) (Rm (-e)) (Rm' (-e)) := by
    refine oscApprox_self (by positivity) hδ hρ0 (fun u => (h.fst.osc_le _ u).trans (by gcongr))
      (fun u => (h.snd.osc_le _ u).trans (by gcongr)) fun u => (h.bond _ u).trans ?_
    have h1 : 1 + ‖latticePoint (-e)‖ ≤ 3 * G := by
      have := FlowDiff.norm_lattice_le (-e)
      rw [norm_neg] at this
      linarith
    calc _ ≤ G * ρ * (3 * G) * ‖u‖ := by gcongr
      _ = _ := by ring
  have k := approx_pairedChain hc pairABBA (pts s a e) hδ hρ0 (S := ![p * w, 3 * G ^ 2, p * w])
    (β := ![Rm (0 - s), Rm (-e), Rm (s + e - a)])
    (β' := ![Rm' (0 - s), Rm' (-e), Rm' (s + e - a)])
    (Y := ![slopeBond ℓ I fun j => -1 * t j, Rm (-e), slopeBond ℓ I fun j => 1 * t j])
    (Y' := ![slopeBond ℓ I fun j => -1 * t' j, Rm' (-e), slopeBond ℓ I fun j => 1 * t' j])
    (fun j => by fin_cases j <;> simp <;> positivity)
    (fun j => by fin_cases j; exacts [b0, b1, b2])
  have e1 : 16 * (2 * A) ^ 4 * ((![p * w, 3 * G ^ 2, p * w] : Fin 3 → ℝ) 0 *
      (![p * w, 3 * G ^ 2, p * w] : Fin 3 → ℝ) 1 * (![p * w, 3 * G ^ 2, p * w] : Fin 3 → ℝ) 2) =
      48 * G ^ 2 * (2 * A) ^ 4 * p ^ 2 * w ^ 2 := by
    simp only [Matrix.cons_val]; ring
  rwa [e1] at k

/-- The sum over the positions: the leading part has the sum zero. -/
theorem abba_sub_le (hc : Cor μ ℓ A D) (hε1 : ε ≤ 1)
    (h : Levels G ε K K' ℓ Rm Rm' (∫ d, D d ∂μ)) {I : SourceSpace →L[ℝ] ℝ}
    (hI : ∀ u, I u = u.integral)
    (hodd : ∀ i, (momOp (pairOp μ D Rm) 1 (LocalSpace.coord ℓ i)).IsOdd)
    (hodd' : ∀ i, (momOp (pairOp μ D Rm') 1 (LocalSpace.coord ℓ i)).IsOdd)
    {p : ℝ} {w δ ρ : (Fin 2 → ℤ) → ℝ} (hp : 0 ≤ p) (hw : ∀ s, 0 ≤ w s) (hδ : ∀ s, 0 ≤ δ s)
    (hρ : ∀ s, (K ^ 2)⁻¹ ≤ ρ s) (hS : Summable fun s => w s ^ 2 * δ s * ρ s)
    {t t' : (Fin 2 → ℤ) → Fin 2 → ℝ}
    (hβ : ∀ (s x : Fin 2 → ℤ) (c : ℝ), (c = 1 ∧ ‖x - s‖ ≤ 2 * ℓ ∨ c = -1 ∧ ‖x + s‖ ≤ 2 * ℓ) →
      OscApprox (p * w s) (δ s) (ρ s) (Rm x) (Rm' x) (slopeBond ℓ I fun j => c * t s j)
        (slopeBond ℓ I fun j => c * t' s j)) :
    |diffusivityPairing μ K' Rm' D pairABBA - diffusivityPairing μ K Rm D pairABBA| ≤
      (2 * ℓ + 1) ^ 4 * (3888 * G ^ 5 * (2 * A) ^ 4 * p ^ 2 * ∑' s, w s ^ 2 * δ s * ρ s) := by
  have hG := h.fst.one_le
  have hG0 : 0 ≤ G := by linarith
  have hℓ := h.fst.side
  have hK : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have hρ0 := fun s => hK.trans (hρ s)
  set T := ∫ d, D d ∂μ with hT
  -- the terms and their leading parts
  let O : ((Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) → (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) →
    Oper ℓ := fun β q => pairedChain μ D pairABBA (pts q.1 q.2.1 q.2.2)
      ![β (0 - q.1), β (-q.2.2), β (q.1 + q.2.2 - q.2.1)]
  let L : ((Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) → ((Fin 2 → ℤ) → Fin 2 → ℝ) →
    (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) → Oper ℓ := fun β t q =>
      pairedChain μ D pairABBA (pts q.1 q.2.1 q.2.2)
        ![slopeBond ℓ I fun j => -1 * t q.1 j, β (-q.2.2), slopeBond ℓ I fun j => 1 * t q.1 j]
  let f : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ := fun q =>
    secondMoment K' Rm' T (O Rm' q) q.2.1 - secondMoment K Rm T (O Rm q) q.2.1
  let l : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ := fun q =>
    secondMoment K' Rm' T (L Rm' t' q) q.2.1 - secondMoment K Rm T (L Rm t q) q.2.1
  choose Φ hΦ using h.fst.exists_second
  choose Φ' hΦ' using h.snd.exists_second
  -- the sums over the positions
  have s1 : HasSum f (diffusivityPairing μ K' Rm' D pairABBA -
      diffusivityPairing μ K Rm D pairABBA) := by
    have k1 := (FlowDiff.summable_paired Flow.ClusterAll.proof hc h.fst pairABBA).hasSum
    have k2 := (FlowDiff.summable_paired Flow.ClusterAll.proof hc h.snd pairABBA).hasSum
    rw [← FlowDiff.diffusivityPairing_eq hc h.fst] at k1
    rw [← FlowDiff.diffusivityPairing_eq hc h.snd] at k2
    refine ((abbaPts.hasSum_iff.2 k2).sub (abbaPts.hasSum_iff.2 k1)).congr_fun fun q => ?_
    obtain ⟨s, a, e⟩ := q
    simp only [Function.comp_apply, meanPaired_abbaPts hc h.fst, meanPaired_abbaPts hc h.snd]
    rfl
  have e0 : ∀ s, 81 * G ^ 3 * (48 * G ^ 2 * (2 * A) ^ 4 * p ^ 2 * w s ^ 2 * δ s * ρ s) =
      3888 * G ^ 5 * (2 * A) ^ 4 * p ^ 2 * (w s ^ 2 * δ s * ρ s) := fun s => by ring
  have far : ∀ q : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ), ¬(‖q.2.1‖ ≤ ℓ ∧ ‖q.2.2‖ ≤ ℓ) →
      f q = 0 ∧ l q = 0 := fun q hq => by
    simp only [f, l, O, L, abba_far hc _ _ _ _ hq, ← hΦ, ← hΦ', map_zero, sub_self, and_self]
  obtain ⟨s2, s3⟩ := CouplingB.sum_box (ℓ := ℓ) (f := fun q => f q - l q)
    (hS.mul_left (3888 * G ^ 5 * (2 * A) ^ 4 * p ^ 2))
    (fun s => by have := hδ s; have := hρ0 s; positivity) (fun q ha he => by
      obtain ⟨s, a, e⟩ := q
      have k := abba_approx hc h hp (hw s) (hδ s) (hρ s) (hβ s) ha he
      have k2 := abs_second_approx h hε1 k (pairedChain_one hc _ _ _) (pairedChain_one hc _ _ _)
        (pairedChain_one hc _ _ _) (pairedChain_one hc _ _ _) (hδ s) (hρ s) a
      refine k2.trans ?_
      have k3 : 1 + ‖latticePoint a‖ ≤ 3 * G := by
        have := FlowDiff.norm_lattice_le a
        change ‖a‖ ≤ ℓ at ha
        linarith
      have := hδ s
      have := hρ0 s
      rw [← e0]
      calc _ ≤ 27 * G ^ 2 * ((3 * G) *
            (48 * G ^ 2 * (2 * A) ^ 4 * p ^ 2 * w s ^ 2 * δ s * ρ s)) := by gcongr
        _ = _ := by ring) fun q hq => by simp only [(far q hq).1, (far q hq).2, sub_zero]
  -- the sum of the leading part
  have s4 : Summable l := (s1.summable.sub s2).congr fun q => by ring
  have s5 : ∑' q, l q = 0 := by
    rw [s4.tsum_prod]
    refine (tsum_congr fun s => ?_).trans tsum_zero
    refine (tsum_eq_sum (s := FlowDiff.box ℓ ×ˢ FlowDiff.box ℓ) fun q hq => ?_).trans ?_
    · refine (far (s, q) fun hq' => hq ?_).2
      exact Finset.mem_product.2 ⟨FlowDiff.mem_box.2 hq'.1, FlowDiff.mem_box.2 hq'.2⟩
    · rw [Finset.sum_product]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [l, L, ← hΦ, ← hΦ']
      rw [Finset.sum_sub_distrib, ← map_sum, ← map_sum, sum_lead_eq_zero hc hI hodd',
        sum_lead_eq_zero hc hI hodd, map_zero, map_zero, sub_zero]
  rw [s1.summable.tsum_sub s4, s1.tsum_eq, s5, sub_zero, tsum_mul_left] at s3
  exact s3

/-- The sources `𝖬 x_i` are odd, for the bond `𝖱̄`. -/
theorem isOdd_lawBond {Q σ g : ℝ} {L : ℕ} (hμ : IsDriftLaw μ Q) (hD : IsCorrection ℓ A D)
    (hc : Cor μ ℓ A D) {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    (hr : IsRange L g σ K ℓ A) (hR : IsFreeBond σ K ℓ R)
    (hT : IsMeanCorrection ℓ A (∫ d, D d ∂μ))
    (h1 : ∀ m x, Summable fun y => ((R (x - y)).comp (∫ d, D d ∂μ)).comp
      (bornBond (1 - (K ^ 2)⁻¹) R (∫ d, D d ∂μ) m y))
    (h2 : ∀ x, Summable fun m => bornBond (1 - (K ^ 2)⁻¹) R (∫ d, D d ∂μ) m x) (i : Fin 2) :
    (momOp (pairOp μ D (lawBond μ K R D)) 1 (LocalSpace.coord ℓ i)).IsOdd := by
  have hS := Flow.SpaceBasic.proof
  obtain ⟨Sd, Ss, h⟩ := FlowDiff.exists_refl Flow.SpaceMaps.proof hr.three_le
  have b1 := FlowDiff.comp_refl hS h (hT.symm FlowDiff.refl FlowDiff.isSquareSymm_refl)
  exact isOdd_coord hμ hD hc hS hr.three_le h
    (FlowDiff.meanBond_refl (FlowDiff.freeBond_refl hS h hr.three_le hR) b1 h1 h2) b1 i

end PlanarDrift.FourReturn

namespace PlanarDrift

open FlowDiff FourReturn in
/-- `ABBA`, §7.6. -/
theorem Flow.FourReturn.proof : Flow.FourReturn.Stmt := by
  intro L
  have hMB := Flow.MeanBond.proof
  have hMD := Flow.MeanDot.proof
  have hMC := Flow.MeanCorrection.proof
  obtain ⟨I, hI⟩ := FlowCoup.exists_integral
  obtain ⟨C₁, g₁, hg₁, H1⟩ := exists_levels hMB hMD (Flow.MeanSum.proof_of Flow.FreeSum.proof) L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := hMB L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := CouplingB.exists_oscApprox (Flow.LongBond.proof_of hMB hMD) hMB hMD
    hI L
  obtain ⟨C₄, hC₄, H4⟩ := CouplingB.exists_error_sum
  obtain ⟨C, hC⟩ := ((((LogBd.const (by norm_num : (0 : ℝ) ≤ 81 * 3888 * 16 * 33)).mul
    (LogBd.const hC₄)).mul ((LogBd.logs C₁).pow 11)).mul ((LogBd.logs L).pow 4)).mul
      ((LogBd.logs C₃).pow 2)
  refine ⟨C, min g₁ (min g₂ g₃), by positivity, fun g σ K K' A ℓ R R' D μ _ Q hg h2 hμ hD => ?_⟩
  have hr := h2.range
  have hgm := hr.g_mem
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hK := hr.length_mem.1
  have hK0 : 0 < K := by linarith
  have hg1 := hg.trans (min_le_left _ _)
  have hg2 := hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg3 := hg.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc := Cor.of hMC (Flow.Isolated.proof_of hMC) hμ hℓ hD
  have hT : IsMeanCorrection ℓ A (∫ d, D d ∂μ) := (hMC μ Q hμ ℓ A D hℓ hD).1.2
  have hl : Levels (logs C₁ g) (g ^ (49 / 100 : ℝ)) K K' ℓ (lawBond μ K R D) (lawBond μ K' R' D)
    (∫ d, D d ∂μ) := H1 g σ K K' A ℓ R R' _ hg1 h2 hT
  obtain ⟨a1, a2, -⟩ := H2 g σ K A ℓ R _ hg2 hr h2.free hT
  obtain ⟨b1, b2, -⟩ := H2 g σ K' A ℓ R' _ hg2 h2.range' h2.free' hT
  have aβ := H3 g σ K K' A ℓ R R' _ hg3 h2 hT
  have hF := (hC g hgm).2
  obtain ⟨hε, hε1⟩ := eps_mem hgm
  have p1 : 0 ≤ logs L g := logs_nonneg hgm.1 hgm.2.le
  have p3 : 0 ≤ logs C₃ g := logs_nonneg hgm.1 hgm.2.le
  have hG := hl.fst.one_le
  have hside := hl.fst.side
  have hside1 := hl.fst.one_le_side
  have hA := hc.nonneg
  have hA1 := hr.size_le
  set ε := g ^ (49 / 100 : ℝ)
  set G := logs C₁ g
  obtain ⟨-, w2, w3⟩ := H4 K K' (2 * (ε * K)) ℓ hK h2.le h2.le_two hℓ (by positivity)
  have key := abba_sub_le hc hε1 hl hI (isOdd_lawBond hμ hD hc hr h2.free hT a1 a2)
    (isOdd_lawBond hμ hD hc h2.range' h2.free' hT b1 b2) p3
    (fun s => weight_nonneg' 1 (1 / 10) (K' + ℓ) s)
    (fun s => CouplingB.relErr_nonneg (by positivity : 0 ≤ 2 * (ε * K)) ℓ s)
    (ρ := CouplingB.rate K) (fun s => by
      rw [CouplingB.rate]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by linarith [norm_nonneg (latticePoint s)]))) w2
    (t := fun s j => (1 - (K ^ 2)⁻¹) * CouplingB.farSlope σ K ℓ j s)
    (t' := fun s j => (1 - (K' ^ 2)⁻¹) * CouplingB.farSlope σ K' ℓ j s)
    (fun s x c hx => by
      have h6 := aβ s x c hx
      have e7 : ∀ γ k : ℝ, (fun j => c * (γ * CouplingB.farSlope σ k ℓ j s)) =
          fun j => γ * (c * CouplingB.farSlope σ k ℓ j s) :=
        fun γ k => funext fun j => mul_left_comm _ _ _
      rw [e7, e7]
      exact h6)
  refine key.trans ?_
  have hU : ∑' s, Bg.weight 1 (1 / 10) (K' + ℓ) s ^ 2 * CouplingB.relErr (2 * (ε * K)) ℓ s *
      CouplingB.rate K s ≤ 33 * C₄ * G ^ 2 * (K⁻¹ + ε * K) := by
    refine w3.trans ?_
    calc _ ≤ C₄ * G ^ 2 * (33 * (K⁻¹ + ε * K)) := by
          gcongr
          have : 0 ≤ ε * K := by positivity
          linarith
      _ = _ := by ring
  have hU0 : 0 ≤ ∑' s, Bg.weight 1 (1 / 10) (K' + ℓ) s ^ 2 *
      CouplingB.relErr (2 * (ε * K)) ℓ s * CouplingB.rate K s :=
    tsum_nonneg fun s => mul_nonneg (mul_nonneg (sq_nonneg _)
      (CouplingB.relErr_nonneg (by positivity) ℓ s)) (CouplingB.rate_nonneg K s)
  have h3 : 2 * (ℓ : ℝ) + 1 ≤ 3 * G := by linarith
  generalize (∑' s, Bg.weight 1 (1 / 10) (K' + ℓ) s ^ 2 *
    CouplingB.relErr (2 * (ε * K)) ℓ s * CouplingB.rate K s) = U at hU hU0 ⊢
  calc _ ≤ (3 * G) ^ 4 * (3888 * G ^ 5 * (2 * (logs L g * ε)) ^ 4 * logs C₃ g ^ 2 *
        (33 * C₄ * G ^ 2 * (K⁻¹ + ε * K))) := by
        gcongr
    _ = (81 * 3888 * 16 * 33 * C₄ * G ^ 11 * logs L g ^ 4 * logs C₃ g ^ 2) *
        (ε ^ 4 * K⁻¹ + ε ^ 5 * K) := by ring
    _ ≤ _ := by gcongr

end PlanarDrift
