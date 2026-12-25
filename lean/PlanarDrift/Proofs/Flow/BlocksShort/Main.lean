module

public import PlanarDrift.Statements.Flow.Six
public import PlanarDrift.Proofs.Flow.BlocksShort.Sums
public import PlanarDrift.Proofs.Flow.Bonds.MeanBond
public import PlanarDrift.Proofs.Flow.Bonds.MeanSum
public import PlanarDrift.Proofs.Flow.Clusters.Isolated
public import PlanarDrift.Proofs.Flow.Diffusivity.Bounds
public import PlanarDrift.Proofs.Flow.FreeSum.FreeSum
public import PlanarDrift.Proofs.Flow.MeanDot.Main
public import PlanarDrift.Proofs.Flow.Space.MeanCorrection

/-! `Flow.BlocksShort.Stmt`, §7.6: the consecutive divisions of five and six corrections
contribute at most `Λ ε⁵` and `Λ ε⁶`, without a factor `K`. -/

public section

open MeasureTheory Set PlanarDrift.FlowDiff
open PlanarDrift.FlowBonds (osc_le)

namespace PlanarDrift.FlowBlocks

/-! ### The consecutive divisions -/

private theorem five_aux : ∀ a₀ a₁ a₂ a₃ a₄ : Fin 2, a₀ = 0 → a₀ ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ a₃ →
    a₃ ≤ a₄ → (∀ k, 2 ≤ (if a₀ = k then 1 else 0) + (if a₁ = k then 1 else 0) +
      (if a₂ = k then 1 else 0) + (if a₃ = k then 1 else 0) + (if a₄ = k then 1 else 0)) →
    ![a₀, a₁, a₂, a₃, a₄] = ![0, 0, 1, 1, 1] ∨ ![a₀, a₁, a₂, a₃, a₄] = ![0, 0, 0, 1, 1] := by
  decide

private theorem six_aux : ∀ a₁ a₂ a₃ a₄ a₅ : Fin 3,
    a₁ ≤ a₂ ∧ a₂ ≤ a₃ ∧ a₃ ≤ a₄ ∧ a₄ ≤ a₅ → (∀ k, (if 0 = k then 1 else 0) +
      (if a₁ = k then 1 else 0) + (if a₂ = k then 1 else 0) + (if a₃ = k then 1 else 0) +
      (if a₄ = k then 1 else 0) + (if a₅ = k then 1 else 0) = 2) →
    a₁ = 0 ∧ a₂ = 1 ∧ a₃ = 1 ∧ a₄ = 2 ∧ a₅ = 2 := by
  decide

theorem five_cases {c : Fin 5 → Fin 2} (h : IsFiveBlocks c) (hc : IsConsecutive c) :
    c = ![0, 0, 1, 1, 1] ∨ c = ![0, 0, 0, 1, 1] := by
  have e : c = ![c 0, c 1, c 2, c 3, c 4] := by funext j; fin_cases j <;> rfl
  rw [e]
  refine five_aux _ _ _ _ _ h.1 (hc (by decide)) (hc (by decide)) (hc (by decide))
    (hc (by decide)) fun k => ?_
  have h1 := h.2 k
  rwa [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_five] at h1

theorem six_cases {c : Fin 6 → Fin 3} (h : IsSixBlocks c) (hc : IsConsecutive c) :
    c = ![0, 0, 1, 1, 2, 2] := by
  have e : c = ![c 0, c 1, c 2, c 3, c 4, c 5] := by funext j; fin_cases j <;> rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := six_aux (c 1) (c 2) (c 3) (c 4) (c 5)
    ⟨hc (by decide), hc (by decide), hc (by decide), hc (by decide)⟩ fun k => by
      have h1 := h.2.1 k
      rwa [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_six, h.1] at h1
  rw [e, h.1, h1, h2, h3, h4, h5]

end PlanarDrift.FlowBlocks

namespace PlanarDrift

open FlowBlocks in
theorem Flow.BlocksShort.proof : Flow.BlocksShort.Stmt := by
  intro L
  have hMS : Flow.MeanSum.Stmt := Flow.MeanSum.proof_of Flow.FreeSum.proof
  obtain ⟨C₁, g₁, hg₁, H1⟩ := exists_levels Flow.MeanBond.proof Flow.MeanDot.proof hMS L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := Flow.MeanBond.proof L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := hMS L
  have b1 := LogBd.logs C₁
  have b3 := LogBd.logs C₃
  have c2 : LogBd fun g => 2 * logs L g := (LogBd.const zero_le_two).mul (LogBd.logs L)
  obtain ⟨C₅, h5⟩ := (((LogBd.const (by norm_num : (0 : ℝ) ≤ 17 * 1250 ^ 2)).mul
    (b1.pow 16)).mul b3).mul (c2.pow 5)
  obtain ⟨C₆, h6⟩ := (((LogBd.const (by norm_num : (0 : ℝ) ≤ 25 * 1250 ^ 3)).mul
    (b1.pow 23)).mul (b3.pow 2)).mul (c2.pow 6)
  refine ⟨max C₅ C₆, min g₁ (min g₂ g₃), by positivity,
    fun g σ K A ℓ R D μ _ Q hg hr hR hμ hD => ?_⟩
  have hgm := hr.g_mem
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hK := hr.length_mem.1
  have hc := Cor.of Flow.MeanCorrection.proof (Flow.Isolated.proof_of Flow.MeanCorrection.proof)
    hμ hℓ hD
  have hT : IsMeanCorrection ℓ A (∫ d, D d ∂μ) :=
    (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  have h2l : IsTwoLengths L g σ K K ℓ A R R := ⟨hr, hr, le_rfl, by linarith, hR, hR⟩
  have hl : Level (logs C₁ g) K ℓ (lawBond μ K R D) (∫ d, D d ∂μ) :=
    (H1 g σ K K A ℓ R R _ (hg.trans (min_le_left _ _)) h2l hT).fst
  obtain ⟨s1, s2, -⟩ := H2 g σ K A ℓ R _ (hg.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hr hR hT
  obtain ⟨m1, -, m3, -⟩ := H3 g σ K K A ℓ R R _ _ _
    (hg.trans ((min_le_right _ _).trans (min_le_right _ _))) h2l hT rfl rfl
  have p1 : 0 ≤ logs C₁ g := logs_nonneg hgm.1 hgm.2.le
  have p2 : 0 ≤ logs L g := logs_nonneg hgm.1 hgm.2.le
  have p3 : 0 ≤ logs C₃ g := logs_nonneg hgm.1 hgm.2.le
  -- the reflection
  obtain ⟨Sd, Ss, h⟩ := exists_refl Flow.SpaceMaps.proof hr.three_le
  have r1 := comp_refl Flow.SpaceBasic.proof h (hT.symm refl isSquareSymm_refl)
  have r2 (x : Fin 2 → ℤ) : (lawBond μ K R D x).comp Ss = Sd.comp (lawBond μ K R D (-x)) :=
    meanBond_refl (freeBond_refl Flow.SpaceBasic.proof h hr.three_le hR) r1 s1 s2 x
  have hrefl : IsReflected μ K D (lawBond μ K R D) Sd Ss :=
    ⟨fun _ q => meanChain_refl hμ hc hl (centred_refl Flow.SpaceBasic.proof h hD r1) r2 q,
      fun i => linearHat_refl r2 r1 (refl_coord Flow.SpaceBasic.proof hr.three_le h i)
        fun u => (m1 u).1⟩
  have hB := isSumBond hl p3 (fun u => (osc_le _ _).trans (m1 u).2.1)
    (fun u i hu => (m3 u i hu).2.1) h r2
  have hA := hc.nonneg
  have hA1 := hr.size_le
  have hε : 0 ≤ g ^ (49 / 100 : ℝ) := Real.rpow_nonneg hgm.1.le _
  have q5 := (h5 g hgm).2.trans (logs_mono (le_max_left C₅ C₆) hgm)
  have q6 := (h6 g hgm).2.trans (logs_mono (le_max_right C₅ C₆) hgm)
  set ε := g ^ (49 / 100 : ℝ)
  have hA2 (n : ℕ) : (2 * A) ^ n ≤ (2 * logs L g) ^ n * ε ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  constructor
  · intro c h1 h2
    refine (five_le hc hl hrefl hB (five_cases h1 h2)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hA2 5) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right q5 (by positivity)
  · intro c h1 h2
    rw [six_cases h1 h2]
    refine (six_le hc hl hrefl hB).trans ?_
    refine (mul_le_mul_of_nonneg_left (hA2 6) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right q6 (by positivity)

end PlanarDrift
