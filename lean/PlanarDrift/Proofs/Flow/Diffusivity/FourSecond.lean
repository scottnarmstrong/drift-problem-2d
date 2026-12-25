module

public import PlanarDrift.Proofs.Flow.Bonds.MeanBond
public import PlanarDrift.Proofs.Flow.Bonds.MeanSum
public import PlanarDrift.Proofs.Flow.Clusters.Pairings
public import PlanarDrift.Proofs.Flow.Clusters.Sums
public import PlanarDrift.Proofs.Flow.Diffusivity.Bounds
public import PlanarDrift.Proofs.Flow.Diffusivity.LongPairs
public import PlanarDrift.Proofs.Flow.Diffusivity.SquarePairs
public import PlanarDrift.Proofs.Flow.FreeSum.FreeSum
public import PlanarDrift.Proofs.Flow.MeanDot.Main
public import PlanarDrift.Proofs.Flow.Space.MeanCorrection

/-! `Flow.FourSecond.Stmt`, §7.6: the term with four corrections is at most `Λ ε⁴`. -/

public section

open MeasureTheory Set
open scoped ENNReal
open PlanarDrift.FlowBonds (osc_le)

namespace PlanarDrift.FlowDiff

/-- The three pairings of four points. -/
theorem pairing_cases : ∀ c : Fin 4 → Bool, c 0 = false → Fintype.card {i // c i = true} = 2 →
    c = ![false, true, false, true] ∨ c = ![false, true, true, false] ∨
      c = ![false, false, true, true] := by
  decide

section

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}
  {G K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

/-- The sources `𝖬 x̂_i` are odd, §7.6. -/
theorem isOdd_moment {Q σ g : ℝ} {L : ℕ} (hμ : IsDriftLaw μ Q) (hD : IsCorrection ℓ A D)
    (hc : Cor μ ℓ A D) {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    (hr : IsRange L g σ K ℓ A) (hR : IsFreeBond σ K ℓ R)
    (hT : IsMeanCorrection ℓ A (∫ d, D d ∂μ))
    (h1 : ∀ m x, Summable fun y => ((R (x - y)).comp (∫ d, D d ∂μ)).comp
      (bornBond (1 - (K ^ 2)⁻¹) R (∫ d, D d ∂μ) m y))
    (h2 : ∀ x, Summable fun m => bornBond (1 - (K ^ 2)⁻¹) R (∫ d, D d ∂μ) m x)
    (hs : ∀ u, Summable fun x => lawBond μ K R D x u) (i : Fin 2) :
    (momOp (pairOp μ D (lawBond μ K R D)) 1
      (linearHat K (lawBond μ K R D) (∫ d, D d ∂μ) i)).IsOdd := by
  obtain ⟨Sd, Ss, h⟩ := exists_refl Flow.SpaceMaps.proof hr.three_le
  have b1 := comp_refl Flow.SpaceBasic.proof h (hT.symm refl isSquareSymm_refl)
  have b2 (x : Fin 2 → ℤ) : (lawBond μ K R D x).comp Ss = Sd.comp (lawBond μ K R D (-x)) :=
    meanBond_refl (freeBond_refl Flow.SpaceBasic.proof h hr.three_le hR) b1 h1 h2 x
  have b3 := linearHat_refl (K := K) b2 b1 (refl_coord Flow.SpaceBasic.proof hr.three_le h i) hs
  have b4 (y : Fin 2 → ℤ) : (pairOp μ D (lawBond μ K R D) y).comp Sd =
      Ss.comp (pairOp μ D (lawBond μ K R D) (-y)) :=
    pair_refl hμ hc (centred_refl Flow.SpaceBasic.proof h hD b1) (b2 (-y)) y
  refine isOdd_of_neg h ?_
  rw [← momOp_refl b4, b3, map_neg]

/-- The term with four corrections is close to the sum over the pairings (`Flow.FourChain.Stmt`). -/
theorem exists_term_four : ∃ C : ℕ, ∀ {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}
    {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ} {G K : ℝ}
    {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}, IsDriftLaw μ Q → IsCorrection ℓ A D →
    Cor μ ℓ A D → Level G K ℓ Rm (∫ d, D d ∂μ) → ∀ {B : ℝ}, 0 ≤ B →
    (∀ c : Fin 4 → Bool, c 0 = false → Fintype.card {i // c i = true} = 2 →
      |diffusivityPairing μ K Rm D c| ≤ B) →
    |diffusivityTerm μ K Rm D 3| ≤ 9 * G ^ 2 * (C * (ℓ : ℝ) ^ C * A ^ 4 * G ^ 3) + 16 * B := by
  obtain ⟨C, hC⟩ := Flow.FourChain.proof_of Flow.MeanCorrection.proof
  refine ⟨C, fun {μ _ Q ℓ A D G K Rm} hμ hD hc h B hB hb => ?_⟩
  have hG := h.one_le
  have hG0 : 0 ≤ G := by linarith
  have hA := hc.nonneg
  have hℓ1 := h.one_le_side
  set T := ∫ d, D d ∂μ with hT
  set S : Finset (Fin 4 → Bool) :=
    Finset.univ.filter fun c => c 0 = false ∧ Fintype.card {i // c i = true} = 2 with hS
  set E : (Fin 3 → Fin 2 → ℤ) → Oper ℓ := fun p =>
    meanChain μ D Rm p - ∑ c ∈ S, meanPaired μ D Rm c p with hE
  have h1 := hC μ Q hμ ℓ A D (by exact_mod_cast hℓ1) hD Rm G hG0 fun x u _ => h.osc_le x u
  have h2 (p : Fin 3 → Fin 2 → ℤ) :
      ∑ᶠ (c : Fin 4 → Bool) (_ : c 0 = false ∧ Fintype.card {i // c i = true} = 2),
        meanPaired μ D Rm c p = ∑ c ∈ S, meanPaired μ D Rm c p := by
    rw [finsum_eq_sum_of_fintype, hS, Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ => finsum_eq_if
  change ∑' p : Fin 3 → Fin 2 → ℤ, ENNReal.ofReal ((1 + ‖latticePoint (p 2)‖) *
    ‖meanChain μ D Rm p - ∑ᶠ (c : Fin 4 → Bool)
      (_ : c 0 = false ∧ Fintype.card {i // c i = true} = 2), meanPaired μ D Rm c p‖) ≤ _ at h1
  simp only [h2] at h1
  obtain ⟨h3, h4⟩ := summable_of_ofReal (fun p => by positivity) (by positivity) h1
  have h5 (p : Fin 3 → Fin 2 → ℤ) : |secondMoment K Rm T (E p) (p 2)| ≤
      9 * G ^ 2 * ((1 + ‖latticePoint (p 2)‖) * ‖E p‖) := by
    refine h.abs_second_le (norm_nonneg _) (.of_norm le_rfl ?_) _
    rw [hE]
    simp only [_root_.sub_apply, _root_.sum_apply]
    rw [(oscBd_meanChain' hc h p).one, Finset.sum_eq_zero fun c _ =>
      (oscBd_meanPaired hc h c p).one, sub_zero]
  obtain ⟨h6, h7⟩ := abs_tsum_le (h3.mul_left (9 * G ^ 2)) h5
  rw [tsum_mul_left] at h7
  have h8 (p : Fin 3 → Fin 2 → ℤ) : secondMoment K Rm T (meanChain μ D Rm p) (p 2) =
      secondMoment K Rm T (E p) (p 2) + ∑ c ∈ S, secondMoment K Rm T
        (meanPaired μ D Rm c p) (p 2) := by
    obtain ⟨Φ, hΦ⟩ := h.exists_second (p 2)
    simp only [← hΦ, hE, map_sub, map_sum]
    ring
  have h9 (c : Fin 4 → Bool) := summable_paired Flow.ClusterAll.proof hc h c
  have h10 : diffusivityTerm μ K Rm D 3 = ∑' p, secondMoment K Rm T (E p) (p 2) +
      ∑ c ∈ S, diffusivityPairing μ K Rm D c := by
    rw [diffusivityTerm_eq hc h]
    refine (tsum_congr h8).trans ?_
    rw [h6.tsum_add (summable_sum fun c _ => h9 c), Summable.tsum_finsetSum fun c _ => h9 c]
    simp only [diffusivityPairing_eq hc h]
    rfl
  have h11 : |∑ c ∈ S, diffusivityPairing μ K Rm D c| ≤ 16 * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul S _ B fun c hcS => ?_).trans ?_
    · rw [hS, Finset.mem_filter] at hcS
      exact hb c hcS.2.1 hcS.2.2
    · rw [nsmul_eq_mul]
      gcongr
      have : S.card ≤ 16 := (Finset.card_le_univ S).trans (by simp)
      exact_mod_cast this
  rw [h10]
  refine (abs_add_le _ _).trans (add_le_add (h7.trans ?_) h11)
  gcongr

end

end PlanarDrift.FlowDiff

namespace PlanarDrift

open FlowDiff in
theorem Flow.FourSecond.proof : Flow.FourSecond.Stmt := by
  intro L
  have hMS : Flow.MeanSum.Stmt := Flow.MeanSum.proof_of Flow.FreeSum.proof
  obtain ⟨C₁, g₁, hg₁, H1⟩ := exists_levels Flow.MeanBond.proof Flow.MeanDot.proof hMS L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := Flow.MeanBond.proof L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := hMS L
  obtain ⟨B, hB, HB⟩ := exists_long_pairs
  obtain ⟨C₄, H4⟩ := exists_term_four
  have b1 := LogBd.logs C₁
  have b2 := LogBd.logs L
  have b3 := LogBd.logs C₃
  have c2 : LogBd fun g => 2 * logs L g := (LogBd.const zero_le_two).mul b2
  have hv : LogBd fun g => 1 + Real.log g⁻¹ :=
    (LogBd.logs 1).of_le fun g hg => ⟨by linarith [one_le_logvar hg], by simp [logs]⟩
  have hlong := (((LogBd.const hB).mul (b1.pow 12)).mul (c2.pow 4)).mul
    (((LogBd.const zero_le_two).mul ((LogBd.const (by norm_num : (0 : ℝ) ≤ 3)).add b2)).mul hv)
  have hsq := (((LogBd.const (by norm_num : (0 : ℝ) ≤ 1377)).mul b3).mul (b1.pow 10)).mul
    (c2.pow 4)
  have hone := hlong.add hsq
  have hall := (((LogBd.const (by norm_num : (0 : ℝ) ≤ 9)).mul (b1.pow 2)).mul
    ((((LogBd.const (Nat.cast_nonneg C₄)).mul (b2.pow C₄)).mul (b2.pow 4)).mul (b1.pow 3))).add
      ((LogBd.const (by norm_num : (0 : ℝ) ≤ 16)).mul hone)
  obtain ⟨C, hC⟩ := hone.add hall
  refine ⟨C, min g₁ (min g₂ g₃), by positivity, fun g σ K A ℓ R D μ _ Q hg hr hR hμ hD => ?_⟩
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
  have hodd := isOdd_moment hμ hD hc hr hR hT s1 s2 fun u => (m1 u).1
  have hF := (hC g hgm).2
  have p1 : 0 ≤ logs C₁ g := logs_nonneg hgm.1 hgm.2.le
  have p2 : 0 ≤ logs L g := logs_nonneg hgm.1 hgm.2.le
  have p3 : 0 ≤ logs C₃ g := logs_nonneg hgm.1 hgm.2.le
  obtain ⟨hε, hε1⟩ := eps_mem hgm
  have hv1 := one_le_logvar hgm
  -- the logarithm
  have hlog : Real.log (2 * (K + ℓ)) ≤ 2 * (3 + logs L g) * (1 + Real.log g⁻¹) := by
    refine log_two_mul_le hgm (by linarith [hl.one_le_side]) (by linarith) ?_
    have e1 : 1 ≤ g⁻¹ := (one_le_inv₀ hgm.1).2 hgm.2.le
    have e2 : g ^ (-(1 / 3) : ℝ) ≤ g⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hgm.1 hgm.2.le (by norm_num)
    have e3 := hr.length_mem.2
    have e4 := hr.side_le.trans (le_mul_of_one_le_right p2 e1)
    linarith
  have hlog0 : 0 ≤ Real.log (2 * (K + ℓ)) :=
    Real.log_nonneg (by linarith [hl.one_le_side])
  have hA := hc.nonneg
  have hA1 := hr.size_le
  have hℓl := hr.side_le
  set ε := g ^ (49 / 100 : ℝ)
  set l := logs L g
  set G := logs C₁ g
  set G' := logs C₃ g
  set v := 1 + Real.log g⁻¹
  have hA4 : (2 * A) ^ 4 ≤ (2 * l) ^ 4 * ε ^ 4 := by
    calc _ ≤ (2 * (l * ε)) ^ 4 := by gcongr
      _ = _ := by ring
  have hA4' : A ^ 4 ≤ l ^ 4 * ε ^ 4 := by
    calc _ ≤ (l * ε) ^ 4 := by gcongr
      _ = _ := by ring
  obtain ⟨X, hX⟩ : ∃ X, X = B * G ^ 12 * (2 * l) ^ 4 * (2 * (3 + l) * v) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1377 * G' * G ^ 10 * (2 * l) ^ 4 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hsum := summable_paired Flow.ClusterAll.proof hc hl
  have long : B * G ^ 12 * (2 * A) ^ 4 * Real.log (2 * (K + ℓ)) ≤ (X + Y) * ε ^ 4 := by
    calc _ ≤ B * G ^ 12 * ((2 * l) ^ 4 * ε ^ 4) * (2 * (3 + l) * v) := by
          gcongr
      _ = X * ε ^ 4 := by rw [hX]; ring
      _ ≤ _ := by gcongr; linarith
  have main : ∀ c : Fin 4 → Bool, c 0 = false → Fintype.card {i // c i = true} = 2 →
      |diffusivityPairing μ K (lawBond μ K R D) D c| ≤ (X + Y) * ε ^ 4 := by
    intro c h0 h2
    obtain ⟨q1, q2⟩ := HB hc hl
    rcases pairing_cases c h0 h2 with rfl | rfl | rfl
    · exact q1.trans long
    · exact q2.trans long
    · rw [diffusivityPairing_eq hc hl]
      refine (aabb_le hc hl p3 (hsum _) (fun u => ⟨(m1 u).1, ?_⟩)
        (fun u i hu => ⟨(m3 u i hu).1, (m3 u i hu).2.1⟩) hodd).trans ?_
      · exact (osc_le _ _).trans (m1 u).2.1
      · calc _ ≤ 1377 * G' * G ^ 10 * ((2 * l) ^ 4 * ε ^ 4) := by gcongr
          _ = Y * ε ^ 4 := by rw [hY]; ring
          _ ≤ _ := by gcongr; linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 9 * G ^ 2 * (C₄ * l ^ C₄ * l ^ 4 * G ^ 3) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hF' : (X + Y) + (Z + 16 * (X + Y)) ≤ logs C g := by rw [hX, hY, hZ]; exact hF
  refine ⟨fun c h0 h2 => ⟨?_, (main c h0 h2).trans (by gcongr; linarith)⟩, ?_⟩
  · simpa only [integral_second_paired hc hl] using hsum c
  · refine (H4 hμ hD hc hl (by positivity) main).trans ?_
    calc _ ≤ 9 * G ^ 2 * (C₄ * l ^ C₄ * (l ^ 4 * ε ^ 4) * G ^ 3) + 16 * ((X + Y) * ε ^ 4) := by
          gcongr
      _ = (Z + 16 * (X + Y)) * ε ^ 4 := by rw [hZ]; ring
      _ ≤ _ := by gcongr; linarith

end PlanarDrift
