module

public import PlanarDrift.Statements.Flow.FourStep
public import PlanarDrift.Proofs.Flow.Diffusivity.FourSecond
public import PlanarDrift.Proofs.Flow.FourSplit.ChainThree

/-! `Flow.FourSplit.Stmt`, §7.6, `m = 4`: the difference of the term with four corrections between
`K'` and `K` is that of the sum over the three pairings, up to `Λ ε⁴ K⁻²`. The error is a sum over
the positions in one cluster, and one of the three bonds, the functionals or the polynomials is a
difference between `K'` and `K`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowSplit

open FlowDiff

variable {μ : Measure Drift} {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}

/-- The expectation of a chain with three bonds for the pairing `c`. -/
@[expose] noncomputable def paired (μ : Measure Drift) (D : Drift → Oper ℓ)
    (β : Fin 3 → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (c : Fin 4 → Bool)
    (p : Fin 3 → Fin 2 → ℤ) : Oper ℓ :=
  ∫ b, ∫ b', chainAt (pairedAt μ D b b' c) β (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂μ ∂μ

/-- The expectation of a chain with three bonds without the contributions of the pairings. -/
@[expose] noncomputable def rest (μ : Measure Drift) (D : Drift → Oper ℓ)
    (β : Fin 3 → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (p : Fin 3 → Fin 2 → ℤ) : Oper ℓ :=
  ∫ b, chainAt (fun _ => centredAt μ D b) β (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂μ -
    (paired μ D β pairABAB p + paired μ D β pairABBA p + paired μ D β pairAABB p)

/-- The three pairings. -/
theorem finsum_pairings {V : Type*} [AddCommMonoid V] (f : (Fin 4 → Bool) → V) :
    ∑ᶠ (c : Fin 4 → Bool) (_ : c 0 = false ∧ Fintype.card {i // c i = true} = 2), f c =
      f pairABAB + f pairABBA + f pairAABB := by
  have h : (Finset.univ.filter fun c : Fin 4 → Bool =>
      c 0 = false ∧ Fintype.card {i // c i = true} = 2) = {pairABAB, pairABBA, pairAABB} := by
    decide
  rw [finsum_eq_sum_of_fintype]
  refine (Finset.sum_congr rfl fun c _ => finsum_eq_if).trans ?_
  rw [← Finset.sum_filter, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

section

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem oscBd_chain_norm (hc : Cor μ ℓ A D) {E : Fin 4 → (Fin 2 → ℤ) → Oper ℓ}
    (hE : ∀ j z, OscBd (E j z) (2 * A))
    (β : Fin 3 → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (z : Fin 4 → Fin 2 → ℤ) :
    OscBd (chainAt E β z) ((2 * A) ^ 4 * ∏ j, ‖β j (z j.castSucc - z j.succ)‖) :=
  oscBd_chain hc.two_nonneg (fun j => hE j _) (fun _ => norm_nonneg _)
    fun _ u => (FlowBonds.osc_le_norm _).trans (ContinuousLinearMap.le_opNorm _ u)

theorem integrable_chain (hc : Cor μ ℓ A D)
    (β : Fin 3 → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (z : Fin 4 → Fin 2 → ℤ) :
    Integrable (fun b => chainAt (fun _ => centredAt μ D b) β z) μ := by
  have hA := hc.two_nonneg
  exact integrable_of_oscBd (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ =>
    norm_nonneg _)) (hc.measurable_chainAt β z) fun b => oscBd_chain_norm hc
      (fun _ z => hc.bound b z) β z

theorem integrable_chain_paired (hc : Cor μ ℓ A D)
    (β : Fin 3 → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (c : Fin 4 → Bool)
    (z : Fin 4 → Fin 2 → ℤ) :
    Integrable (fun q : Drift × Drift => chainAt (pairedAt μ D q.1 q.2 c) β z) (μ.prod μ) := by
  have hA := hc.two_nonneg
  exact integrable_of_oscBd (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ =>
    norm_nonneg _)) (hc.measurable_paired c β z) fun q => oscBd_chain_norm hc
      (fun j z => hc.pairedAt_oscBd c q j z) β z

theorem paired_eq (hc : Cor μ ℓ A D)
    (β : Fin 3 → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (c : Fin 4 → Bool)
    (p : Fin 3 → Fin 2 → ℤ) : paired μ D β c p =
      ∫ q, chainAt (pairedAt μ D q.1 q.2 c) β (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂(μ.prod μ) :=
  (integral_prod _ (integrable_chain_paired hc β c _)).symm

theorem rest_one (hc : Cor μ ℓ A D)
    (β : Fin 3 → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (p : Fin 3 → Fin 2 → ℤ) :
    rest μ D β p (LocalSpace.one ℓ) = 0 := by
  have hA := hc.two_nonneg
  have h0 (z : Fin 4 → Fin 2 → ℤ) :
      0 ≤ (2 * A) ^ 4 * ∏ j : Fin 3, ‖β j (z j.castSucc - z j.succ)‖ :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have h1 := (OscBd.integral (P := μ) (h0 (Fin.cons 0 p)) (hc.measurable_chainAt β _) fun b =>
    oscBd_chain_norm hc (fun _ z => hc.bound b z) β _).one
  have h2 (c : Fin 4 → Bool) : paired μ D β c p (LocalSpace.one ℓ) = 0 := by
    rw [paired_eq hc]
    exact (OscBd.integral (h0 (Fin.cons 0 p)) (hc.measurable_paired c β _) fun q =>
      oscBd_chain_norm hc (fun j z => hc.pairedAt_oscBd c q j z) β _).one
  simp only [rest, _root_.sub_apply, _root_.add_apply, h1, h2, add_zero, sub_zero]

/-- The three chains in the difference of two chains. -/
@[expose] noncomputable def dotBond (r r' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) :
    Fin 3 → Fin 3 → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ :=
  ![![r' - r, r', r'], ![r, r' - r, r'], ![r, r, r' - r]]

omit [IsProbabilityMeasure μ] in
theorem chainAt_sub (E : Fin 4 → (Fin 2 → ℤ) → Oper ℓ)
    (r r' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (z : Fin 4 → Fin 2 → ℤ) :
    chainAt E (fun _ => r') z - chainAt E (fun _ => r) z = ∑ i, chainAt E (dotBond r r' i) z := by
  simp only [chainAt, chain_three, dotBond, Fin.sum_univ_three, Matrix.cons_val, Pi.sub_apply]
  ext1 f
  simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

theorem rest_sub (hc : Cor μ ℓ A D) (r r' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (p : Fin 3 → Fin 2 → ℤ) :
    rest μ D (fun _ => r') p - rest μ D (fun _ => r) p = ∑ i, rest μ D (dotBond r r' i) p := by
  have h1 : ∫ b, chainAt (fun _ => centredAt μ D b) (fun _ => r')
        (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂μ -
      ∫ b, chainAt (fun _ => centredAt μ D b) (fun _ => r) (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂μ =
      ∑ i, ∫ b, chainAt (fun _ => centredAt μ D b) (dotBond r r' i)
        (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂μ := by
    rw [← integral_sub (integrable_chain hc _ _) (integrable_chain hc _ _),
      ← integral_finsetSum _ fun i _ => integrable_chain hc _ _]
    simp only [chainAt_sub]
  have h2 (c : Fin 4 → Bool) : paired μ D (fun _ => r') c p - paired μ D (fun _ => r) c p =
      ∑ i, paired μ D (dotBond r r' i) c p := by
    simp only [paired_eq hc]
    rw [← integral_sub (integrable_chain_paired hc _ _ _) (integrable_chain_paired hc _ _ _),
      ← integral_finsetSum _ fun i _ => integrable_chain_paired hc _ _ _]
    simp only [chainAt_sub]
  simp only [rest, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← h1, ← h2]
  abel

/-- The term with four corrections and the pairings. -/
theorem term_four_eq (hc : Cor μ ℓ A D) {G K : ℝ}
    {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} (h : Level G K ℓ Rm (∫ d, D d ∂μ))
    (hs : Summable fun p => secondMoment K Rm (∫ d, D d ∂μ) (rest μ D (fun _ => Rm) p) (p 2)) :
    diffusivityTerm μ K Rm D 3 =
      ∑' p, secondMoment K Rm (∫ d, D d ∂μ) (rest μ D (fun _ => Rm) p) (p 2) +
        (diffusivityPairing μ K Rm D pairABAB + diffusivityPairing μ K Rm D pairABBA +
          diffusivityPairing μ K Rm D pairAABB) := by
  have h9 (c : Fin 4 → Bool) := summable_paired Flow.ClusterAll.proof hc h c
  rw [diffusivityTerm_eq hc h]
  simp only [diffusivityPairing_eq hc h]
  rw [← (h9 _).tsum_add (h9 _), ← ((h9 _).add (h9 _)).tsum_add (h9 _),
    ← hs.tsum_add (((h9 _).add (h9 _)).add (h9 _))]
  refine tsum_congr fun p => ?_
  obtain ⟨Φ, hΦ⟩ := h.exists_second (p 2)
  change secondMoment K Rm _ (meanChain μ D Rm p) (p 2) = _
  have e : rest μ D (fun _ => Rm) p = meanChain μ D Rm p - (meanPaired μ D Rm pairABAB p +
    meanPaired μ D Rm pairABBA p + meanPaired μ D Rm pairAABB p) := rfl
  simp only [e, ← hΦ, map_sub, map_add]
  ring

end

/-- The bond at a distance of at most `4ℓ`, and its difference between two lengths. -/
theorem osc_dotBond_le {G ε K K' : ℝ} {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    {T : Oper ℓ} (h : Levels G ε K K' ℓ Rm Rm' T) (i j : Fin 3) (x : Fin 2 → ℤ) (u : SourceSpace)
    (hx : ‖x‖ ≤ 4 * ℓ) :
    (dotBond Rm Rm' i j x u).osc ≤ (if j = i then 9 * G ^ 2 * (K ^ 2)⁻¹ else G) * ‖u‖ := by
  have hG := h.fst.one_le
  have h1 : (Rm' x u - Rm x u).osc ≤ 9 * G ^ 2 * (K ^ 2)⁻¹ * ‖u‖ := by
    refine (h.bond x u).trans ?_
    have h2 : 1 + ‖latticePoint x‖ ≤ 9 * G := by linarith [norm_lattice_le x, h.fst.side]
    calc _ ≤ G * (K ^ 2)⁻¹ * (9 * G) * ‖u‖ := by gcongr
      _ = _ := by ring
  have h2 := h.fst.osc_le x u
  have h3 := h.snd.osc_le x u
  fin_cases i <;> fin_cases j <;> first | exact h1 | exact h2 | exact h3

/-- The difference of the sums over the positions outside of the pairings. -/
theorem exists_rest_sub : ∃ C : ℕ, ∀ {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ}
    {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ} {G ε K K' : ℝ}
    {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}, IsDriftLaw μ Q →
    IsCorrection ℓ A D → Cor μ ℓ A D → ε ≤ 1 → Levels G ε K K' ℓ Rm Rm' (∫ d, D d ∂μ) →
    |(diffusivityTerm μ K' Rm' D 3 - (diffusivityPairing μ K' Rm' D pairABAB +
        diffusivityPairing μ K' Rm' D pairABBA + diffusivityPairing μ K' Rm' D pairAABB)) -
      (diffusivityTerm μ K Rm D 3 - (diffusivityPairing μ K Rm D pairABAB +
        diffusivityPairing μ K Rm D pairABBA + diffusivityPairing μ K Rm D pairAABB))| ≤
      261 * G ^ 6 * (C * (ℓ : ℝ) ^ C * A ^ 4) * (K ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := exists_four_chain Flow.MeanCorrection.proof
  refine ⟨C, fun {μ _ Q ℓ A D G ε K K' Rm Rm'} hμ hD hc hε1 h => ?_⟩
  have hG := h.fst.one_le
  have hG0 : 0 ≤ G := by linarith
  have hA := hc.nonneg
  have hℓ1 : 1 ≤ ℓ := by have := h.fst.three_le; omega
  set T := ∫ d, D d ∂μ with hT
  set δ := (K ^ 2)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set Y := C * (ℓ : ℝ) ^ C * A ^ 4 with hY
  have hY0 : 0 ≤ Y := by positivity
  have sums (β : Fin 3 → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (B : Fin 3 → ℝ)
      (hB : ∀ j, 0 ≤ B j)
      (hβ : ∀ j (x : Fin 2 → ℤ) (u : SourceSpace), ‖x‖ ≤ 4 * ℓ → (β j x u).osc ≤ B j * ‖u‖) :
      Summable (fun p : Fin 3 → Fin 2 → ℤ => (1 + ‖latticePoint (p 2)‖) * ‖rest μ D β p‖) ∧
        ∑' p : Fin 3 → Fin 2 → ℤ, (1 + ‖latticePoint (p 2)‖) * ‖rest μ D β p‖ ≤
          Y * ∏ j, B j := by
    have h1 := hC μ Q hμ ℓ A D hℓ1 hD β B hB hβ
    simp only [finsum_pairings] at h1
    exact summable_of_ofReal (fun p => by positivity)
      (mul_nonneg hY0 (Finset.prod_nonneg fun j _ => hB j)) h1
  have bd (β : Fin 3 → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (p : Fin 3 → Fin 2 → ℤ) :
      OscBd (rest μ D β p) ‖rest μ D β p‖ := .of_norm le_rfl (rest_one hc β p)
  obtain ⟨u1, -⟩ := sums (fun _ => Rm) (fun _ => G) (fun _ => hG0) fun _ x u _ => h.fst.osc_le x u
  obtain ⟨u2, v2⟩ := sums (fun _ => Rm') (fun _ => G) (fun _ => hG0)
    fun _ x u _ => h.snd.osc_le x u
  have u3 (i : Fin 3) := sums (dotBond Rm Rm' i) (fun j => if j = i then 9 * G ^ 2 * δ else G)
    (fun j => by split_ifs <;> positivity) fun j x u hx => osc_dotBond_le h i j x u hx
  have v3 (i : Fin 3) : ∏ j, (if j = i then 9 * G ^ 2 * δ else G) = 9 * G ^ 4 * δ := by
    rw [Fin.prod_univ_three]
    fin_cases i <;> simp <;> ring
  have w1 := (abs_tsum_le (u1.mul_left (9 * G ^ 2))
    fun p => h.fst.abs_second_le (norm_nonneg _) (bd _ p) (p 2)).1
  have w2 := (abs_tsum_le (u2.mul_left (9 * G ^ 2))
    fun p => h.snd.abs_second_le (norm_nonneg _) (bd _ p) (p 2)).1
  rw [term_four_eq hc h.fst w1, term_four_eq hc h.snd w2, add_sub_cancel_right,
    add_sub_cancel_right, ← w2.tsum_sub w1]
  have pt (p : Fin 3 → Fin 2 → ℤ) :
      |secondMoment K' Rm' T (rest μ D (fun _ => Rm') p) (p 2) -
        secondMoment K Rm T (rest μ D (fun _ => Rm) p) (p 2)| ≤
      18 * G ^ 2 * δ * ((1 + ‖latticePoint (p 2)‖) * ‖rest μ D (fun _ => Rm') p‖) +
        9 * G ^ 2 * ∑ i, (1 + ‖latticePoint (p 2)‖) * ‖rest μ D (dotBond Rm Rm' i) p‖ := by
    obtain ⟨Φ, hΦ⟩ := h.fst.exists_second (p 2)
    have e : secondMoment K' Rm' T (rest μ D (fun _ => Rm') p) (p 2) -
        secondMoment K Rm T (rest μ D (fun _ => Rm) p) (p 2) =
        (secondMoment K' Rm' T (rest μ D (fun _ => Rm') p) (p 2) -
          secondMoment K Rm T (rest μ D (fun _ => Rm') p) (p 2)) +
        ∑ i, secondMoment K Rm T (rest μ D (dotBond Rm Rm' i) p) (p 2) := by
      simp only [← hΦ, ← map_sum]
      rw [← rest_sub hc, map_sub]
      ring
    rw [e, Finset.mul_sum]
    refine (abs_add_le _ _).trans (add_le_add
      (h.abs_second_sub_le hε1 (norm_nonneg _) (bd _ p) (p 2)) ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      h.fst.abs_second_le (norm_nonneg _) (bd _ p) (p 2))
  have s3 := summable_sum (s := Finset.univ) fun i _ => (u3 i).1
  refine (abs_tsum_le ((u2.mul_left (18 * G ^ 2 * δ)).add (s3.mul_left (9 * G ^ 2))) pt).2.trans ?_
  rw [(u2.mul_left _).tsum_add (s3.mul_left _), tsum_mul_left, tsum_mul_left,
    Summable.tsum_finsetSum fun i _ => (u3 i).1]
  have t2 : ∑' p : Fin 3 → Fin 2 → ℤ, (1 + ‖latticePoint (p 2)‖) * ‖rest μ D (fun _ => Rm') p‖ ≤
      Y * G ^ 3 := by simpa using v2
  have t3 : ∑ i, ∑' p : Fin 3 → Fin 2 → ℤ, (1 + ‖latticePoint (p 2)‖) *
      ‖rest μ D (dotBond Rm Rm' i) p‖ ≤ ∑ _i : Fin 3, Y * (9 * G ^ 4 * δ) :=
    Finset.sum_le_sum fun i _ => (u3 i).2.trans_eq (by rw [v3])
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at t3
  calc _ ≤ 18 * G ^ 2 * δ * (Y * G ^ 3) + 9 * G ^ 2 * (Y * (9 * G ^ 4 * δ) +
        Y * (9 * G ^ 4 * δ) + Y * (9 * G ^ 4 * δ)) := by gcongr; rwa [Fin.sum_univ_three]
    _ = 18 * (G ^ 5 * Y * δ) + 243 * (G ^ 6 * Y * δ) := by ring
    _ ≤ 18 * (G ^ 6 * Y * δ) + 243 * (G ^ 6 * Y * δ) := by
      gcongr
      norm_num
    _ = _ := by ring

end PlanarDrift.FlowSplit

namespace PlanarDrift

open FlowDiff FlowSplit in
/-- §7.6, `m = 4`. -/
theorem Flow.FourSplit.proof : Flow.FourSplit.Stmt := by
  intro L
  have hMS : Flow.MeanSum.Stmt := Flow.MeanSum.proof_of Flow.FreeSum.proof
  obtain ⟨C₁, g₁, hg₁, H1⟩ := exists_levels Flow.MeanBond.proof Flow.MeanDot.proof hMS L
  obtain ⟨C₂, H2⟩ := exists_rest_sub
  have b2 := LogBd.logs L
  obtain ⟨C, hC⟩ := ((LogBd.const (by norm_num : (0 : ℝ) ≤ 261)).mul ((LogBd.logs C₁).pow 6)).mul
    (((LogBd.const (Nat.cast_nonneg C₂)).mul (b2.pow C₂)).mul (b2.pow 4))
  refine ⟨C, g₁, hg₁, fun g σ K K' A ℓ R R' D μ _ Q hg h hμ hD => ?_⟩
  have hgm := h.range.g_mem
  have hℓ : 1 ≤ ℓ := by have := h.range.three_le; omega
  have hc := Cor.of Flow.MeanCorrection.proof (Flow.Isolated.proof_of Flow.MeanCorrection.proof)
    hμ hℓ hD
  have hl : Levels (logs C₁ g) (g ^ (49 / 100 : ℝ)) K K' ℓ (lawBond μ K R D) (lawBond μ K' R' D)
    (∫ d, D d ∂μ) := H1 g σ K K' A ℓ R R' _ hg h (Flow.MeanCorrection.proof μ Q hμ ℓ A D hℓ hD).1.2
  obtain ⟨hε, hε1⟩ := eps_mem hgm
  refine le_trans (le_of_eq (congrArg _ (by ring))) ((H2 hμ hD hc hε1 hl).trans ?_)
  have hF := (hC g hgm).2
  have hA := hc.nonneg
  have hA1 := h.range.size_le
  have hℓl := h.range.side_le
  have p1 : 0 ≤ logs C₁ g := logs_nonneg hgm.1 hgm.2.le
  have p2 : 0 ≤ logs L g := logs_nonneg hgm.1 hgm.2.le
  set ε := g ^ (49 / 100 : ℝ)
  set l := logs L g
  set G := logs C₁ g
  calc _ ≤ 261 * G ^ 6 * (C₂ * l ^ C₂ * (l * ε) ^ 4) * (K ^ 2)⁻¹ := by gcongr
    _ = 261 * G ^ 6 * (C₂ * l ^ C₂ * l ^ 4) * ε ^ 4 * (K ^ 2)⁻¹ := by ring
    _ ≤ _ := by gcongr

end PlanarDrift
