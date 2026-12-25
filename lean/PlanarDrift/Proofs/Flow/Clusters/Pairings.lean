module

public import PlanarDrift.Proofs.Flow.Clusters.Four
public import PlanarDrift.Proofs.Flow.Bonds.Osc

/-! `Flow.FourPairs.Stmt` and `Flow.FourChain.Stmt` (Lemma 7.9 (i), §7.5), from
`Flow.MeanCorrection.Stmt`. Outside of the configurations in one cluster the expectations agree
with the sum over the pairings; in one cluster all terms are bounded by (7.16). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open PlanarDrift.FlowBonds (osc_le_norm)
open PlanarDrift.FlowDiff (norm_lattice_le)

namespace PlanarDrift

namespace FlowClusters

section bounds

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure Drift}
  [IsProbabilityMeasure μ]

theorem norm_integral_le_const {f : Drift → V} {M : ℝ} (h : ∀ b, ‖f b‖ ≤ M) :
    ‖∫ b, f b ∂μ‖ ≤ M := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall h)

end bounds

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V] {μ : Measure Drift} [IsProbabilityMeasure μ] {Q A : ℝ}
  {ℓ : ℕ} {D : Drift → Op ℓ}

/-- The expectations for the pairings if the four points are not in one cluster. In the second
case `c₀` is the pairing given by the clusters. -/
theorem pairings_of_not_near (H : Flow.MeanCorrection.Stmt) (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ)
    (hD : IsCorrection ℓ A D) (h4 : Fintype.card ι = 4) (r : ι)
    (Φ : ContinuousMultilinearMap ℝ (fun _ : ι => Op ℓ) V) (z : ι → Fin 2 → ℤ)
    (hz : ¬∀ i j, ‖z i - z j‖ ≤ 3 * ℓ) :
    ((∃ i, ∀ j ≠ i, (ℓ : ℝ) < ‖z i - z j‖) ∧ ∀ c : ι → Bool,
      ∫ b, ∫ b', Φ (fun i => pairedAt μ D b b' c i (z i)) ∂μ ∂μ = 0) ∨
    ∃ c₀ : ι → Bool, c₀ r = false ∧ Fintype.card {i // c₀ i = true} = 2 ∧
      (∀ i j, c₀ i ≠ c₀ j → (ℓ : ℝ) < ‖z i - z j‖) ∧
      ∀ c : ι → Bool, c r = false → Fintype.card {i // c i = true} = 2 → c ≠ c₀ →
        ∫ b, ∫ b', Φ (fun i => pairedAt μ D b b' c i (z i)) ∂μ ∂μ = 0 := by
  rcases (four_cases h4 r ℓ z).resolve_left hz with ⟨i, hi⟩ | ⟨c₀, h1, h2, h3⟩
  · exact .inl ⟨⟨i, hi⟩, fun c =>
      integral_paired_eq_zero H hμ hℓ hD Φ z c (i₀ := i) fun j hj _ => hi j hj⟩
  · refine .inr ⟨c₀, h1, h2, h3, fun c hc hc2 hne => ?_⟩
    obtain ⟨i, hi⟩ := exists_separated h4 hc h1 hc2 h2 hne
    exact integral_paired_eq_zero H hμ hℓ hD Φ z c (i₀ := i) fun j hj hji => h3 i j (hi j hj hji)

omit [Fintype ι] [DecidableEq ι] in
theorem paired_bound (H : Flow.MeanCorrection.Stmt) (hμ : IsDriftLaw μ Q) (hℓ : 1 ≤ ℓ)
    (hD : IsCorrection ℓ A D) (b b' : Drift) (c : ι → Bool) (i : ι) (z : Fin 2 → ℤ) :
    ‖pairedAt μ D b b' c i z‖ ≤ 2 * A ∧ pairedAt μ D b b' c i z (LocalSpace.one ℓ) = 0 :=
  centred_bound H hμ hℓ hD _ _

/-- The bound of the value of a chain, for bonds of length at most `4ℓ`. -/
theorem value_le {m : ℕ} (hA : 0 ≤ A) {β : Fin m → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    {B : Fin m → ℝ} (hB : ∀ j, 0 ≤ B j)
    (hβ : ∀ (x : Fin 2 → ℤ) (u : SourceSpace), ‖x‖ ≤ 4 * ℓ → ∀ j, (β j x u).osc ≤ B j * ‖u‖)
    {ν : SourceSpace →L[ℝ] ℝ} (hν : ‖ν‖ ≤ 1) {h : LocalSpace ℓ} (hh : h.osc ≤ 1)
    {z : Fin (m + 1) → Fin 2 → ℤ} (hz : ∀ i j, ‖z i - z j‖ ≤ 3 * ℓ) {X : Fin (m + 1) → Op ℓ}
    (hX : ∀ i, ‖X i‖ ≤ 2 * A ∧ X i (LocalSpace.one ℓ) = 0) :
    ‖ν (chain m X (fun j => β j (z j.castSucc - z j.succ)) h)‖ ≤
      (2 * A) ^ (m + 1) * ∏ j, B j := by
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have h1 := chain_le (by linarith : 0 ≤ 2 * A) m X (fun j => β j (z j.castSucc - z j.succ)) B hX
    hB (fun j u => hβ _ u ((hz _ _).trans (by linarith)) j) h
  have h2 : 0 ≤ ∏ j, B j := Finset.prod_nonneg fun j _ => hB j
  calc _ ≤ 1 * ‖chain m X (fun j => β j (z j.castSucc - z j.succ)) h‖ := ν.le_of_opNorm_le hν _
    _ ≤ (2 * A) ^ (m + 1) * (∏ j, B j) * 1 := by
        rw [one_mul]
        exact h1.trans (mul_le_mul_of_nonneg_left hh (by positivity))
    _ = _ := mul_one _

end FlowClusters

open FlowClusters

/-- Lemma 7.9 (i), second bound, §7.5. -/
theorem Flow.FourPairs.proof_of (H : Flow.MeanCorrection.Stmt) : Flow.FourPairs.Stmt := by
  obtain ⟨C, hC⟩ := exists_near_sum
  refine ⟨288 * C, ?_⟩
  intro m m' hm μ _ Q hμ ℓ A D hℓ hD β β' B B' ν ν' h h' hB hB' hβ hνh
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hA : 0 ≤ A := (norm_nonneg _).trans (hD.norm_le 0)
  have pB : 0 ≤ ∏ j, B j := Finset.prod_nonneg fun j _ => hB j
  have pB' : 0 ≤ ∏ j, B' j := Finset.prod_nonneg fun j _ => hB' j
  have h4 : Fintype.card (Fin (m + 1) ⊕ Fin (m' + 1)) = 4 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  set Z : (Fin m → Fin 2 → ℤ) × (Fin (m' + 1) → Fin 2 → ℤ) →
    Fin (m + 1) ⊕ Fin (m' + 1) → Fin 2 → ℤ := fun p =>
      Sum.elim (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) p.2 with hZ
  have hinj : Function.Injective Z := by
    intro p q hpq
    refine Prod.ext (Fin.cons_right_injective (α := fun _ => Fin 2 → ℤ) 0
      (funext fun i => congrFun hpq (Sum.inl i))) (funext fun i => congrFun hpq (Sum.inr i))
  refine (hC ℓ hℓ _ _ h4 (Sum.inl 0) Z hinj (fun _ => rfl) _
    (288 * (A ^ 4 * ((∏ j, B j) * ∏ j, B' j))) (by positivity) fun p hp => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨Φ, hΦ⟩ := exists_value_multilinear β (ν p) (h p)
      (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ)
    obtain ⟨Φ', hΦ'⟩ := exists_value_multilinear β' (ν' p) (h' p) p.2
    obtain ⟨Ψ, hΨ⟩ := exists_prod_multilinear Φ Φ'
    have e₁ : ∀ b, ν p (chainAt (fun _ => centredAt μ D b) β
        (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) (h p)) =
        Φ fun i => centredAt μ D b (Z p (Sum.inl i)) := fun b => (hΦ _).symm
    have e₂ : ∀ b, ν' p (chainAt (fun _ => centredAt μ D b) β' p.2 (h' p)) =
        Φ' fun i => centredAt μ D b (Z p (Sum.inr i)) := fun b => (hΦ' _).symm
    have e₃ : ∀ (c : Fin (m + 1) ⊕ Fin (m' + 1) → Bool) (b b' : Drift),
        ν p (chainAt (pairedAt μ D b b' (c ∘ Sum.inl)) β
            (Fin.cons 0 p.1 : Fin (m + 1) → Fin 2 → ℤ) (h p)) *
          ν' p (chainAt (pairedAt μ D b b' (c ∘ Sum.inr)) β' p.2 (h' p)) =
        Ψ fun i => pairedAt μ D b b' c i (Z p i) := fun c b b' => by
      rw [hΨ, hΦ, hΦ']
      rfl
    have hcov := cov_eq H hμ hℓ hD Φ Φ' (fun i => Z p (Sum.inl i)) (fun i => Z p (Sum.inr i)) hΨ
    have hel : Sum.elim (fun i => Z p (Sum.inl i)) (fun i => Z p (Sum.inr i)) = Z p :=
      Sum.elim_comp_inl_inr _
    rw [hel] at hcov
    simp only [e₁, e₂, e₃] at hp ⊢
    by_cases hz : ∀ i j, ‖Z p i - Z p j‖ ≤ 3 * ℓ
    · refine ⟨hz, ENNReal.ofReal_le_ofReal ?_⟩
      have b₁ : ∀ X : Fin (m + 1) → Op ℓ, (∀ i, ‖X i‖ ≤ 2 * A ∧ X i (LocalSpace.one ℓ) = 0) →
          ‖Φ X‖ ≤ (2 * A) ^ (m + 1) * ∏ j, B j := fun X hX => by
        rw [hΦ]
        exact value_le hA hB (fun x u hx => (hβ x u hx).1) (hνh p).1 (hνh p).2.2.1
          (fun i j => hz (Sum.inl i) (Sum.inl j)) hX
      have b₂ : ∀ X : Fin (m' + 1) → Op ℓ, (∀ i, ‖X i‖ ≤ 2 * A ∧ X i (LocalSpace.one ℓ) = 0) →
          ‖Φ' X‖ ≤ (2 * A) ^ (m' + 1) * ∏ j, B' j := fun X hX => by
        rw [hΦ']
        exact value_le hA hB' (fun x u hx => (hβ x u hx).2) (hνh p).2.1 (hνh p).2.2.2
          (fun i j => hz (Sum.inr i) (Sum.inr j)) hX
      set M₁ := (2 * A) ^ (m + 1) * ∏ j, B j
      set M₂ := (2 * A) ^ (m' + 1) * ∏ j, B' j
      have hM₁ : 0 ≤ M₁ := by positivity
      have hM₂ : 0 ≤ M₂ := by positivity
      have hM : M₁ * M₂ = 16 * (A ^ 4 * ((∏ j, B j) * ∏ j, B' j)) := by
        calc M₁ * M₂ = (2 * A) ^ (m + m' + 2) * ((∏ j, B j) * ∏ j, B' j) := by
              simp only [M₁, M₂]; ring
          _ = _ := by rw [hm]; ring
      have b₃ : ∀ X : Fin (m + 1) ⊕ Fin (m' + 1) → Op ℓ,
          (∀ i, ‖X i‖ ≤ 2 * A ∧ X i (LocalSpace.one ℓ) = 0) → ‖Ψ X‖ ≤ M₁ * M₂ := fun X hX => by
        rw [hΨ, norm_mul]
        exact mul_le_mul (b₁ _ fun i => hX _) (b₂ _ fun i => hX _) (norm_nonneg _) hM₁
      have i₁ := norm_integral_le_const (μ := μ) fun b =>
        b₁ (fun i => centredAt μ D b (Z p (Sum.inl i))) fun i => centred_bound H hμ hℓ hD _ _
      have i₂ := norm_integral_le_const (μ := μ) fun b =>
        b₂ (fun i => centredAt μ D b (Z p (Sum.inr i))) fun i => centred_bound H hμ hℓ hD _ _
      have i₃ := norm_integral_le_const (μ := μ) fun b =>
        b₃ (fun i => centredAt μ D b (Z p i)) fun i => centred_bound H hμ hℓ hD _ _
      have i₄ := norm_finsum_letters_le (p := IsPairing (m := m) (m' := m'))
        (f := fun c => ∫ b, ∫ b', Ψ (fun i => pairedAt μ D b b' c i (Z p i)) ∂μ ∂μ)
        (mul_nonneg hM₁ hM₂) fun c => norm_integral_le_const fun b =>
          norm_integral_le_const fun b' => b₃ _ fun i => paired_bound H hμ hℓ hD b b' c i _
      have i₅ := mul_le_mul i₁ i₂ (norm_nonneg _) hM₁
      have hc16 : Fintype.card (Fin (m + 1) ⊕ Fin (m' + 1) → Bool) = 16 := by
        rw [Fintype.card_fun, h4, Fintype.card_bool]; norm_num
      rw [hc16] at i₄
      rw [← norm_mul] at i₅
      rw [hcov, ← Real.norm_eq_abs]
      have hX0 : 0 ≤ A ^ 4 * ((∏ j, B j) * ∏ j, B' j) := by positivity
      calc _ ≤ (M₁ * M₂ + M₁ * M₂) + (16 : ℕ) * (M₁ * M₂) :=
            (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add i₃ i₅)) i₄)
        _ = 1 * (288 * (A ^ 4 * ((∏ j, B j) * ∏ j, B' j))) := by rw [hM]; push_cast; ring
        _ ≤ _ := by gcongr
    · exfalso
      refine hp ?_
      rw [ENNReal.ofReal_eq_zero]
      refine le_of_eq (abs_eq_zero.2 (sub_eq_zero.2 ?_))
      rcases pairings_of_not_near H hμ hℓ hD h4 (Sum.inl 0) Ψ (Z p) hz with
        ⟨⟨s, hs⟩, hc⟩ | ⟨c₀, h1, h2, h3, hc⟩
      · rw [finsum_letters_zero fun c _ => hc c]
        exact cov_eq_zero_of_isolated H hμ hℓ hD Φ Φ' (fun i => Z p (Sum.inl i))
          (fun i => Z p (Sum.inr i)) (s := s) (by rwa [hel])
      · by_cases hpair : IsPairing c₀
        · rw [finsum_letters_single hpair fun c hc' hne => hc c hc'.1 hc'.2.1 hne, hcov,
            integral_copy' H hμ hℓ hD Ψ (Z p) c₀ h3]
          obtain ⟨-, -, i, i', hii⟩ := hpair
          have : ∫ b, Φ (fun i => centredAt μ D b (Z p (Sum.inl i))) ∂μ = 0 :=
            integral_eq_zero' H hμ hℓ hD Φ (fun i => Z p (Sum.inl i)) (i₀ := i) fun j hj =>
              h3 _ _ (no_third h4 h2 Sum.inl_ne_inr (fun h => hj (Sum.inl_injective h).symm)
                Sum.inr_ne_inl hii)
          rw [this, zero_mul, sub_zero]
        · rw [finsum_letters_zero fun c hc' => hc c hc'.1 hc'.2.1 fun h => hpair (h ▸ hc')]
          refine cov_eq_zero_of_not_linked H hμ hℓ hD Φ Φ' (fun i => Z p (Sum.inl i))
            (fun i => Z p (Sum.inr i)) fun i i' => h3 _ _ fun h => hpair ⟨h1, h2, i, i', h⟩
  · calc C * (ℓ : ℝ) ^ C * (288 * (A ^ 4 * ((∏ j, B j) * ∏ j, B' j)))
        = (288 * C) * (ℓ : ℝ) ^ C * A ^ 4 * ((∏ j, B j) * ∏ j, B' j) := by ring
      _ ≤ (288 * C : ℕ) * (ℓ : ℝ) ^ (288 * C) * A ^ 4 * ((∏ j, B j) * ∏ j, B' j) := by
          push_cast
          gcongr
          omega

/-- Lemma 7.9 (i), first bound, §7.5. -/
theorem Flow.FourChain.proof_of (H : Flow.MeanCorrection.Stmt) : Flow.FourChain.Stmt := by
  obtain ⟨C, hC⟩ := exists_near_sum
  refine ⟨1904 * C, ?_⟩
  intro μ _ Q hμ ℓ A D hℓ hD β B hB hβ
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hA : 0 ≤ A := (norm_nonneg _).trans (hD.norm_le 0)
  set Z : (Fin 3 → Fin 2 → ℤ) → Fin 4 → Fin 2 → ℤ := fun p => Fin.cons 0 p with hZ
  have hinj : Function.Injective Z := Fin.cons_right_injective (α := fun _ => Fin 2 → ℤ) 0
  refine (hC ℓ hℓ _ _ (Fintype.card_fin 4) 0 Z hinj (fun _ => rfl) _
    (1904 * (A ^ 4 * B ^ 3)) (by positivity) fun p hp => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨Φ, hΦ⟩ := exists_chain_multilinear 3
      fun j => β (Z p j.castSucc - Z p j.succ)
    have e₁ : ∀ b, chainAt (fun _ => centredAt μ D b) (fun _ => β)
        (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) = Φ fun i => centredAt μ D b (Z p i) :=
      fun b => (hΦ _).symm
    have e₂ : ∀ (c : Fin 4 → Bool) (b b' : Drift), chainAt (pairedAt μ D b b' c) (fun _ => β)
        (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) = Φ fun i => pairedAt μ D b b' c i (Z p i) :=
      fun c b b' => (hΦ _).symm
    simp only [e₁, e₂] at hp ⊢
    by_cases hz : ∀ i j, ‖Z p i - Z p j‖ ≤ 3 * ℓ
    · refine ⟨hz, ENNReal.ofReal_le_ofReal ?_⟩
      have b₁ : ∀ X : Fin 4 → Op ℓ, (∀ i, ‖X i‖ ≤ 2 * A ∧ X i (LocalSpace.one ℓ) = 0) →
          ‖Φ X‖ ≤ 16 * (A ^ 4 * B ^ 3) := fun X hX => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
        have h1 := chain_le (by linarith : 0 ≤ 2 * A) 3 X
          (fun j => β (Z p j.castSucc - Z p j.succ)) (fun _ => B) hX (fun _ => hB)
          (fun j u => hβ _ u ((hz _ _).trans (by linarith))) h
        rw [hΦ]
        refine h1.trans ((mul_le_mul_of_nonneg_left (osc_le_norm h) (by positivity)).trans
          (le_of_eq ?_))
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
      have i₁ := norm_integral_le_const (μ := μ) fun b =>
        b₁ (fun i => centredAt μ D b (Z p i)) fun i => centred_bound H hμ hℓ hD _ _
      have i₂ := norm_finsum_letters_le
        (p := fun c : Fin 4 → Bool => c 0 = false ∧ Fintype.card {i // c i = true} = 2)
        (f := fun c => ∫ b, ∫ b', Φ (fun i => pairedAt μ D b b' c i (Z p i)) ∂μ ∂μ)
        (by positivity : 0 ≤ 16 * (A ^ 4 * B ^ 3)) fun c => norm_integral_le_const fun b =>
          norm_integral_le_const fun b' => b₁ _ fun i => paired_bound H hμ hℓ hD b b' c i _
      have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; norm_num
      rw [hc16] at i₂
      have h2 : ‖p 2‖ ≤ 3 * ℓ := by
        have := hz 3 0
        rwa [show Z p 0 = 0 from rfl, sub_zero, show Z p 3 = p 2 from rfl] at this
      have h3 : 1 + ‖latticePoint (p 2)‖ ≤ 7 * ℓ := by linarith [norm_lattice_le (p 2)]
      calc _ ≤ (7 * ℓ) * (16 * (A ^ 4 * B ^ 3) + (16 : ℕ) * (16 * (A ^ 4 * B ^ 3))) :=
            mul_le_mul h3 ((norm_sub_le _ _).trans (add_le_add i₁ i₂)) (norm_nonneg _)
              (by positivity)
        _ = _ := by push_cast; ring
    · exfalso
      refine hp ?_
      rw [ENNReal.ofReal_eq_zero]
      refine le_of_eq (mul_eq_zero_of_right _ (norm_eq_zero.2 (sub_eq_zero.2 ?_)))
      rcases pairings_of_not_near H hμ hℓ hD (Fintype.card_fin 4) 0 Φ (Z p) hz with
        ⟨⟨s, hs⟩, hc⟩ | ⟨c₀, h1, h2, h3, hc⟩
      · rw [finsum_letters_zero fun c _ => hc c]
        exact integral_eq_zero' H hμ hℓ hD Φ (Z p) hs
      · rw [finsum_letters_single (p := fun c : Fin 4 → Bool => c 0 = false ∧
          Fintype.card {i // c i = true} = 2) ⟨h1, h2⟩ fun c hc' hne => hc c hc'.1 hc'.2 hne]
        exact integral_copy' H hμ hℓ hD Φ (Z p) c₀ h3
  · calc C * (ℓ : ℝ) ^ C * (1904 * (A ^ 4 * B ^ 3))
        = (1904 * C) * (ℓ : ℝ) ^ C * A ^ 4 * B ^ 3 := by ring
      _ ≤ (1904 * C : ℕ) * (ℓ : ℝ) ^ (1904 * C) * A ^ 4 * B ^ 3 := by
          push_cast
          gcongr
          omega

end PlanarDrift
