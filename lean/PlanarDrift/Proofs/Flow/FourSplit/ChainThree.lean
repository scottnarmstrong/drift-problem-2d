module

public import PlanarDrift.Proofs.Flow.Clusters.Pairings

/-! For `Flow.FourSplit.Stmt`, §7.6: Lemma 7.9 (i), first bound, §7.5, for one chain with
four corrections and three different bonds. (`Flow.FourChain.Stmt` has equal bonds.) The proof is
that of `Flow.FourChain.Stmt`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open PlanarDrift.FlowBonds (osc_le_norm)
open PlanarDrift.FlowDiff (norm_lattice_le)

namespace PlanarDrift.FlowSplit

open FlowClusters

/-- The form of `Flow.FourChain.Stmt` with three different bonds: the number `B j` bounds the
oscillation of the bond number `j` for distances at most `4ℓ`. -/
theorem exists_four_chain (H : Flow.MeanCorrection.Stmt) :
    ∃ C : ℕ, ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q → ∀ (ℓ : ℕ)
      (A : ℝ) (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace), 1 ≤ ℓ → IsCorrection ℓ A D →
      ∀ (β : Fin 3 → (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (B : Fin 3 → ℝ), (∀ j, 0 ≤ B j) →
      (∀ j (x : Fin 2 → ℤ) (u : SourceSpace), ‖x‖ ≤ 4 * ℓ → (β j x u).osc ≤ B j * ‖u‖) →
      ∑' p : Fin 3 → Fin 2 → ℤ, ENNReal.ofReal ((1 + ‖latticePoint (p 2)‖) *
        ‖∫ b, chainAt (fun _ => centredAt μ D b) β (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂μ -
          ∑ᶠ (c : Fin 4 → Bool) (_ : c 0 = false ∧ Fintype.card {i // c i = true} = 2),
            ∫ b, ∫ b', chainAt (pairedAt μ D b b' c) β
              (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) ∂μ ∂μ‖) ≤
        ENNReal.ofReal (C * (ℓ : ℝ) ^ C * A ^ 4 * ∏ j, B j) := by
  obtain ⟨C, hC⟩ := exists_near_sum
  refine ⟨1904 * C, ?_⟩
  intro μ _ Q hμ ℓ A D hℓ hD β B hB' hβ
  have hB : 0 ≤ ∏ j, B j := Finset.prod_nonneg fun j _ => hB' j
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hA : 0 ≤ A := (norm_nonneg _).trans (hD.norm_le 0)
  set Z : (Fin 3 → Fin 2 → ℤ) → Fin 4 → Fin 2 → ℤ := fun p => Fin.cons 0 p with hZ
  have hinj : Function.Injective Z := Fin.cons_right_injective (α := fun _ => Fin 2 → ℤ) 0
  refine (hC ℓ hℓ _ _ (Fintype.card_fin 4) 0 Z hinj (fun _ => rfl) _
    (1904 * (A ^ 4 * ∏ j, B j)) (by positivity) fun p hp => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨Φ, hΦ⟩ := exists_chain_multilinear 3
      fun j => β j (Z p j.castSucc - Z p j.succ)
    have e₁ : ∀ b, chainAt (fun _ => centredAt μ D b) β
        (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) = Φ fun i => centredAt μ D b (Z p i) :=
      fun b => (hΦ _).symm
    have e₂ : ∀ (c : Fin 4 → Bool) (b b' : Drift), chainAt (pairedAt μ D b b' c) β
        (Fin.cons 0 p : Fin 4 → Fin 2 → ℤ) = Φ fun i => pairedAt μ D b b' c i (Z p i) :=
      fun c b b' => (hΦ _).symm
    simp only [e₁, e₂] at hp ⊢
    by_cases hz : ∀ i j, ‖Z p i - Z p j‖ ≤ 3 * ℓ
    · refine ⟨hz, ENNReal.ofReal_le_ofReal ?_⟩
      have b₁ : ∀ X : Fin 4 → Op ℓ, (∀ i, ‖X i‖ ≤ 2 * A ∧ X i (LocalSpace.one ℓ) = 0) →
          ‖Φ X‖ ≤ 16 * (A ^ 4 * ∏ j, B j) := fun X hX => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
        have h1 := chain_le (by linarith : 0 ≤ 2 * A) 3 X
          (fun j => β j (Z p j.castSucc - Z p j.succ)) B hX hB'
          (fun j u => hβ j _ u ((hz _ _).trans (by linarith))) h
        rw [hΦ]
        refine h1.trans ((mul_le_mul_of_nonneg_left (osc_le_norm h) (by positivity)).trans
          (le_of_eq ?_))
        ring
      have i₁ := norm_integral_le_const (μ := μ) fun b =>
        b₁ (fun i => centredAt μ D b (Z p i)) fun i => centred_bound H hμ hℓ hD _ _
      have i₂ := norm_finsum_letters_le
        (p := fun c : Fin 4 → Bool => c 0 = false ∧ Fintype.card {i // c i = true} = 2)
        (f := fun c => ∫ b, ∫ b', Φ (fun i => pairedAt μ D b b' c i (Z p i)) ∂μ ∂μ)
        (by positivity : 0 ≤ 16 * (A ^ 4 * ∏ j, B j)) fun c => norm_integral_le_const fun b =>
          norm_integral_le_const fun b' => b₁ _ fun i => paired_bound H hμ hℓ hD b b' c i _
      have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; norm_num
      rw [hc16] at i₂
      have h2 : ‖p 2‖ ≤ 3 * ℓ := by
        have := hz 3 0
        rwa [show Z p 0 = 0 from rfl, sub_zero, show Z p 3 = p 2 from rfl] at this
      have h3 : 1 + ‖latticePoint (p 2)‖ ≤ 7 * ℓ := by linarith [norm_lattice_le (p 2)]
      calc _ ≤ (7 * ℓ) * (16 * (A ^ 4 * ∏ j, B j) + (16 : ℕ) * (16 * (A ^ 4 * ∏ j, B j))) :=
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
  · calc C * (ℓ : ℝ) ^ C * (1904 * (A ^ 4 * ∏ j, B j))
        = (1904 * C) * (ℓ : ℝ) ^ C * A ^ 4 * ∏ j, B j := by ring
      _ ≤ (1904 * C : ℕ) * (ℓ : ℝ) ^ (1904 * C) * A ^ 4 * ∏ j, B j := by
          push_cast
          gcongr
          omega

end PlanarDrift.FlowSplit
