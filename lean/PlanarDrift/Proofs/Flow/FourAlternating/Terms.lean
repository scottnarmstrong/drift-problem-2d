module

public import PlanarDrift.Proofs.Flow.FourAlternating.Data
public import PlanarDrift.Statements.Flow.FourStep

/-! For `Flow.FourAlternating.Stmt` (§7.6): the pairing `ABAB` is a sum of three terms, one
with the functional `Ψ` and two with the first moments, and the difference between two lengths is
that of the leading part of the first one, up to the sum of the errors. -/

public section

open MeasureTheory Set

namespace PlanarDrift.FourAlt

open CouplingB FlowDiff

variable {ℓ : ℕ} {a : ℝ} {μ : Measure Drift} [IsProbabilityMeasure μ]

/-- The pairing `ABAB` as a sum over the positions `s`, `r`, `w`. -/
theorem pairing_eq (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    {D : Drift → Op ℓ} (hc : Centred ℓ a μ (centredAt μ D)) {ψ : SourceSpace →L[ℝ] ℝ}
    {φ : Fin 2 → SourceSpace →L[ℝ] ℝ} (hψ : ∀ u, ψ u = meanFunctional K R u)
    (hφ : ∀ i u, φ i u = momentFunctional K R i u) :
    diffusivityPairing μ K R D pairABAB = ∑' p,
      (expect μ (centredAt μ D) (altTerm R ψ (momentDatum K R (∫ d, D d ∂μ))) p -
        2 * ∑ i, expect μ (centredAt μ D)
          (altTerm R (φ i) fun _ _ => linearHat K R (∫ d, D d ∂μ) i) p) := by
  let E : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) ≃ (Fin 3 → Fin 2 → ℤ) :=
    ⟨fun p => ![p.1, p.2.1, p.1 + p.2.2], fun q => (q 0, q 1, q 2 - q 0),
      fun p => by simp, fun q => by
        ext i j; fin_cases i <;> simp⟩
  rw [diffusivityPairing, ← E.tsum_eq]
  refine tsum_congr fun p => ?_
  have i0 := (isTerm_alt a R ψ (momentDatum K R (∫ d, D d ∂μ))).integrable hc p
  have i1 := fun i => (isTerm_alt a R (φ i)
    fun _ _ => linearHat K R (∫ d, D d ∂μ) i).integrable hc p
  have i2 := (integrable_finsetSum Finset.univ fun i _ => i1 i).const_mul 2
  rw [(isTerm_alt a R ψ (momentDatum K R (∫ d, D d ∂μ))).expect_eq hc p]
  simp only [(isTerm_alt a R (φ _) fun _ _ => linearHat K R (∫ d, D d ∂μ) _).expect_eq hc p]
  rw [← integral_finsetSum _ fun i _ => i1 i, ← integral_const_mul, ← integral_sub i0 i2]
  refine Eq.trans ?_ (integral_integral (f := fun b b' =>
    altTerm R ψ (momentDatum K R (∫ d, D d ∂μ)) p.1 p.2.1 p.2.2 (centredAt μ D b 0)
        (centredAt μ D b p.2.1) (centredAt μ D b' p.1) (centredAt μ D b' (p.1 + p.2.2)) -
      2 * ∑ i, altTerm R (φ i) (fun _ _ => linearHat K R (∫ d, D d ∂μ) i) p.1 p.2.1 p.2.2
        (centredAt μ D b 0) (centredAt μ D b p.2.1) (centredAt μ D b' p.1)
        (centredAt μ D b' (p.1 + p.2.2))) (i0.sub i2))
  simp only [secondMoment, ← hψ, ← hφ]
  rfl

/-- The difference between two lengths of the pairing `ABAB`. -/
theorem pairing_sub {G ε K K' : ℝ} {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    {Q A : ℝ} (hμ : IsDriftLaw μ Q) {D : Drift → Op ℓ} (hD : IsCorrection ℓ A D)
    (hc : Centred ℓ a μ (centredAt μ D)) {I : SourceSpace →L[ℝ] ℝ} (hI : ∀ u, I u = u.integral)
    (h : Levels G ε K K' ℓ Rm Rm' (∫ d, D d ∂μ)) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (he : ∀ i, ‖linearHat K Rm (∫ d, D d ∂μ) i - LocalSpace.coord ℓ i‖ ≤ 2 * (G * ε))
    (he' : ∀ i, ‖linearHat K' Rm' (∫ d, D d ∂μ) i - LocalSpace.coord ℓ i‖ ≤ 2 * (G * ε))
    {ψ ψ' : SourceSpace →L[ℝ] ℝ} (hψ : ∀ u, ψ u = meanFunctional K Rm u)
    (hψ' : ∀ u, ψ' u = meanFunctional K' Rm' u)
    (aψ : ∀ s, Approx G (relErr (2 * (ε * K)) ℓ s) (rate K s) ψ ψ' I I)
    {t t' : (Fin 2 → ℤ) → Fin 2 → ℝ} {w : (Fin 2 → ℤ) → ℝ} (hw : ∀ s, 0 ≤ w s)
    (hwn : ∀ s, w s * (1 + ‖latticePoint s‖) ≤ 1)
    (hS : Summable fun s => w s ^ 2)
    (hSS : Summable fun s => w s ^ 2 * relErr (2 * (ε * K)) ℓ s * rate K s)
    (hβ : ∀ (s x : Fin 2 → ℤ) (c : ℝ), (c = 1 ∧ ‖x - s‖ ≤ 2 * ℓ ∨ c = -1 ∧ ‖x + s‖ ≤ 2 * ℓ) →
      OscApprox (G * w s) (relErr (2 * (ε * K)) ℓ s) (rate K s) (Rm x) (Rm' x)
        (slopeBond ℓ I fun j => c * t s j) (slopeBond ℓ I fun j => c * t' s j)) :
    |(diffusivityPairing μ K' Rm' D pairABAB - diffusivityPairing μ K Rm D pairABAB) -
      ∑' s, (quadForm (leadingStrength μ D) (altCoeff (t' s) s) -
        quadForm (leadingStrength μ D) (altCoeff (t s) s))| ≤
      5 * ((2 * ℓ + 1) ^ 4 * (3840 * a ^ 4 * G ^ 6 *
        ∑' s, w s ^ 2 * relErr (2 * (ε * K)) ℓ s * rate K s)) := by
  have hG := h.fst.one_le
  have hG0 : 0 < G := by linarith
  have hK0 : 0 < K := by linarith [h.fst.length]
  have hδ : ∀ s, 0 ≤ relErr (2 * (ε * K)) ℓ s := fun s => relErr_nonneg (by positivity) ℓ s
  have hρ := rate_nonneg K
  set S : (Fin 2 → ℤ) → ℝ := fun s => 3840 * a ^ 4 * G ^ 6 * w s ^ 2 with hSdef
  have S0 : ∀ s, 0 ≤ S s := fun s => by positivity
  have S1 : Summable S := hS.mul_left _
  have e1 : ∀ s, S s * relErr (2 * (ε * K)) ℓ s * rate K s = 3840 * a ^ 4 * G ^ 6 *
      (w s ^ 2 * relErr (2 * (ε * K)) ℓ s * rate K s) := fun s => by simp only [hSdef]; ring
  have S2 : Summable fun s => S s * relErr (2 * (ε * K)) ℓ s * rate K s := by
    simp only [e1]; exact hSS.mul_left _
  have S3 : ∑' s, S s * relErr (2 * (ε * K)) ℓ s * rate K s = 3840 * a ^ 4 * G ^ 6 *
      ∑' s, w s ^ 2 * relErr (2 * (ε * K)) ℓ s * rate K s := by
    simp only [e1]; exact tsum_mul_left
  have w3 : ∀ s, w s ^ 3 * (1 + ‖latticePoint s‖) ≤ w s ^ 2 := fun s => by
    calc _ = w s ^ 2 * (w s * (1 + ‖latticePoint s‖)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (hwn s)
  choose φ hφ using h.fst.exists_psi_moment
  choose φ' hφ' using h.snd.exists_psi_moment
  obtain ⟨u1, u1', -, v1⟩ := sum_sub hμ hD hc hI
    (isTerm_alt a Rm ψ (momentDatum K Rm (∫ d, D d ∂μ)))
    (isTerm_alt a Rm' ψ' (momentDatum K' Rm' (∫ d, D d ∂μ)))
    (m := fun s => altCoeff (t s) s) (m' := fun s => altCoeff (t' s) s) S0 hδ hρ S1 S2
    fun s r v hr hv A A' B B' n1 n2 n3 n4 o1 o2 o3 o4 => by
      have k := approx_alt hG0.le (hw s) (hδ s) (hρ s) (aψ s) (hβ s) hr hv
        (oscVec_datum h hε hε1 he he' s hv) n1 n2 n3 n4 o1 o2 o3 o4
      rw [lead_alt, lead_alt] at k
      refine k.mono ?_ (hδ s) (hρ s)
      calc _ = 3840 * a ^ 4 * G ^ 6 * (w s ^ 3 * (1 + ‖latticePoint s‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (w3 s) (by positivity)
  have mom := fun i => sum_sub hμ hD hc hI
    (isTerm_alt a Rm (φ i) fun _ _ => linearHat K Rm (∫ d, D d ∂μ) i)
    (isTerm_alt a Rm' (φ' i) fun _ _ => linearHat K' Rm' (∫ d, D d ∂μ) i)
    (m := fun _ _ => 0) (m' := fun _ _ => 0) S0 hδ hρ S1 S2
    fun s r v hr hv A A' B B' n1 n2 n3 n4 o1 o2 o3 o4 => by
      have k := approx_alt hG0.le (hw s) (hδ s) (hρ s)
        (approx_moment h hε hε1 (hφ i) (hφ' i) s) (hβ s) hr hv
        (h := fun _ _ => linearHat K Rm (∫ d, D d ∂μ) i)
        (h' := fun _ _ => linearHat K' Rm' (∫ d, D d ∂μ) i)
        (oscVec_linear h hε hε1 he he' s i) n1 n2 n3 n4 o1 o2 o3 o4
      have z : quadLead I (fun _ => 0) A A' B B' = 0 := by simp [quadLead]
      rw [z]
      simp only [_root_.zero_apply] at k
      refine k.mono ?_ (hδ s) (hρ s)
      calc _ = 512 * a ^ 4 * G ^ 5 * (w s ^ 3 * (1 + ‖latticePoint s‖)) := by ring
        _ ≤ 512 * a ^ 4 * G ^ 5 * w s ^ 2 :=
          mul_le_mul_of_nonneg_left (w3 s) (by positivity)
        _ ≤ _ := by
          have h5 : G ^ 5 ≤ G ^ 6 := pow_le_pow_right₀ hG (by norm_num)
          simp only [hSdef]
          gcongr
          norm_num
  have z : quadForm (leadingStrength μ D) (fun _ => 0) = 0 := by simp [quadForm]
  simp only [z, sub_zero, tsum_zero, S3] at mom
  rw [S3] at v1
  have hs := (hasSum_sum (s := Finset.univ) fun i _ => (mom i).1.hasSum).mul_left 2
  have hs' := (hasSum_sum (s := Finset.univ) fun i _ => (mom i).2.1.hasSum).mul_left 2
  rw [pairing_eq K Rm hc hψ hφ, pairing_eq K' Rm' hc hψ' hφ', (u1.hasSum.sub hs).tsum_eq,
    (u1'.hasSum.sub hs').tsum_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  have v2 := (mom 0).2.2.2
  have v3 := (mom 1).2.2.2
  rw [abs_le] at v1 v2 v3 ⊢
  constructor <;> linarith [v1.1, v1.2, v2.1, v2.2, v3.1, v3.2]

end PlanarDrift.FourAlt
