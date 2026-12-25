module

public import PlanarDrift.Proofs.Flow.Diffusivity.Level
public import PlanarDrift.Proofs.Flow.Diffusivity.Chains

/-! For `Flow.SecondOrders.Stmt` (§7.6): the sum over the positions of the second moments of
a chain, for any number of corrections (one bound without and one with the clusters), and for two
or three corrections, where all points are at a distance of at most `2ℓ`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowDiff

/-- A bound of a sum in `[0,∞]` gives a bound of the sum in `ℝ`. -/
theorem summable_of_ofReal {ι : Type*} {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal B) : Summable f ∧ ∑' i, f i ≤ B := by
  have h1 : Summable f := by
    have := ENNReal.summable_toReal (h.trans_lt ENNReal.ofReal_lt_top).ne
    simpa only [ENNReal.toReal_ofReal (h0 _)] using this
  exact ⟨h1, by rwa [← ENNReal.ofReal_tsum_of_nonneg h0 h1, ENNReal.ofReal_le_ofReal_iff hB] at h⟩

theorem abs_tsum_le {ι : Type*} {f a : ι → ℝ} (ha : Summable a) (h : ∀ i, |f i| ≤ a i) :
    Summable f ∧ |∑' i, f i| ≤ ∑' i, a i :=
  ⟨.of_norm_bounded ha h, (Real.norm_eq_abs _).symm.trans_le (tsum_of_norm_bounded ha.hasSum h)⟩

/-! ### A change of the bonds -/

/-- The difference of two chains with different bonds. -/
theorem oscBd_chain_sub {ℓ : ℝ} {N W η : ℝ} (hN : 0 ≤ N) (hW : 1 ≤ W) (hη : 0 ≤ η) : ∀ {m : ℕ}
    {E : Fin (m + 1) → Oper ℓ} {β β' : Fin m → SourceSpace →L[ℝ] LocalSpace ℓ},
    (∀ j, OscBd (E j) N) → (∀ j u, (β j u).osc ≤ W * ‖u‖) → (∀ j u, (β' j u).osc ≤ W * ‖u‖) →
    (∀ j u, (β' j u - β j u).osc ≤ η * ‖u‖) →
      OscBd (chain m E β' - chain m E β) (m * (N ^ (m + 1) * W ^ m * η))
  | 0, E, β, β', _, _, _, _ => by simp [chain, OscBd]
  | m + 1, E, β, β', hE, hβ, hβ', hd => by
      have hW0 : 0 ≤ W := by linarith
      have h1 := oscBd_chain_sub hN hW hη (m := m) (E := Fin.tail E) (β := Fin.tail β)
        (β' := Fin.tail β') (fun j => hE j.succ) (fun j => hβ j.succ) (fun j => hβ' j.succ)
        fun j => hd j.succ
      have h2 := oscBd_chain hN (m := m) (E := Fin.tail E) (β := Fin.tail β') (w := fun _ => W)
        (fun j => hE j.succ) (fun _ => hW0) fun j => hβ' j.succ
      have h3 := ((hE 0).comp hN hη (β := β' 0 - β 0) (fun u => hd 0 u) h2).add
        ((hE 0).comp hN hW0 (hβ 0) h1)
      have e : chain (m + 1) E β' - chain (m + 1) E β =
          ((E 0).comp (β' 0 - β 0)).comp (chain m (Fin.tail E) (Fin.tail β')) +
          ((E 0).comp (β 0)).comp (chain m (Fin.tail E) (Fin.tail β') -
            chain m (Fin.tail E) (Fin.tail β)) := by
        ext f
        simp [chain]
      rw [e]
      refine h3.mono ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h4 : 0 ≤ N ^ (m + 1 + 1) * W ^ m * η := by positivity
      push_cast
      calc _ = N ^ (m + 1 + 1) * W ^ m * η + m * (N ^ (m + 1 + 1) * W ^ m * η) * W := by ring
        _ ≤ N ^ (m + 1 + 1) * W ^ m * η * W + m * (N ^ (m + 1 + 1) * W ^ m * η) * W := by
          have h5 := le_mul_of_one_le_right h4 hW
          linarith
        _ = _ := by ring

/-! ### The expectation of a chain -/

section

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}
  {G K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

/-- The expectation of a chain with the first point `0` and equal bonds. -/
@[expose] noncomputable def meanChain (μ : Measure Drift) (D : Drift → Oper ℓ)
    (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) {m : ℕ} (p : Fin m → Fin 2 → ℤ) :
    Oper ℓ :=
  ∫ b, chainAt (fun _ => centredAt μ D b) (fun _ => Rm) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) ∂μ

/-- The norm of a chain, (7.16) in §7.5, for one drift. -/
theorem oscBd_chainAt {T : Oper ℓ} (h : Level G K ℓ Rm T) {N : ℝ} (hN : 0 ≤ N) {m : ℕ}
    {E : Fin (m + 1) → (Fin 2 → ℤ) → Oper ℓ} (hE : ∀ j z, OscBd (E j z) N)
    (z : Fin (m + 1) → Fin 2 → ℤ) : OscBd (chainAt E (fun _ => Rm) z)
      (N ^ (m + 1) * (G ^ m * bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) z)) := by
  have hG := h.one_le
  refine (oscBd_chain hN (E := fun j => E j (z j)) (fun j => hE j _) (fun j => mul_nonneg
    (by linarith : (0 : ℝ) ≤ G) (weight_nonneg' 1 (1 / 10) (K + ℓ) (z j.castSucc - z j.succ)))
    fun j u => h.bond.osc_le _ u).mono (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, bondProd]

theorem bondProd_nonneg {m : ℕ} (a : ℕ) (κ M : ℝ) (z : Fin (m + 1) → Fin 2 → ℤ) :
    0 ≤ bondProd (Bg.weight a κ M) z := Finset.prod_nonneg fun _ _ => weight_nonneg' _ _ _ _

theorem oscBd_meanChain (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) {m : ℕ}
    (p : Fin m → Fin 2 → ℤ) : OscBd (meanChain μ D Rm p) ((2 * A) ^ (m + 1) *
      (G ^ m * bondProd (Bg.weight 1 (1 / 10) (K + ℓ))
          (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))) := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  have h1 := bondProd_nonneg 1 (1 / 10) (K + ℓ) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)
  exact OscBd.integral (by positivity) (hc.measurable_chainAt _ _) fun b =>
    oscBd_chainAt h hA (fun _ z => hc.bound b z) _

omit [IsProbabilityMeasure μ] in
theorem meanChain_eq_zero (hc : Cor μ ℓ A D) {m : ℕ} {p : Fin m → Fin 2 → ℤ}
    (h : ¬NoIsolated ℓ (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)) : meanChain μ D Rm p = 0 :=
  hc.isolated m _ _ h

/-- The expectation and the functional commute. -/
theorem integral_second (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) {m : ℕ}
    (p : Fin m → Fin 2 → ℤ) (w : Fin 2 → ℤ) :
    ∫ b, secondMoment K Rm T (chainAt (fun _ => centredAt μ D b) (fun _ => Rm)
      (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)) w ∂μ =
      secondMoment K Rm T (meanChain μ D Rm p) w := by
  obtain ⟨Φ, hΦ⟩ := h.exists_second w
  have hG := h.one_le
  have hA := hc.two_nonneg
  have h1 := bondProd_nonneg 1 (1 / 10) (K + ℓ) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)
  simp only [← hΦ]
  exact Φ.integral_comp_comm (integrable_of_oscBd (by positivity) (hc.measurable_chainAt _ _)
    fun b => oscBd_chainAt h hA (fun _ z => hc.bound b z) _)

theorem diffusivityTerm_eq (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm (∫ d, D d ∂μ)) (m : ℕ) :
    diffusivityTerm μ K Rm D m = ∑' p : Fin m → Fin 2 → ℤ, secondMoment K Rm (∫ d, D d ∂μ)
      (meanChain μ D Rm p) ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) :=
  tsum_congr fun p => integral_second hc h p _

/-! ### Any number of corrections -/

theorem abs_term_le (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) {m : ℕ}
    (p : Fin m → Fin 2 → ℤ) :
    |secondMoment K Rm T (meanChain μ D Rm p)
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))| ≤
      9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m) *
        ((1 + ‖latticePoint ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))‖) *
          bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)) := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  have h1 := bondProd_nonneg 1 (1 / 10) (K + ℓ) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)
  refine (h.abs_second_le (by positivity) (oscBd_meanChain hc h p) _).trans (le_of_eq ?_)
  ring

/-- §7.6 without clusters. The constant does not depend on `m`. -/
theorem exists_term_all (H : Flow.ClusterAll.Stmt) : ∃ C : ℕ, ∀ {μ : Measure Drift}
    [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ} {G K : ℝ}
    {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}, Cor μ ℓ A D →
    Level G K ℓ Rm (∫ d, D d ∂μ) → ∀ m : ℕ,
      (Summable fun p : Fin m → Fin 2 → ℤ => secondMoment K Rm (∫ d, D d ∂μ) (meanChain μ D Rm p)
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))) ∧
      |diffusivityTerm μ K Rm D m| ≤ 9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m) *
        (C * (ℓ : ℝ) ^ C * K) ^ (m + 1) := by
  obtain ⟨C, hC⟩ := H (1 / 10) (by norm_num)
  refine ⟨C, fun {μ _ ℓ A D G K Rm} hc h m => ?_⟩
  have hG := h.one_le
  have hA := hc.two_nonneg
  have hK := h.length
  have hℓ : 1 ≤ ℓ := by have := h.three_le; omega
  obtain ⟨h1, h2⟩ := summable_of_ofReal (fun p => mul_nonneg (by positivity)
    (bondProd_nonneg 1 (1 / 10) (K + ℓ) _)) (by positivity) (hC m 0 K ℓ hK hℓ).2
  obtain ⟨h3, h4⟩ := abs_tsum_le (h1.mul_left _) (abs_term_le hc h (m := m))
  refine ⟨h3, ?_⟩
  rw [diffusivityTerm_eq hc h]
  refine h4.trans ?_
  rw [tsum_mul_left]
  gcongr

/-- §7.6 with the clusters. -/
theorem exists_term_cluster (H : Flow.ClusterSum.Stmt) (m : ℕ) (hm : 3 ≤ m) : ∃ C : ℕ,
    ∀ {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ} {G K : ℝ}
    {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}, Cor μ ℓ A D →
    Level G K ℓ Rm (∫ d, D d ∂μ) →
      |diffusivityTerm μ K Rm D m| ≤ 9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m) *
        (C * (ℓ : ℝ) ^ C * K ^ ((m + 1) / 2)) := by
  obtain ⟨C, hC⟩ := H (1 / 10) m 0 (by norm_num)
  refine ⟨C, fun {μ _ ℓ A D G K Rm} hc h => ?_⟩
  have hG := h.one_le
  have hA := hc.two_nonneg
  have hK := h.length
  have hℓ : 1 ≤ ℓ := by have := h.three_le; omega
  have h0 := (hC K ℓ hK hℓ).2
  rw [ite_eq_right (by omega)] at h0
  set S : Set (Fin m → Fin 2 → ℤ) :=
    {p | NoIsolated ℓ (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)} with hS
  set F : (Fin m → Fin 2 → ℤ) → ℝ := fun p =>
    (1 + ‖latticePoint ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))‖) *
      bondProd (Bg.weight 1 (1 / 10) (K + ℓ)) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) with hF
  have hF0 : ∀ p, 0 ≤ F p := fun p => mul_nonneg (by positivity) (bondProd_nonneg _ _ _ _)
  have h5 : ∀ p, S.indicator (fun p => ENNReal.ofReal (F p)) p = ENNReal.ofReal (S.indicator F p) :=
    fun p => by by_cases hp : p ∈ S <;> simp [hp]
  obtain ⟨h1, h2⟩ := summable_of_ofReal (f := S.indicator F)
    (fun p => indicator_nonneg (fun p _ => hF0 p) p) (by positivity)
    ((tsum_congr fun p => (h5 p).symm).trans_le h0)
  obtain ⟨-, h4⟩ := abs_tsum_le (h1.mul_left (9 * G ^ 2 * ((2 * A) ^ (m + 1) * G ^ m)))
    (f := fun p => secondMoment K Rm (∫ d, D d ∂μ) (meanChain μ D Rm p)
      ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))) fun p => by
        by_cases hp : p ∈ S
        · rw [indicator_of_mem hp]
          exact abs_term_le hc h p
        · obtain ⟨Φ, hΦ⟩ := h.exists_second
            ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))
          rw [indicator_of_notMem hp, meanChain_eq_zero hc hp, ← hΦ, map_zero]
          simp
  rw [diffusivityTerm_eq hc h]
  refine h4.trans ?_
  rw [tsum_mul_left]
  gcongr

end

end PlanarDrift.FlowDiff
