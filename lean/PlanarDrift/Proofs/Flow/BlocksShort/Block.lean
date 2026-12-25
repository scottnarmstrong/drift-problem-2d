module

public import PlanarDrift.Proofs.Flow.BlocksShort.Tail
public import PlanarDrift.Proofs.Flow.Diffusivity.SquarePairs

/-! For `Flow.BlocksShort.Stmt`, §7.6: the operator `𝖬` of a block with two or three
corrections, `𝖬 = ∑ 𝔼[𝖣'_0 𝖱̄ 𝖣'_{q_1} ⋯ 𝖣'_{q_m}]`. Its summands are `meanChain`. They vanish
unless all points are close, so `𝖬` and its first moments have the norm `Λ ε^{m+1}`; they vanish on
constants, and `𝖬` commutes with the reflection. -/

public section

open MeasureTheory Set PlanarDrift.FlowDiff

namespace PlanarDrift.FlowBlocks

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}
  {G K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : Oper ℓ}

/-- The last point of a chain which begins at `0`. -/
@[expose] def lastPt {m : ℕ} (q : Fin m → Fin 2 → ℤ) : Fin 2 → ℤ :=
  (Fin.cons 0 q : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)

/-- The positions of the points of a block after the first one. -/
@[expose] def nearBox (ℓ m : ℕ) : Finset (Fin m → Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => box (2 * ℓ)

theorem mem_nearBox {m : ℕ} {q : Fin m → Fin 2 → ℤ} :
    q ∈ nearBox ℓ m ↔ ∀ j, ‖q j‖ ≤ 2 * ℓ := by
  simp [nearBox, Fintype.mem_piFinset, mem_box]

omit [IsProbabilityMeasure μ] in
theorem meanChain_far (hc : Cor μ ℓ A D) {m : ℕ} (hm : m ≤ 2) {q : Fin m → Fin 2 → ℤ}
    (hq : q ∉ nearBox ℓ m) : meanChain μ D Rm q = 0 :=
  meanChain_eq_zero hc fun hn => hq <| mem_nearBox.2 fun j => by
    simpa using norm_le_of_noIsolated hm (z := Fin.cons 0 q) (by simp) hn j.succ

/-- The operator `𝖬` of a block with `m + 1` corrections. -/
@[expose] noncomputable def blockOp (μ : Measure Drift) (D : Drift → Oper ℓ)
    (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (m : ℕ) : Oper ℓ :=
  ∑ q ∈ nearBox ℓ m, meanChain μ D Rm q

/-- The first moments of a block, for the position of its last correction. -/
@[expose] noncomputable def blockMoment (μ : Measure Drift) (D : Drift → Oper ℓ)
    (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (m : ℕ) (i : Fin 2) : Oper ℓ :=
  ∑ q ∈ nearBox ℓ m, (lastPt q i : ℝ) • meanChain μ D Rm q

omit [IsProbabilityMeasure μ] in
theorem mom_block (hc : Cor μ ℓ A D) {m : ℕ} (hm : m ≤ 2) :
    Mom (fun q : Fin m → Fin 2 → ℤ => meanChain μ D Rm q) lastPt (blockOp μ D Rm m)
      (blockMoment μ D Rm m) :=
  .of_finset _ _ fun _ hq => meanChain_far hc hm hq

/-- The number of the configurations of a block. -/
theorem card_nearBox_le (h : Level G K ℓ Rm T) {m : ℕ} (hm : m ≤ 2) :
    ((nearBox ℓ m).card : ℝ) ≤ (5 * G) ^ 4 := by
  have h1 := h.one_le_side
  have h2 := h.side
  have h3 : (1 : ℝ) ≤ (4 * ℓ + 1) ^ 2 := one_le_pow₀ (by linarith)
  have h4 : ((nearBox ℓ m).card : ℝ) = ((4 * ℓ + 1 : ℝ) ^ 2) ^ m := by
    rw [nearBox, Fintype.card_piFinset]
    simp only [card_box, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  rw [h4]
  calc _ ≤ ((4 * ℓ + 1 : ℝ) ^ 2) ^ 2 := pow_le_pow_right₀ h3 hm
    _ = (4 * ℓ + 1 : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr; linarith

/-- The norm of `𝖬` and of its first moments. -/
theorem oscBd_block (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm T) {m : ℕ} (hm : m ≤ 2)
    {a : (Fin m → Fin 2 → ℤ) → ℝ} (ha : ∀ q ∈ nearBox ℓ m, |a q| ≤ 2 * ℓ) :
    OscBd (∑ q ∈ nearBox ℓ m, a q • meanChain μ D Rm q)
      (1250 * G ^ 7 * (2 * A) ^ (m + 1)) := by
  have hG := h.one_le
  have hG0 : 0 ≤ G := by linarith
  have hA := hc.two_nonneg
  refine (OscBd.sum _ (N := fun _ => 2 * G * ((2 * A) ^ (m + 1) * G ^ 2)) fun q hq =>
    ((oscBd_meanChain' hc h q).smul (a q)).mono ?_).mono ?_
  · have h1 := (ha q hq).trans (mul_le_mul_of_nonneg_left h.side zero_le_two)
    have h2 : G ^ m ≤ G ^ 2 := pow_le_pow_right₀ hG hm
    gcongr
  · rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ (5 * G) ^ 4 * (2 * G * ((2 * A) ^ (m + 1) * G ^ 2)) := by
          gcongr
          exact card_nearBox_le h hm
      _ = _ := by ring

section symm

variable {Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {Ss : SourceSpace →L[ℝ] SourceSpace}

theorem chain_refl : ∀ {m : ℕ} {E E' : Fin (m + 1) → Oper ℓ}
    {β β' : Fin m → SourceSpace →L[ℝ] LocalSpace ℓ}, (∀ j w, E j (Sd w) = Ss (E' j w)) →
    (∀ j u, β j (Ss u) = Sd (β' j u)) → ∀ w, chain m E β (Sd w) = Ss (chain m E' β' w)
  | 0, _, _, _, _, hE, _, w => hE 0 w
  | m + 1, E, E', β, β', hE, hβ, w => by
      have h1 := chain_refl (m := m) (E := Fin.tail E) (E' := Fin.tail E') (β := Fin.tail β)
        (β' := Fin.tail β') (fun j => hE j.succ) (fun j => hβ j.succ) w
      simp only [chain, ContinuousLinearMap.comp_apply]
      rw [h1, hβ, hE]

/-- The expectation of a chain and the reflection, as `pair_refl` for two corrections. -/
theorem meanChain_refl {Q : ℝ} (hμ : IsDriftLaw μ Q) (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm T)
    (hr : ∀ b z, (centredAt μ D (Drift.conj refl b) z).comp Sd = Ss.comp (centredAt μ D b (-z)))
    (hR : ∀ x, (Rm x).comp Ss = Sd.comp (Rm (-x))) {m : ℕ} (q : Fin m → Fin 2 → ℤ) :
    (meanChain μ D Rm q).comp Sd = Ss.comp (meanChain μ D Rm (-q)) := by
  have hA := hc.two_nonneg
  have hG := h.one_le
  have hi (q : Fin m → Fin 2 → ℤ) : Integrable (fun b => chainAt (fun _ => centredAt μ D b)
      (fun _ => Rm) (Fin.cons 0 q : Fin (m + 1) → Fin 2 → ℤ)) μ :=
    integrable_of_oscBd (mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (bondProd_nonneg _ _ _ _))) (hc.measurable_chainAt _ _) fun b =>
        oscBd_chainAt h hA (fun _ z => hc.bound b z) _
  obtain ⟨h1, h2⟩ := integral_conj hμ (hi q)
  have h3 : (Fin.cons 0 (-q) : Fin (m + 1) → Fin 2 → ℤ) = -Fin.cons 0 q := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [meanChain, meanChain, ← h2, integral_comp_right h1, integral_comp_left (hi (-q)), h3]
  refine integral_congr_ae (.of_forall fun b => ContinuousLinearMap.ext fun w => ?_)
  refine chain_refl (fun j w => ?_) (fun j u => ?_) w
  · exact congrArg (fun S : Oper ℓ => S w) (hr b _)
  · have := congrArg (fun S : SourceSpace →L[ℝ] LocalSpace ℓ => S u) (hR
      ((Fin.cons 0 q : Fin (m + 1) → Fin 2 → ℤ) j.castSucc -
        (Fin.cons 0 q : Fin (m + 1) → Fin 2 → ℤ) j.succ))
    simp only [ContinuousLinearMap.comp_apply, neg_sub] at this
    rw [this]
    simp only [Pi.neg_apply, neg_sub_neg]

/-- The properties of the operator `𝖬` of a block. -/
theorem isBlock (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm T) {m : ℕ} (hm : m ≤ 2)
    (hr : ∀ q : Fin m → Fin 2 → ℤ,
      (meanChain μ D Rm q).comp Sd = Ss.comp (meanChain μ D Rm (-q))) :
    IsBlock Sd Ss (1250 * G ^ 7 * (2 * A) ^ (m + 1)) (blockOp μ D Rm m)
      (blockMoment μ D Rm m) := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  refine ⟨by positivity, ?_, fun i => oscBd_block hc h hm fun q hq => ?_, fun w => ?_⟩
  · have h1 := oscBd_block hc h hm (Rm := Rm) (a := fun _ => 1)
      fun q _ => by rw [abs_one]; linarith [h.one_le_side]
    simp only [one_smul] at h1
    exact h1
  · exact (abs_int_le_norm _ i).trans (last_le (mem_nearBox.1 hq) _)
  · simp only [blockOp, _root_.sum_apply, map_sum]
    refine Finset.sum_equiv (Equiv.neg _) (fun q => ?_) fun q _ => ?_
    · simp [mem_nearBox]
    · exact congrArg (fun S : Oper ℓ => S w) (hr q)

end symm

end PlanarDrift.FlowBlocks
