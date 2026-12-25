module

public import PlanarDrift.Proofs.Flow.BlocksShort.Factor

/-! For `Flow.BlocksShort.Stmt`, §7.6: the sums over the positions for the consecutive
divisions `AABBB`, `AAABB`, `AABBCC`, without a factor `K`. The positions are those inside the
blocks and the differences `t` between the last point of a block and the first of the next one. -/

public section

open MeasureTheory Set PlanarDrift.FlowDiff

namespace PlanarDrift.FlowBlocks

/-- The points of `AABBB`: inside the first block, the long bond, inside the second block. -/
@[expose] def posE₂₃ : (Fin 4 → Fin 2 → ℤ) ≃
    ((Fin 1 → Fin 2 → ℤ) × (Fin 2 → ℤ)) × (Fin 2 → Fin 2 → ℤ) where
  toFun p := ((![p 0], p 1 - p 0), ![p 2 - p 1, p 3 - p 1])
  invFun q := ![q.1.1 0, q.1.2 + q.1.1 0, q.2 0 + (q.1.2 + q.1.1 0), q.2 1 + (q.1.2 + q.1.1 0)]
  left_inv p := by funext j; fin_cases j <;> simp
  right_inv q := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext j; fin_cases j; simp
    · simp
    · funext j; fin_cases j <;> simp

/-- The points of `AAABB`. -/
@[expose] def posE₃₂ : (Fin 4 → Fin 2 → ℤ) ≃
    ((Fin 2 → Fin 2 → ℤ) × (Fin 2 → ℤ)) × (Fin 1 → Fin 2 → ℤ) where
  toFun p := ((![p 0, p 1], p 2 - p 1), ![p 3 - p 2])
  invFun q := ![q.1.1 0, q.1.1 1, q.1.2 + q.1.1 1, q.2 0 + (q.1.2 + q.1.1 1)]
  left_inv p := by funext j; fin_cases j <;> simp
  right_inv q := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext j; fin_cases j <;> simp
    · simp
    · funext j; fin_cases j; simp

/-- The points of `AABBCC`. -/
@[expose] def posE₂₂₂ : (Fin 5 → Fin 2 → ℤ) ≃ ((Fin 1 → Fin 2 → ℤ) × (Fin 2 → ℤ)) ×
    (((Fin 1 → Fin 2 → ℤ) × (Fin 2 → ℤ)) × (Fin 1 → Fin 2 → ℤ)) where
  toFun p := ((![p 0], p 1 - p 0), ((![p 2 - p 1], p 3 - p 2), ![p 4 - p 3]))
  invFun q := ![q.1.1 0, q.1.2 + q.1.1 0, q.2.1.1 0 + (q.1.2 + q.1.1 0),
    q.2.1.2 + (q.2.1.1 0 + (q.1.2 + q.1.1 0)),
    q.2.2 0 + (q.2.1.2 + (q.2.1.1 0 + (q.1.2 + q.1.1 0)))]
  left_inv p := by funext j; fin_cases j <;> simp
  right_inv q := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) ?_)
    · funext j; fin_cases j; simp
    · simp
    · funext j; fin_cases j; simp
    · simp
    · funext j; fin_cases j; simp

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}
  {G K B : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {Ss : SourceSpace →L[ℝ] SourceSpace}

/-- What is used about the reflection, §7.6. -/
structure IsReflected (μ : Measure Drift) (K : ℝ) (D : Drift → Oper ℓ)
    (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) (Ss : SourceSpace →L[ℝ] SourceSpace) : Prop where
  chain : ∀ (m : ℕ) (q : Fin m → Fin 2 → ℤ),
    (meanChain μ D Rm q).comp Sd = Ss.comp (meanChain μ D Rm (-q))
  linear : ∀ i, Sd (linearHat K Rm (∫ d, D d ∂μ) i) = -linearHat K Rm (∫ d, D d ∂μ) i

/-- The bound for two blocks. -/
theorem two_blocks_le (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm (∫ d, D d ∂μ))
    (hr : IsReflected μ K D Rm Sd Ss)
    (hB : IsSumBond Sd Ss B (∑' t, Rm (-t)) fun i => ∑' t : Fin 2 → ℤ, (t i : ℝ) • Rm (-t))
    {n m₁ m₂ : ℕ} (hm₁ : m₁ ≤ 2) (hm₂ : m₂ ≤ 2) {κ : Type*} [Fintype κ] (c : Fin (n + 1) → κ)
    (φ : (Fin n → Fin 2 → ℤ) ≃
      ((Fin m₁ → Fin 2 → ℤ) × (Fin 2 → ℤ)) × (Fin m₂ → Fin 2 → ℤ))
    (h1 : ∀ p, meanBlocks μ D Rm c p = ((meanChain μ D Rm (φ p).1.1).comp
      (Rm (-(φ p).1.2))).comp (meanChain μ D Rm (φ p).2))
    (h2 : ∀ p, lastPt p = lastPt (φ p).1.1 + (φ p).1.2 + lastPt (φ p).2) :
    |diffusivityBlocks μ K Rm D c| ≤ 17 * (G * (1250 * G ^ 7 * (2 * A) ^ (m₁ + 1) *
      (B * (1250 * G ^ 7 * (2 * A) ^ (m₂ + 1) * G)))) := by
  have a1 := ((isBlock hc h hm₂ (hr.chain m₂)).tail h.square h.linear hr.linear).step
    (isBlock hc h hm₁ (hr.chain m₁)) hB
  have a2 := abs_tsum_second_le h
    ((((mom_block hc hm₁).comp (mom_bond h)).comp (mom_block hc hm₂)).equiv φ) a1
  rw [diffusivityBlocks_eq hc h]
  have e (p : Fin n → Fin 2 → ℤ) : secondMoment K Rm (∫ d, D d ∂μ) (meanBlocks μ D Rm c p)
      ((Fin.cons 0 p : Fin (n + 1) → Fin 2 → ℤ) (Fin.last n)) =
        secondMoment K Rm (∫ d, D d ∂μ) (((meanChain μ D Rm (φ p).1.1).comp
          (Rm (-(φ p).1.2))).comp (meanChain μ D Rm (φ p).2))
          (lastPt (φ p).1.1 + (φ p).1.2 + lastPt (φ p).2) := by
    rw [← h1, ← h2]; rfl
  rw [tsum_congr e]
  exact a2.trans_eq (by ring)

/-- The bound for `AABBB` and `AAABB`. -/
theorem five_le (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm (∫ d, D d ∂μ))
    (hr : IsReflected μ K D Rm Sd Ss)
    (hB : IsSumBond Sd Ss B (∑' t, Rm (-t)) fun i => ∑' t : Fin 2 → ℤ, (t i : ℝ) • Rm (-t))
    {c : Fin 5 → Fin 2} (hc' : c = ![0, 0, 1, 1, 1] ∨ c = ![0, 0, 0, 1, 1]) :
    |diffusivityBlocks μ K Rm D c| ≤ 17 * 1250 ^ 2 * G ^ 16 * B * (2 * A) ^ 5 := by
  rcases hc' with rfl | rfl
  · refine (two_blocks_le hc h hr hB (m₁ := 1) (m₂ := 2) (by norm_num) (by norm_num) _ posE₂₃
      (fun p => meanBlocks_aabbb hc h p) fun p => ?_).trans_eq (by ring)
    change p 3 = p 0 + (p 1 - p 0) + (p 3 - p 1)
    abel
  · refine (two_blocks_le hc h hr hB (m₁ := 2) (m₂ := 1) (by norm_num) (by norm_num) _ posE₃₂
      (fun p => meanBlocks_aaabb hc h p) fun p => ?_).trans_eq (by ring)
    change p 3 = p 1 + (p 2 - p 1) + (p 3 - p 2)
    abel

/-- The bound for `AABBCC`. -/
theorem six_le (hc : Cor μ ℓ A D) (h : Level G K ℓ Rm (∫ d, D d ∂μ))
    (hr : IsReflected μ K D Rm Sd Ss)
    (hB : IsSumBond Sd Ss B (∑' t, Rm (-t)) fun i => ∑' t : Fin 2 → ℤ, (t i : ℝ) • Rm (-t)) :
    |diffusivityBlocks μ K Rm D (![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3)| ≤
      25 * 1250 ^ 3 * G ^ 23 * B ^ 2 * (2 * A) ^ 6 := by
  have h1 : 1 ≤ 2 := by norm_num
  have b := isBlock hc h h1 (hr.chain 1)
  have a1 := ((b.tail h.square h.linear hr.linear).step b hB).step b hB
  have m1 := (mom_block (Rm := Rm) hc h1).comp (mom_bond h)
  have a2 := abs_tsum_second_le h ((m1.comp (m1.comp (mom_block hc h1))).equiv posE₂₂₂) a1
  rw [diffusivityBlocks_eq hc h]
  refine (le_of_eq (congrArg abs (tsum_congr fun p => ?_))).trans (a2.trans_eq (by ring))
  rw [meanBlocks_aabbcc hc h]
  refine congrArg (secondMoment K Rm (∫ d, D d ∂μ) _) ?_
  change p 4 = p 0 + (p 1 - p 0) + (p 2 - p 1 + (p 3 - p 2) + (p 4 - p 3))
  abel

end PlanarDrift.FlowBlocks
