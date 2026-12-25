module

public import PlanarDrift.Proofs.Flow.BlocksShort.Mom

/-! For `Flow.BlocksShort.Stmt`, §7.6: the sum over all positions of the second moments of a
chain of blocks. The operators of the blocks are bounded by the distance from the constants, the
sum of a bond is bounded up to constants, and its first moment too for odd sources. So a chain is
estimated from its last block to its first one, without a factor `K`. -/

public section

open Set PlanarDrift.FlowDiff

namespace PlanarDrift.FlowBlocks

variable {ℓ : ℕ} {Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {Ss : SourceSpace →L[ℝ] SourceSpace}

/-- The operator `𝖬` of a block and its first moments. -/
structure IsBlock (Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) (Ss : SourceSpace →L[ℝ] SourceSpace)
    (P : ℝ) (M : Oper ℓ) (M' : Fin 2 → Oper ℓ) : Prop where
  nonneg : 0 ≤ P
  bound : OscBd M P
  moment : ∀ i, OscBd (M' i) P
  symm : ∀ w, M (Sd w) = Ss (M w)

/-- The sum over the positions of a bond and its first moments. -/
structure IsSumBond (Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ) (Ss : SourceSpace →L[ℝ] SourceSpace)
    (B : ℝ) (R : SourceSpace →L[ℝ] LocalSpace ℓ) (R' : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ) :
    Prop where
  nonneg : 0 ≤ B
  bound : ∀ u, (R u).osc ≤ B * ‖u‖
  moment : ∀ u i, Ss u = -u → (R' i u).osc ≤ B * ‖u‖
  symm : ∀ u, R (Ss u) = Sd (R u)

/-- The bounds of a chain of blocks, applied to the data `s` and `x i`. -/
structure Tail (Ss : SourceSpace →L[ℝ] SourceSpace) (s : LocalSpace ℓ) (x : Fin 2 → LocalSpace ℓ)
    (N k : ℝ) (S : Oper ℓ) (S' : Fin 2 → Oper ℓ) : Prop where
  square : ‖S s‖ ≤ N
  linear : ∀ i, ‖S (x i)‖ ≤ N
  odd : ∀ i, Ss (S (x i)) = -S (x i)
  moment : ∀ i, ‖S' i (x i)‖ ≤ k * N

variable {s : LocalSpace ℓ} {x : Fin 2 → LocalSpace ℓ}

/-- The last block. -/
theorem IsBlock.tail {P G : ℝ} {M : Oper ℓ} {M' : Fin 2 → Oper ℓ} (h : IsBlock Sd Ss P M M')
    (hs : s.osc ≤ G) (hx : ∀ i, (x i).osc ≤ G) (hodd : ∀ i, Sd (x i) = -x i) :
    Tail Ss s x (P * G) 1 M M' where
  square := h.bound.apply h.nonneg hs
  linear i := h.bound.apply h.nonneg (hx i)
  odd i := by rw [← h.symm, hodd, map_neg]
  moment i := by rw [one_mul]; exact (h.moment i).apply h.nonneg (hx i)

/-- One more bond and one more block. -/
theorem Tail.step {P B N k : ℝ} {M : Oper ℓ} {M' : Fin 2 → Oper ℓ} (h : IsBlock Sd Ss P M M')
    {R : SourceSpace →L[ℝ] LocalSpace ℓ} {R' : Fin 2 → SourceSpace →L[ℝ] LocalSpace ℓ}
    (hR : IsSumBond Sd Ss B R R') {S : Oper ℓ} {S' : Fin 2 → Oper ℓ} (hS : Tail Ss s x N k S S') :
    Tail Ss s x (P * (B * N)) (k + 2) ((M.comp R).comp S) fun i =>
      ((M' i).comp R + M.comp (R' i)).comp S + (M.comp R).comp (S' i) := by
  have hP := h.nonneg
  have hB := hR.nonneg
  have key {X : Oper ℓ} (hX : OscBd X P) {u : SourceSpace} {a : ℝ} (hu : ‖u‖ ≤ a) :
      ‖X (R u)‖ ≤ P * (B * a) := hX.apply hP ((hR.bound u).trans (by gcongr))
  refine ⟨key h.bound hS.square, fun i => key h.bound (hS.linear i), fun i => ?_, fun i => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply]
    rw [← h.symm, ← hR.symm, hS.odd, map_neg, map_neg]
  · have h1 := key (h.moment i) (hS.linear i)
    have h2 : ‖M (R' i (S (x i)))‖ ≤ P * (B * N) := h.bound.apply hP
      ((hR.moment _ i (hS.odd i)).trans (by gcongr; exact hS.linear i))
    have h3 := key h.bound (hS.moment i)
    simp only [ContinuousLinearMap.comp_apply, add_apply]
    calc _ ≤ P * (B * N) + P * (B * N) + P * (B * (k * N)) :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
      _ = _ := by ring

section

variable {G K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : Oper ℓ}

/-- The sum over the positions of the second moments. -/
theorem abs_tsum_second_le (h : Level G K ℓ Rm T) {ι : Type*} {f : ι → Oper ℓ}
    {e : ι → Fin 2 → ℤ} {S : Oper ℓ} {S' : Fin 2 → Oper ℓ} (hf : Mom f e S S') {N k : ℝ}
    (hS : Tail Ss (squareHat K Rm T) (linearHat K Rm T) N k S S') :
    |∑' p, secondMoment K Rm T (f p) (e p)| ≤ (5 + 4 * k) * (G * N) := by
  obtain ⟨Ψ, hΨ⟩ := h.exists_psi
  choose Ψi hΨi using h.exists_psi_moment
  have hG : 0 ≤ G := by linarith [h.one_le]
  have ev (w : LocalSpace ℓ) (Φ : SourceSpace →L[ℝ] ℝ) {f' : ι → Oper ℓ} {X : Oper ℓ}
      (hX : HasSum f' X) : HasSum (fun p => Φ (f' p w)) (Φ (X w)) :=
    (Φ.comp (ContinuousLinearMap.apply ℝ SourceSpace w)).hasSum hX
  have h1 := ((ev (squareHat K Rm T) Ψ hf.sum).add (hasSum_sum (s := Finset.univ) fun i _ =>
    (ev (linearHat K Rm T i) Ψ (hf.mom i)).mul_left 2)).sub ((hasSum_sum (s := Finset.univ)
      fun i _ => ev (linearHat K Rm T i) (Ψi i) hf.sum).mul_left 2)
  have h2 := h1.congr_fun (g := fun p => secondMoment K Rm T (f p) (e p)) fun p => by
    simp only [secondMoment, ← hΨ, ← hΨi, map_add, map_sum, map_smul, smul_apply, smul_eq_mul,
      mul_assoc]
  have b0 : |Ψ (S (squareHat K Rm T))| ≤ G * N := by
    rw [hΨ]; exact (h.psi _).trans (by gcongr; exact hS.square)
  have b1 (i : Fin 2) : |Ψ (S' i (linearHat K Rm T i))| ≤ G * (k * N) := by
    rw [hΨ]; exact (h.psi _).trans (by gcongr; exact hS.moment i)
  have b2 (i : Fin 2) : |Ψi i (S (linearHat K Rm T i))| ≤ G * N := by
    rw [hΨi]; exact (h.psi_moment i _).trans (by gcongr; exact hS.linear i)
  rw [h2.tsum_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  have c0 := abs_le.1 b0
  have c1 := abs_le.1 (b1 0)
  have c2 := abs_le.1 (b1 1)
  have c3 := abs_le.1 (b2 0)
  have c4 := abs_le.1 (b2 1)
  have e1 : (5 + 4 * k) * (G * N) = 5 * (G * N) + 4 * (G * (k * N)) := by ring
  rw [e1, abs_le]
  constructor <;> linarith only [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]

/-- The sum over the positions of a bond, as an operator. -/
theorem mom_bond (h : Level G K ℓ Rm T) :
    Mom (fun t => Rm (-t)) (fun t => t) (∑' t, Rm (-t)) fun i =>
      ∑' t : Fin 2 → ℤ, (t i : ℝ) • Rm (-t) := by
  have h0 : Summable fun t : Fin 2 → ℤ => (1 + ‖t‖) * ‖Rm (-t)‖ := by
    refine (h.summable_weighted.comp_injective neg_injective).of_nonneg_of_le
      (fun _ => by positivity) fun t => ?_
    simp only [Function.comp_apply]
    gcongr
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have := abs_int_le' (-t) i
    rw [Int.norm_eq_abs]
    simpa using this
  have h1 : Summable fun t => ‖Rm (-t)‖ := h.summable_norm.comp_injective neg_injective
  refine ⟨h0, h1.of_norm.hasSum, fun i => (Summable.of_norm_bounded h0 fun t => ?_).hasSum⟩
  rw [norm_smul, Real.norm_eq_abs]
  gcongr
  linarith [abs_int_le_norm t i]

/-- The bounds `h1`, `h2` are `Flow.MeanSum.Stmt` (i), (iii). -/
theorem isSumBond (h : Level G K ℓ Rm T) {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ u, (∑' x, Rm x u).osc ≤ B * ‖u‖)
    (h2 : ∀ (u : SourceSpace) (i : Fin 2), u.IsOdd →
      (∑' x : Fin 2 → ℤ, (x i : ℝ) • Rm x u).osc ≤ B * ‖u‖)
    (hr : Refl Sd Ss) (hR : ∀ x, (Rm x).comp Ss = Sd.comp (Rm (-x))) :
    IsSumBond Sd Ss B (∑' t, Rm (-t)) fun i => ∑' t : Fin 2 → ℤ, (t i : ℝ) • Rm (-t) := by
  have hm := mom_bond h
  have e1 (u : SourceSpace) : (∑' t, Rm (-t)) u = ∑' x, Rm x u := by
    rw [tsum_apply_clm hm.sum.summable, ← (Equiv.neg (Fin 2 → ℤ)).tsum_eq]
    exact tsum_congr fun t => by simp
  refine ⟨hB, fun u => by rw [e1]; exact h1 u, fun u i hu => ?_, fun u => ?_⟩
  · have e2 : (∑' t : Fin 2 → ℤ, (t i : ℝ) • Rm (-t)) u =
        (-1 : ℝ) • ∑' x : Fin 2 → ℤ, (x i : ℝ) • Rm x u := by
      rw [tsum_apply_clm (f := fun t : Fin 2 → ℤ => (t i : ℝ) • Rm (-t)) (hm.mom i).summable,
        ← (Equiv.neg (Fin 2 → ℤ)).tsum_eq, neg_one_smul, ← tsum_neg]
      exact tsum_congr fun t => by simp
    rw [e2]
    refine (FlowBonds.osc_smul_le _ _).trans ?_
    rw [abs_neg, abs_one, one_mul]
    exact h2 u i (isOdd_of_neg hr hu)
  · have e3 := tsum_comp hm.sum.summable Ss
    have e4 := comp_tsum hm.sum.summable Sd
    have e5 : (∑' t, Rm (-t)).comp Ss = Sd.comp (∑' t, Rm (-t)) := by
      rw [e3, e4, ← (Equiv.neg (Fin 2 → ℤ)).tsum_eq]
      exact tsum_congr fun t => by simpa using hR t
    exact congrArg (fun X : SourceSpace →L[ℝ] LocalSpace ℓ => X u) e5

end

end PlanarDrift.FlowBlocks
