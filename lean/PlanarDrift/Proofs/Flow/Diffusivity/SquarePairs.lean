module

public import PlanarDrift.Proofs.Flow.Diffusivity.Paired
public import PlanarDrift.Proofs.Flow.Diffusivity.Near

/-! For `Flow.FourSecond.Stmt`: the pairing `AABB`, §7.6. The expectation is a product of two
operators of pairs, and the sum over the long bond between them is bounded, because the first
operator vanishes on constants and the sources `𝖬 x̂_i` are odd. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowDiff

/-- The points of `AABB`: the long bond, and the two short ones. -/
@[expose] def aabbE : (Fin 3 → Fin 2 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) where
  toFun p := (p 1 - p 0, p 0, p 2 - p 1)
  invFun q := ![q.2.1, q.1 + q.2.1, q.1 + q.2.1 + q.2.2]
  left_inv p := by funext j; fin_cases j <;> simp
  right_inv q := by ext <;> simp

/-- The points at a distance of at most `ℓ` from `0`. -/
@[expose] def box (ℓ : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(ℓ : ℤ)) ℓ

theorem mem_box {ℓ : ℕ} {y : Fin 2 → ℤ} : y ∈ box ℓ ↔ ‖y‖ ≤ ℓ := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg ℓ), box, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, ← abs_le, Int.norm_eq_abs]
  exact_mod_cast Iff.rfl

theorem card_box (ℓ : ℕ) : (box ℓ).card = (2 * ℓ + 1) ^ 2 := by
  rw [box, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- A moment `∑_y a(y) 𝔼[𝖣'_0 𝖱̄(-y) 𝖣'_y]`; `a = 1` gives `𝖬` of §7.6. -/
@[expose] noncomputable def momOp {ℓ : ℕ} (m : (Fin 2 → ℤ) → Oper ℓ) (a : (Fin 2 → ℤ) → ℝ) :
    Oper ℓ := ∑ y ∈ box ℓ, a y • m y

section algebra

variable {ℓ : ℕ}

theorem oscBd_momOp {m : (Fin 2 → ℤ) → Oper ℓ} {a : (Fin 2 → ℤ) → ℝ} {N : ℝ} (hℓ : 1 ≤ ℓ)
    (hN : 0 ≤ N) (hm : ∀ y, OscBd (m y) N) (ha : ∀ y ∈ box ℓ, |a y| ≤ ℓ) :
    OscBd (momOp m a) (9 * (ℓ : ℝ) ^ 3 * N) := by
  refine (OscBd.sum (box ℓ) (N := fun _ => ℓ * N) fun y hy =>
    ((hm y).smul (a y)).mono (by gcongr; exact ha y hy)).mono ?_
  rw [Finset.sum_const, card_box, nsmul_eq_mul]
  push_cast
  have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  calc _ ≤ (2 * (ℓ : ℝ) + ℓ) ^ 2 * (ℓ * N) := by gcongr
    _ = _ := by ring

theorem momOp_apply (Φ : SourceSpace →L[ℝ] ℝ) (β : SourceSpace →L[ℝ] LocalSpace ℓ)
    (m : (Fin 2 → ℤ) → Oper ℓ) (a b : (Fin 2 → ℤ) → ℝ) (h : LocalSpace ℓ) :
    Φ (momOp m a (β (momOp m b h))) =
      ∑ q ∈ box ℓ ×ˢ box ℓ, a q.1 * b q.2 * Φ (m q.1 (β (m q.2 h))) := by
  simp only [momOp, _root_.sum_apply, smul_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum,
    Finset.sum_product]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => by ring

/-- The sum over the positions of the short bonds, for one long bond `t`. -/
theorem sum_short (Ψ : SourceSpace →L[ℝ] ℝ) (Ψi : Fin 2 → SourceSpace →L[ℝ] ℝ)
    (β : SourceSpace →L[ℝ] LocalSpace ℓ) (m : (Fin 2 → ℤ) → Oper ℓ) (s : LocalSpace ℓ)
    (x : Fin 2 → LocalSpace ℓ) (t : Fin 2 → ℤ) :
    ∑ q ∈ box ℓ ×ˢ box ℓ, (Ψ (m q.1 (β (m q.2 (s + ∑ i, (2 * ((t + q.1 + q.2) i : ℝ)) • x i)))) -
        2 * ∑ i, Ψi i (m q.1 (β (m q.2 (x i))))) =
      Ψ (momOp m 1 (β (momOp m 1 s))) +
        ∑ i, (2 * Ψ (momOp m (fun y => (y i : ℝ)) (β (momOp m 1 (x i)))) +
          2 * Ψ (momOp m 1 (β (momOp m (fun y => (y i : ℝ)) (x i)))) +
          2 * ((t i : ℝ) * Ψ (momOp m 1 (β (momOp m 1 (x i))))) -
          2 * Ψi i (momOp m 1 (β (momOp m 1 (x i))))) := by
  simp only [momOp_apply, Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Int.cast_add, Pi.one_apply]
  ring

/-- `𝖬` commutes with the reflection. -/
theorem momOp_refl {Sd : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {Ss : SourceSpace →L[ℝ] SourceSpace}
    {m : (Fin 2 → ℤ) → Oper ℓ} (h : ∀ y, (m y).comp Sd = Ss.comp (m (-y))) (w : LocalSpace ℓ) :
    momOp m 1 (Sd w) = Ss (momOp m 1 w) := by
  have h1 (y : Fin 2 → ℤ) : m y (Sd w) = Ss (m (-y) w) :=
    congrArg (fun S : Oper ℓ => S w) (h y)
  simp only [momOp, _root_.sum_apply, smul_apply, map_sum, map_smul, h1, Pi.one_apply]
  refine Finset.sum_equiv (Equiv.neg _) (fun y => ?_) fun y _ => rfl
  rw [Equiv.neg_apply, mem_box, mem_box, norm_neg]

end algebra

/-! ### The sum over the long bond -/

section

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}
  {G G' K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

theorem hasSum_long {Φ : SourceSpace →L[ℝ] ℝ} {S : Oper ℓ} {N P : ℝ} (hG : 0 ≤ G) (hN : 0 ≤ N)
    (hΦ : ∀ u, |Φ u| ≤ G * ‖u‖) (hS : OscBd S N) {f : (Fin 2 → ℤ) → LocalSpace ℓ}
    (hf : Summable f) (hP : (∑' x, f x).osc ≤ P) :
    ∃ s, HasSum (fun t => Φ (S (f (-t)))) s ∧ |s| ≤ G * (N * P) := by
  refine ⟨Φ (S (∑' x, f x)), ?_, (hΦ _).trans (by gcongr; exact hS.apply hN hP)⟩
  have h1 := (Φ.comp S).hasSum hf.hasSum
  exact (Equiv.neg (Fin 2 → ℤ)).hasSum_iff.2 h1

/-- The expression of `sum_short` for one long bond. -/
@[expose] noncomputable def longTerm (Ψ : SourceSpace →L[ℝ] ℝ) (Ψi : Fin 2 → SourceSpace →L[ℝ] ℝ)
    (m : (Fin 2 → ℤ) → Oper ℓ) (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (s : LocalSpace ℓ) (x : Fin 2 → LocalSpace ℓ) (t : Fin 2 → ℤ) : ℝ :=
  Ψ (momOp m 1 (Rm (-t) (momOp m 1 s))) +
    ∑ i, (2 * Ψ (momOp m (fun y => (y i : ℝ)) (Rm (-t) (momOp m 1 (x i)))) +
      2 * Ψ (momOp m 1 (Rm (-t) (momOp m (fun y => (y i : ℝ)) (x i)))) +
      2 * ((t i : ℝ) * Ψ (momOp m 1 (Rm (-t) (momOp m 1 (x i))))) -
      2 * Ψi i (momOp m 1 (Rm (-t) (momOp m 1 (x i)))))

theorem tsum_longTerm_le {Ψ : SourceSpace →L[ℝ] ℝ} {Ψi : Fin 2 → SourceSpace →L[ℝ] ℝ}
    {m : (Fin 2 → ℤ) → Oper ℓ} {s : LocalSpace ℓ} {x : Fin 2 → LocalSpace ℓ} {P : ℝ}
    (hG0 : 0 ≤ G) (hG' : 0 ≤ G') (hP0 : 0 ≤ P) (hΨ : ∀ u, |Ψ u| ≤ G * ‖u‖)
    (hΨi : ∀ i u, |Ψi i u| ≤ G * ‖u‖) (hM1 : OscBd (momOp m 1) P)
    (hMi : ∀ i : Fin 2, OscBd (momOp m fun y => (y i : ℝ)) P) (hs : s.osc ≤ G)
    (hx : ∀ i, (x i).osc ≤ G)
    (h1 : ∀ u, Summable (fun x => Rm x u) ∧ (∑' x, Rm x u).osc ≤ G' * ‖u‖)
    (h2 : ∀ (u : SourceSpace) (i : Fin 2), u.IsOdd → Summable (fun x : Fin 2 → ℤ =>
      (x i : ℝ) • Rm x u) ∧ (∑' x : Fin 2 → ℤ, (x i : ℝ) • Rm x u).osc ≤ G' * ‖u‖)
    (hodd : ∀ i, (momOp m 1 (x i)).IsOdd) :
    |∑' t, longTerm Ψ Ψi m Rm s x t| ≤ 17 * (G * (P * (G' * (P * G)))) := by
  have key {Φ : SourceSpace →L[ℝ] ℝ} {S S' : Oper ℓ} {w : LocalSpace ℓ}
      (hΦ : ∀ u, |Φ u| ≤ G * ‖u‖) (hS : OscBd S P) (hS' : OscBd S' P) (hw : w.osc ≤ G) :
      ∃ r, HasSum (fun t => Φ (S (Rm (-t) (S' w)))) r ∧ |r| ≤ G * (P * (G' * (P * G))) := by
    have k1 : (∑' x, Rm x (S' w)).osc ≤ G' * (P * G) :=
      (h1 (S' w)).2.trans (mul_le_mul_of_nonneg_left (hS'.apply hP0 hw) hG')
    exact hasSum_long (f := fun x => Rm x (S' w)) hG0 hP0 hΦ hS (h1 (S' w)).1 k1
  obtain ⟨r, hr, br⟩ := key hΨ hM1 hM1 hs
  choose a ha ba using fun i => key hΨ (hMi i) hM1 (hx i)
  choose b hb bb using fun i => key hΨ hM1 (hMi i) (hx i)
  choose e he be using fun i => key (hΨi i) hM1 hM1 (hx i)
  have key2 (i : Fin 2) : ∃ r, HasSum (fun t : Fin 2 → ℤ => (t i : ℝ) *
      Ψ (momOp m 1 (Rm (-t) (momOp m 1 (x i))))) r ∧ |r| ≤ G * (P * (G' * (P * G))) := by
    obtain ⟨c1, c2⟩ := h2 _ i (hodd i)
    obtain ⟨r, hr, br⟩ := hasSum_long (f := fun z => (z i : ℝ) • Rm z (momOp m 1 (x i)))
      hG0 hP0 hΨ hM1 c1 (c2.trans (mul_le_mul_of_nonneg_left (hM1.apply hP0 (hx i)) hG'))
    refine ⟨-r, ?_, by rwa [abs_neg]⟩
    refine hr.neg.congr_fun fun t => ?_
    simp only [map_smul, smul_eq_mul, Pi.neg_apply, Int.cast_neg]
    ring
  choose d hd bd using key2
  have e3 := hr.add (hasSum_sum (s := Finset.univ) fun i _ =>
    ((((ha i).mul_left 2).add ((hb i).mul_left 2)).add ((hd i).mul_left 2)).sub
      ((he i).mul_left 2))
  have e4 : ∑' t, longTerm Ψ Ψi m Rm s x t =
      r + ∑ i, (2 * a i + 2 * b i + 2 * d i - 2 * e i) := e3.tsum_eq
  rw [e4, Fin.sum_univ_two]
  generalize G * (P * (G' * (P * G))) = X at *
  have a0 := abs_le.1 (ba 0)
  have a1 := abs_le.1 (ba 1)
  have b0 := abs_le.1 (bb 0)
  have b1 := abs_le.1 (bb 1)
  have d0 := abs_le.1 (bd 0)
  have d1 := abs_le.1 (bd 1)
  have e0 := abs_le.1 (be 0)
  have e1 := abs_le.1 (be 1)
  have r0 := abs_le.1 br
  rw [abs_le]
  constructor <;> linarith only [a0.1, a0.2, a1.1, a1.2, b0.1, b0.2, b1.1, b1.2, d0.1, d0.2, d1.1,
    d1.2, e0.1, e0.2, e1.1, e1.2, r0.1, r0.2]

/-- The sum over the positions is the sum over the long bond. -/
theorem tsum_aabb (hc : Cor μ ℓ A D) {T : Oper ℓ} {Ψ : SourceSpace →L[ℝ] ℝ}
    {Ψi : Fin 2 → SourceSpace →L[ℝ] ℝ} (hΨ : ∀ u, Ψ u = meanFunctional K Rm u)
    (hΨi : ∀ i u, Ψi i u = momentFunctional K Rm i u)
    (hs : Summable fun p : Fin 3 → Fin 2 → ℤ => secondMoment K Rm T
      (meanPaired μ D Rm ![false, false, true, true] p) (p 2)) :
    ∑' p : Fin 3 → Fin 2 → ℤ, secondMoment K Rm T
      (meanPaired μ D Rm ![false, false, true, true] p) (p 2) =
        ∑' t, longTerm Ψ Ψi (pairOp μ D Rm) Rm (squareHat K Rm T) (linearHat K Rm T) t := by
  have h0 {y : Fin 2 → ℤ} (hy : y ∉ box ℓ) : pairOp μ D Rm y = 0 :=
    pairOp_eq_zero hc fun h => hy (mem_box.2 h)
  have e1 (p : Fin 3 → Fin 2 → ℤ) : secondMoment K Rm T
      (meanPaired μ D Rm ![false, false, true, true] p) (p 2) =
      Ψ (pairOp μ D Rm (p 0) (Rm (p 0 - p 1) (pairOp μ D Rm (p 2 - p 1) (squareHat K Rm T +
        ∑ i, (2 * (p 2 i : ℝ)) • linearHat K Rm T i)))) -
      2 * ∑ i, Ψi i (pairOp μ D Rm (p 0) (Rm (p 0 - p 1) (pairOp μ D Rm (p 2 - p 1)
        (linearHat K Rm T i)))) := by
    rw [meanPaired_aabb hc]
    simp only [secondMoment, hΨ, hΨi, ContinuousLinearMap.comp_apply]
  simp only [e1] at hs ⊢
  generalize pairOp μ D Rm = m at h0 hs ⊢
  generalize squareHat K Rm T = s at hs ⊢
  generalize linearHat K Rm T = x at hs ⊢
  set f : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ := fun q =>
    Ψ (m q.2.1 (Rm (-q.1) (m q.2.2 (s + ∑ i, (2 * ((q.1 + q.2.1 + q.2.2) i : ℝ)) • x i)))) -
      2 * ∑ i, Ψi i (m q.2.1 (Rm (-q.1) (m q.2.2 (x i)))) with hf
  have e2 (p : Fin 3 → Fin 2 → ℤ) :
      Ψ (m (p 0) (Rm (p 0 - p 1) (m (p 2 - p 1) (s + ∑ i, (2 * (p 2 i : ℝ)) • x i)))) -
        2 * ∑ i, Ψi i (m (p 0) (Rm (p 0 - p 1) (m (p 2 - p 1) (x i)))) = f (aabbE p) := by
    have h3 : p 1 - p 0 + p 0 + (p 2 - p 1) = p 2 := by abel
    simp only [hf, aabbE, Equiv.coe_fn_mk, h3, neg_sub]
  simp only [e2] at hs ⊢
  have hs' : Summable f := aabbE.summable_iff.1 hs
  rw [aabbE.tsum_eq f, hs'.tsum_prod]
  refine tsum_congr fun t => ?_
  refine (tsum_eq_sum (s := box ℓ ×ˢ box ℓ) fun q hq => ?_).trans
    (sum_short Ψ Ψi (Rm (-t)) m s x t)
  rw [Finset.mem_product, not_and_or] at hq
  simp only [hf]
  rcases hq with hq | hq <;> simp [h0 hq]

/-- §7.6: the pairing `AABB`. The bounds `h1`, `h2` are `Flow.MeanSum.Stmt` (i), (iii). -/
theorem aabb_le (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T) (hG' : 0 ≤ G')
    (hs : Summable fun p : Fin 3 → Fin 2 → ℤ => secondMoment K Rm T
      (meanPaired μ D Rm ![false, false, true, true] p) (p 2))
    (h1 : ∀ u, Summable (fun x => Rm x u) ∧ (∑' x, Rm x u).osc ≤ G' * ‖u‖)
    (h2 : ∀ (u : SourceSpace) (i : Fin 2), u.IsOdd → Summable (fun x : Fin 2 → ℤ =>
      (x i : ℝ) • Rm x u) ∧ (∑' x : Fin 2 → ℤ, (x i : ℝ) • Rm x u).osc ≤ G' * ‖u‖)
    (hodd : ∀ i, (momOp (pairOp μ D Rm) 1 (linearHat K Rm T i)).IsOdd) :
    |∑' p : Fin 3 → Fin 2 → ℤ, secondMoment K Rm T
      (meanPaired μ D Rm ![false, false, true, true] p) (p 2)| ≤
        1377 * G' * G ^ 10 * (2 * A) ^ 4 := by
  obtain ⟨Ψ, hΨ⟩ := h.exists_psi
  choose Ψi hΨi using h.exists_psi_moment
  have hG := h.one_le
  have hG0 : 0 ≤ G := by linarith
  have hA := hc.two_nonneg
  have hℓ1 := h.one_le_side
  have hP0 : 0 ≤ 9 * G ^ 4 * (2 * A) ^ 2 := by positivity
  have hM (a : (Fin 2 → ℤ) → ℝ) (ha : ∀ y ∈ box ℓ, |a y| ≤ ℓ) :
      OscBd (momOp (pairOp μ D Rm) a) (9 * G ^ 4 * (2 * A) ^ 2) := by
    refine (oscBd_momOp (by exact_mod_cast hℓ1) (by positivity) (oscBd_pairOp hc h) ha).mono ?_
    calc _ ≤ 9 * G ^ 3 * (G * (2 * A) ^ 2) := by gcongr; exact h.side
      _ = _ := by ring
  rw [tsum_aabb hc hΨ hΨi hs]
  refine (tsum_longTerm_le hG0 hG' hP0 (fun u => ?_) (fun i u => ?_)
    (hM 1 fun y _ => by simpa using hℓ1) (fun i => hM _ fun y hy => ?_) h.square h.linear
    h1 h2 hodd).trans (le_of_eq (by ring))
  · rw [hΨ]; exact h.psi u
  · rw [hΨi]; exact h.psi_moment i u
  · have := (norm_le_pi_norm y i).trans (mem_box.1 hy)
    rwa [Int.norm_eq_abs] at this

end

end PlanarDrift.FlowDiff
