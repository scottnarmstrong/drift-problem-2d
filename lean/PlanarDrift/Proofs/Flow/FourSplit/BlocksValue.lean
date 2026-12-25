module

public import PlanarDrift.Proofs.Flow.Diffusivity.SquarePairs

/-! For `Flow.FourBlocks.Stmt`, §7.6: the sum over the positions for the pairing `AABB` as an
explicit expression in the operators `𝖬` of the pairs and the sums of the bond over all positions,
and the difference of two such expressions. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowSplit

open FlowDiff

variable {ℓ : ℕ}

/-- The sum of `longTerm` over the long bond. Here `M` is `𝖬`, `Mi` its first moments, `P` the sum
of the bond and `Pi` its first moments. -/
@[expose] noncomputable def longVal (Ψ : SourceSpace →L[ℝ] ℝ) (Ψi : Fin 2 → SourceSpace →L[ℝ] ℝ)
    (M : Oper ℓ) (Mi : Fin 2 → Oper ℓ) (P : SourceSpace → LocalSpace ℓ)
    (Pi : Fin 2 → SourceSpace → LocalSpace ℓ) (s : LocalSpace ℓ) (x : Fin 2 → LocalSpace ℓ) : ℝ :=
  Ψ (M (P (M s))) + ∑ i, (2 * Ψ (Mi i (P (M (x i)))) + 2 * Ψ (M (P (Mi i (x i)))) -
    2 * Ψ (M (Pi i (M (x i)))) - 2 * Ψi i (M (P (M (x i)))))

theorem tsum_longTerm_eq (Ψ : SourceSpace →L[ℝ] ℝ) (Ψi : Fin 2 → SourceSpace →L[ℝ] ℝ)
    {m : (Fin 2 → ℤ) → Oper ℓ} {s : LocalSpace ℓ} {x : Fin 2 → LocalSpace ℓ}
    {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} (h1 : ∀ u, Summable fun x => Rm x u)
    (h2 : ∀ i, Summable fun z : Fin 2 → ℤ => (z i : ℝ) • Rm z (momOp m 1 (x i))) :
    ∑' t, longTerm Ψ Ψi m Rm s x t = longVal Ψ Ψi (momOp m 1) (fun i => momOp m fun y => (y i : ℝ))
      (fun u => ∑' x, Rm x u) (fun i u => ∑' x : Fin 2 → ℤ, (x i : ℝ) • Rm x u) s x := by
  have key (Φ : SourceSpace →L[ℝ] ℝ) (S : Oper ℓ) {f : (Fin 2 → ℤ) → LocalSpace ℓ}
      (hf : Summable f) : HasSum (fun t => Φ (S (f (-t)))) (Φ (S (∑' x, f x))) :=
    (Equiv.neg (Fin 2 → ℤ)).hasSum_iff.2 ((Φ.comp S).hasSum hf.hasSum)
  have hd (i : Fin 2) : HasSum (fun t : Fin 2 → ℤ => (t i : ℝ) *
      Ψ (momOp m 1 (Rm (-t) (momOp m 1 (x i)))))
      (-Ψ (momOp m 1 (∑' z : Fin 2 → ℤ, (z i : ℝ) • Rm z (momOp m 1 (x i))))) := by
    refine (key Ψ (momOp m 1) (h2 i)).neg.congr_fun fun t => ?_
    simp only [map_smul, smul_eq_mul, Pi.neg_apply, Int.cast_neg]
    ring
  have e := (key Ψ (momOp m 1) (h1 (momOp m 1 s))).add (hasSum_sum (s := Finset.univ) fun i _ =>
    ((((key Ψ (momOp m fun y => (y i : ℝ)) (h1 (momOp m 1 (x i)))).mul_left 2).add
      ((key Ψ (momOp m 1) (h1 (momOp m (fun y => (y i : ℝ)) (x i)))).mul_left 2)).add
        ((hd i).mul_left 2)).sub ((key (Ψi i) (momOp m 1) (h1 (momOp m 1 (x i)))).mul_left 2))
  refine Eq.trans e.tsum_eq ?_
  unfold longVal
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- One of the terms of `longVal` at two lengths. `P` and `P'` need not be linear. -/
theorem abs_term_sub_le {Φ Φ' : SourceSpace →L[ℝ] ℝ} {S S' T T' : Oper ℓ} {w w' : LocalSpace ℓ}
    {p p' q : LocalSpace ℓ} {G N G' δ : ℝ} (hG : 0 ≤ G) (hN : 0 ≤ N) (hG' : 0 ≤ G') (hδ : 0 ≤ δ)
    (f1 : ∀ u, |Φ u| ≤ G * ‖u‖) (f2 : ∀ u, |Φ' u - Φ u| ≤ G * δ * ‖u‖)
    (s1 : OscBd S N) (s1' : OscBd S' N) (s2 : OscBd (S' - S) (N * δ))
    (t1 : OscBd T N) (t1' : OscBd T' N) (t2 : OscBd (T' - T) (N * δ))
    (w1' : w'.osc ≤ G) (w2 : (w' - w).osc ≤ G * δ)
    (p1 : p'.osc ≤ G' * ‖T' w'‖) (p2 : (p' - q).osc ≤ G' * δ * ‖T' w'‖)
    (p3 : (q - p).osc ≤ G' * ‖T' w' - T w‖) :
    |Φ' (S' p') - Φ (S p)| ≤ 5 * (G * (N * (G' * (N * G)))) * δ := by
  have v1 : ‖T' w'‖ ≤ N * G := t1'.apply hN w1'
  have v2 : ‖T' w' - T w‖ ≤ 2 * (N * G * δ) := by
    have e : T' w' - T w = (T' - T) w' + T (w' - w) := by
      rw [_root_.sub_apply, map_sub]; abel
    rw [e]
    have a1 := t2.apply (by positivity) w1'
    have a2 := t1.apply hN w2
    refine (norm_add_le _ _).trans ?_
    linarith
  have c1 : p'.osc ≤ G' * (N * G) := p1.trans (by gcongr)
  have c2 : (p' - q).osc ≤ G' * δ * (N * G) := p2.trans (by gcongr)
  have c3 : (q - p).osc ≤ G' * (2 * (N * G * δ)) := p3.trans (by gcongr)
  have e : Φ' (S' p') - Φ (S p) = (Φ' (S' p') - Φ (S' p')) + Φ ((S' - S) p') +
      Φ (S (p' - q)) + Φ (S (q - p)) := by
    simp only [_root_.sub_apply, map_sub]
    ring
  have b1 : |Φ' (S' p') - Φ (S' p')| ≤ G * δ * (N * (G' * (N * G))) :=
    (f2 _).trans (by gcongr; exact s1'.apply hN c1)
  have b2 : |Φ ((S' - S) p')| ≤ G * (N * δ * (G' * (N * G))) :=
    (f1 _).trans (by gcongr; exact s2.apply (by positivity) c1)
  have b3 : |Φ (S (p' - q))| ≤ G * (N * (G' * δ * (N * G))) :=
    (f1 _).trans (by gcongr; exact s1.apply hN c2)
  have b4 : |Φ (S (q - p))| ≤ G * (N * (G' * (2 * (N * G * δ)))) :=
    (f1 _).trans (by gcongr; exact s1.apply hN c3)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)) b4).trans (le_of_eq ?_))
  ring

/-- The difference of `longVal` between two lengths. -/
theorem abs_longVal_sub_le {Ψ Ψ' : SourceSpace →L[ℝ] ℝ} {Ψi Ψi' : Fin 2 → SourceSpace →L[ℝ] ℝ}
    {M M' : Oper ℓ} {Mi Mi' : Fin 2 → Oper ℓ} {P P' : SourceSpace → LocalSpace ℓ}
    {Pi Pi' : Fin 2 → SourceSpace → LocalSpace ℓ} {s s' : LocalSpace ℓ}
    {x x' : Fin 2 → LocalSpace ℓ} {G N G' δ : ℝ} (hG : 0 ≤ G) (hN : 0 ≤ N) (hG' : 0 ≤ G')
    (hδ : 0 ≤ δ) (f1 : ∀ u, |Ψ u| ≤ G * ‖u‖) (f2 : ∀ u, |Ψ' u - Ψ u| ≤ G * δ * ‖u‖)
    (g1 : ∀ i u, |Ψi i u| ≤ G * ‖u‖) (g2 : ∀ i u, |Ψi' i u - Ψi i u| ≤ G * δ * ‖u‖)
    (m1 : OscBd M N) (m1' : OscBd M' N) (m2 : OscBd (M' - M) (N * δ))
    (n1 : ∀ i, OscBd (Mi i) N) (n1' : ∀ i, OscBd (Mi' i) N)
    (n2 : ∀ i, OscBd (Mi' i - Mi i) (N * δ))
    (s1' : s'.osc ≤ G) (s2 : (s' - s).osc ≤ G * δ)
    (x1' : ∀ i, (x' i).osc ≤ G) (x2 : ∀ i, (x' i - x i).osc ≤ G * δ)
    (p1 : ∀ u, (P' u).osc ≤ G' * ‖u‖) (p2 : ∀ u, (P' u - P u).osc ≤ G' * δ * ‖u‖)
    (p3 : ∀ u v, (P u - P v).osc ≤ G' * ‖u - v‖)
    (q1 : ∀ i u, u.IsOdd → (Pi' i u).osc ≤ G' * ‖u‖)
    (q2 : ∀ i u, u.IsOdd → (Pi' i u - Pi i u).osc ≤ G' * δ * ‖u‖)
    (q3 : ∀ i u v, u.IsOdd → v.IsOdd → (Pi i u - Pi i v).osc ≤ G' * ‖u - v‖)
    (o1 : ∀ i, (M (x i)).IsOdd) (o1' : ∀ i, (M' (x' i)).IsOdd) :
    |longVal Ψ' Ψi' M' Mi' P' Pi' s' x' - longVal Ψ Ψi M Mi P Pi s x| ≤
      85 * (G * (N * (G' * (N * G)))) * δ := by
  have r0 := abs_term_sub_le hG hN hG' hδ f1 f2 m1 m1' m2 m1 m1' m2 s1' s2 (p1 _) (p2 _) (p3 _ _)
  have a (i : Fin 2) := abs_term_sub_le hG hN hG' hδ f1 f2 (n1 i) (n1' i) (n2 i) m1 m1' m2 (x1' i)
    (x2 i) (p1 _) (p2 _) (p3 _ _)
  have b (i : Fin 2) := abs_term_sub_le hG hN hG' hδ f1 f2 m1 m1' m2 (n1 i) (n1' i) (n2 i) (x1' i)
    (x2 i) (p1 _) (p2 _) (p3 _ _)
  have d (i : Fin 2) := abs_term_sub_le hG hN hG' hδ f1 f2 m1 m1' m2 m1 m1' m2 (x1' i)
    (x2 i) (q1 i _ (o1' i)) (q2 i _ (o1' i)) (q3 i _ _ (o1' i) (o1 i))
  have e (i : Fin 2) := abs_term_sub_le hG hN hG' hδ (g1 i) (g2 i) m1 m1' m2 m1 m1' m2 (x1' i)
    (x2 i) (p1 _) (p2 _) (p3 _ _)
  simp only [longVal, Fin.sum_univ_two]
  generalize G * (N * (G' * (N * G))) = X at *
  have r0 := abs_le.1 r0
  have a0 := abs_le.1 (a 0)
  have a1 := abs_le.1 (a 1)
  have b0 := abs_le.1 (b 0)
  have b1 := abs_le.1 (b 1)
  have d0 := abs_le.1 (d 0)
  have d1 := abs_le.1 (d 1)
  have e0 := abs_le.1 (e 0)
  have e1 := abs_le.1 (e 1)
  rw [abs_le]
  constructor <;> linarith only [a0.1, a0.2, a1.1, a1.2, b0.1, b0.2, b1.1, b1.2, d0.1, d0.2, d1.1,
    d1.2, e0.1, e0.2, e1.1, e1.2, r0.1, r0.2]

/-! ### The operators of the pairs at two lengths -/

section

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {A : ℝ} {D : Drift → Oper ℓ}
  {G ε K K' : ℝ} {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

theorem oscBd_pairOp_sub (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Levels G ε K K' ℓ Rm Rm' T)
    (y : Fin 2 → ℤ) :
    OscBd (pairOp μ D Rm' y - pairOp μ D Rm y) (3 * G ^ 2 * (2 * A) ^ 2 * (K ^ 2)⁻¹) := by
  have hG := h.fst.one_le
  have hA := hc.two_nonneg
  have hδ : 0 ≤ (K ^ 2)⁻¹ := by positivity
  by_cases hy : ‖y‖ ≤ ℓ
  · have e : pairOp μ D Rm' y - pairOp μ D Rm y =
        ∫ b, ((centredAt μ D b 0).comp (Rm' (-y) - Rm (-y))).comp (centredAt μ D b y) ∂μ := by
      rw [pairOp, pairOp, ← integral_sub (hc.integrable_pair _ _ _) (hc.integrable_pair _ _ _)]
      refine integral_congr_ae (.of_forall fun b => ?_)
      simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    rw [e]
    refine (OscBd.integral (N := 2 * A * (3 * G ^ 2 * (K ^ 2)⁻¹) * (2 * A)) (by positivity)
      (hc.measurable_pair _ _ _) fun b => ?_).mono (le_of_eq (by ring))
    refine (hc.bound b 0).comp hA (by positivity) (fun u => ?_) (hc.bound b y)
    refine (h.bond _ u).trans ?_
    have h1 := norm_lattice_le (-y)
    rw [norm_neg] at h1
    have h2 : 1 + ‖latticePoint (-y)‖ ≤ 3 * G := by linarith [h.fst.side]
    calc _ ≤ G * (K ^ 2)⁻¹ * (3 * G) * ‖u‖ := by gcongr
      _ = _ := by ring
  · rw [pairOp_eq_zero hc hy, pairOp_eq_zero hc hy, sub_zero]
    intro f
    have := FlowBonds.osc_nonneg f
    simp only [_root_.zero_apply, norm_zero]
    positivity

theorem oscBd_momOp_sub (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Levels G ε K K' ℓ Rm Rm' T)
    {a : (Fin 2 → ℤ) → ℝ} (ha : ∀ y ∈ box ℓ, |a y| ≤ ℓ) :
    OscBd (momOp (pairOp μ D Rm') a - momOp (pairOp μ D Rm) a)
      (27 * G ^ 5 * (2 * A) ^ 2 * (K ^ 2)⁻¹) := by
  have hG := h.fst.one_le
  have hA := hc.two_nonneg
  have e : momOp (pairOp μ D Rm') a - momOp (pairOp μ D Rm) a =
      momOp (fun y => pairOp μ D Rm' y - pairOp μ D Rm y) a := by
    simp only [momOp, smul_sub, Finset.sum_sub_distrib]
  rw [e]
  refine (oscBd_momOp (by exact_mod_cast h.fst.one_le_side) (by positivity)
    (oscBd_pairOp_sub hc h) ha).mono ?_
  calc _ ≤ 9 * G ^ 3 * (3 * G ^ 2 * (2 * A) ^ 2 * (K ^ 2)⁻¹) := by gcongr; exact h.fst.side
    _ = _ := by ring

theorem oscBd_momOp_pair (hc : Cor μ ℓ A D) {T : Oper ℓ} (h : Level G K ℓ Rm T)
    {a : (Fin 2 → ℤ) → ℝ} (ha : ∀ y ∈ box ℓ, |a y| ≤ ℓ) :
    OscBd (momOp (pairOp μ D Rm) a) (27 * G ^ 5 * (2 * A) ^ 2) := by
  have hG := h.one_le
  have hA := hc.two_nonneg
  refine (oscBd_momOp (by exact_mod_cast h.one_le_side) (by positivity) (oscBd_pairOp hc h)
    ha).mono ?_
  calc _ ≤ 9 * G ^ 3 * (G * (2 * A) ^ 2) := by gcongr; exact h.side
    _ = 9 * (G ^ 4 * (2 * A) ^ 2) := by ring
    _ ≤ 27 * (G ^ 5 * (2 * A) ^ 2) := by
      gcongr
      · norm_num
      · norm_num
    _ = _ := by ring

end

end PlanarDrift.FlowSplit
