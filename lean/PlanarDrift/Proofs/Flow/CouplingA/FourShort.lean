module

public import PlanarDrift.Proofs.Flow.CouplingA.Short

/-! `Flow.FourShort.Stmt`, Step 3 of Proposition 7.10 (§7.5, §7.6): the pairings in which
two neighbours in a chain have the same letter. The sum of the long bond over all positions is
bounded, up to constants, uniformly in `K` (`Flow.MeanSum.Stmt` (i)), and `𝖬` vanishes on
constants. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open PlanarDrift.FlowBonds (osc_le osc_le_norm)

namespace PlanarDrift.FlowCoup

variable {ℓ : ℕ} {A : ℝ} {D : Drift → Op ℓ} {μ : Measure Drift}

/-! ### The sums over the positions -/

section sums

variable [IsProbabilityMeasure μ] {Ψ : SourceSpace →L[ℝ] ℝ} {R : Bond ℓ} {x : LocalSpace ℓ}
  {t : Finset (Fin 2 → ℤ)} {S : SourceSpace →L[ℝ] LocalSpace ℓ}
  {κ : ℝ} {P : Type*}

omit [IsProbabilityMeasure μ] in
theorem sumOp_apply (u : LocalSpace ℓ) : sumOp μ D t R u = ∑ y ∈ t, pairOp μ D R y u := by
  rw [sumOp, sum_apply]

/-- The sum if the operator of the pair acts on the datum. -/
theorem tsum_datum (hc : IsCor μ ℓ A D) (ht : ∀ y ∉ t, pairOp μ D R y = 0)
    (hs : ∀ u, Summable fun x => R x u)
    (hS : ∀ u, S u = ∑' x, R x u - (κ * Ψ u) • LocalSpace.one ℓ)
    (e : P ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)) {F : P → ℝ} (hF : Summable F)
    (h : ∀ p, F p = twoE μ D Ψ x Ψ (R (e p).2.1 (pairOp μ D R (e p).2.2 x)) 0 (e p).1) :
    ∑' p, F p = ∑' w, twoE μ D Ψ x Ψ (S (sumOp μ D t R x)) 0 w := by
  have h1 : Summable fun q => F (e.symm q) := e.symm.summable_iff.2 hF
  rw [← e.symm.tsum_eq F, h1.tsum_prod]
  refine tsum_congr fun w => ?_
  have h2 := h1.prod_factor w
  rw [h2.tsum_prod]
  obtain ⟨B, hB⟩ := exists_twoE_datum hc Ψ x Ψ w
  have h3 : B (LocalSpace.one ℓ) = 0 := by
    rw [← hB, twoE]
    simp [(hc.bound _ _).2]
  have h4 (v : Fin 2 → ℤ) : ∑' y, F (e.symm (w, v, y)) = B (R v (sumOp μ D t R x)) := by
    rw [tsum_eq_sum (s := t)]
    · rw [sumOp_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [h, Equiv.apply_symm_apply, hB]
    · intro y hy
      rw [h, Equiv.apply_symm_apply, hB, ht y hy]
      simp
  simp only [h4]
  rw [hB, hS, map_sub, map_smul, h3, smul_zero, sub_zero, B.map_tsum (hs _)]

/-- The sum if the operator of the pair acts below the functional. -/
theorem tsum_functional (hc : IsCor μ ℓ A D) (ht : ∀ y ∉ t, pairOp μ D R y = 0)
    (h1' : sumOp μ D t R (LocalSpace.one ℓ) = 0) (hs : ∀ u, Summable fun x => R x u)
    (hS : ∀ u, S u = ∑' x, R x u - (κ * Ψ u) • LocalSpace.one ℓ)
    (e : P ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)) {F : P → ℝ} (hF : Summable F)
    (h : ∀ p, F p = twoE μ D Ψ x ((Ψ.comp (pairOp μ D R (e p).2.2)).comp (R (e p).2.1)) x 0
      (e p).1) :
    ∑' p, F p = ∑' w, twoE μ D Ψ x ((Ψ.comp (sumOp μ D t R)).comp S) x 0 w := by
  have h1 : Summable fun q => F (e.symm q) := e.symm.summable_iff.2 hF
  rw [← e.symm.tsum_eq F, h1.tsum_prod]
  refine tsum_congr fun w => ?_
  have h2 := h1.prod_factor w
  rw [h2.tsum_prod]
  obtain ⟨v, hv⟩ := exists_twoE_source hc Ψ x x w
  have h4 (y' : Fin 2 → ℤ) : ∑' y, F (e.symm (w, y', y)) =
      (Ψ.comp (sumOp μ D t R)) (R y' v) := by
    rw [tsum_eq_sum (s := t)]
    · rw [ContinuousLinearMap.comp_apply, sumOp_apply, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [h, Equiv.apply_symm_apply, hv]
      rfl
    · intro y hy
      rw [h, Equiv.apply_symm_apply, hv, ht y hy]
      simp
  simp only [h4]
  have h5 : (Ψ.comp (sumOp μ D t R)) (LocalSpace.one ℓ) = 0 := by simp [h1']
  rw [hv, ← ContinuousLinearMap.map_tsum _ (hs v),
    ContinuousLinearMap.comp_apply (Ψ.comp (sumOp μ D t R)) S, hS, map_sub, map_smul, h5]
  simp

end sums

/-! ### The positions -/

/-- `A|ABB`. -/
def e₁ : Pos 0 2 ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) where
  toFun p := (p.2 0, p.2 0 - p.2 1, p.2 1 - p.2 2)
  invFun q := (fun i => i.elim0, ![q.1, q.1 - q.2.1, q.1 - q.2.1 - q.2.2])
  left_inv p := by
    refine Prod.ext (funext fun i => i.elim0) (funext fun i => ?_)
    fin_cases i <;> simp
  right_inv q := by simp

/-- `A|BBA`. -/
def e₂ : Pos 0 2 ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) where
  toFun p := (p.2 2, p.2 1 - p.2 2, p.2 0 - p.2 1)
  invFun q := (fun i => i.elim0, ![q.2.2 + (q.2.1 + q.1), q.2.1 + q.1, q.1])
  left_inv p := by
    refine Prod.ext (funext fun i => i.elim0) (funext fun i => ?_)
    fin_cases i <;> simp
  right_inv q := by simp

/-- `ABB|A`. -/
def e₃ : Pos 2 0 ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) where
  toFun p := (0 - p.2 0, 0 - p.1 0, p.1 0 - p.1 1)
  invFun q := (![-q.2.1, -q.2.1 - q.2.2], fun _ => -q.1)
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp
  right_inv q := by simp

/-- `AAB|B`. -/
def e₄ : Pos 2 0 ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) where
  toFun p := (p.1 1 - p.2 0, p.1 0 - p.1 1, 0 - p.1 0)
  invFun q := (![-q.2.2, -q.2.2 - q.2.1], fun _ => -q.2.2 - q.2.1 - q.1)
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp
  right_inv q := by simp

theorem short_cases₀ : ∀ c : Fin (0 + 1) ⊕ Fin (2 + 1) → Bool, IsPairing c → ¬IsLongPairing c →
    c = Sum.elim (fun _ => false) ![false, true, true] ∨
      c = Sum.elim (fun _ => false) ![true, true, false] := by
  unfold IsLongPairing IsPairing
  decide

theorem short_cases₁ : ∀ c : Fin (1 + 1) ⊕ Fin (1 + 1) → Bool, IsPairing c → IsLongPairing c := by
  unfold IsLongPairing IsPairing
  decide

theorem short_cases₂ : ∀ c : Fin (2 + 1) ⊕ Fin (0 + 1) → Bool, IsPairing c → ¬IsLongPairing c →
    c = Sum.elim ![false, true, true] (fun _ => false) ∨
      c = Sum.elim ![false, false, true] fun _ => true := by
  unfold IsLongPairing IsPairing
  decide

/-! ### The differences -/

variable {N e t K K' : ℝ} {Rm Rm' : Bond ℓ} {h h' : LocalSpace ℓ} {Ψ Ψ' I : SourceSpace →L[ℝ] ℝ}

/-- The difference of the sums of two corrections, if the arguments change by the factor `3t`. -/
theorem abs_twoE_sub_le (H : Flow.ChainBound.Stmt) (HI : Flow.Isolated.Stmt)
    (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) {Q : ℝ} (hμ : IsDriftLaw μ Q)
    (hD : IsCorrection ℓ A D) {Φ Φ' : SourceSpace →L[ℝ] ℝ} {X X' : LocalSpace ℓ} {n o : ℝ}
    (hn : 0 < n) (ho : 0 < o) (n1 : ‖Φ‖ ≤ n) (n2 : ‖Φ'‖ ≤ n) (n3 : ‖Φ' - Φ‖ ≤ 3 * t * n)
    (o1 : X.osc ≤ o) (o2 : X'.osc ≤ o) (o3 : (X' - X).osc ≤ 3 * t * o) :
    |∑' w, twoE μ D Ψ' h' Φ' X' 0 w - ∑' w, twoE μ D Ψ h Φ X 0 w| ≤
      4 * (3 * t * ((5 * N) ^ 4 * (2 * (2 * N) ^ 2) * e ^ 2 * (N * N * n * o))) := by
  have := E.prob
  have hN := E.N_pos
  have he := E.e_pos
  have ht := E.t_pos
  have hN0 (n : ℕ) (j : Fin n) : 0 ≤ (fun _ => N : Fin n → ℝ) j := hN.le
  have S0 := sizeLe_covQ (m := 0) (m' := 0) H HI E.cor hμ E.one_le_side hD (by norm_num)
  have M0 := E.size_pow 2
  have k₁ : CfgLe (m := 0) (m' := 0) ⟨Ψ, fun _ => Rm, h, Φ, fun _ => Rm, X⟩ N N n o (fun _ => N)
    fun _ => N := ⟨E.norm_Ψ, E.osc_h, n1, o1, fun j => j.elim0, fun j => j.elim0⟩
  have k₂ : CfgLe (m := 0) (m' := 0) ⟨Ψ', fun _ => Rm', h', Φ', fun _ => Rm', X'⟩ N N n o
    (fun _ => N) fun _ => N := ⟨E.norm_Ψ', E.osc_h', n2, o2, fun j => j.elim0, fun j => j.elim0⟩
  have A1 := S0 _ _ _ _ _ _ _ hN hN hn ho (hN0 0) (hN0 0) k₁
  have A2 := S0 _ _ _ _ _ _ _ hN hN hn ho (hN0 0) (hN0 0) k₂
  have h3 : e * t * N ≤ 3 * t * N := by
    have := E.e_le
    gcongr
    linarith
  have B := (absLe_diff (isMulti_covQ (m := 0) (m' := 0) H E.cor) S0 hN hN hn ho hN.le
    (by positivity : 0 < 3 * t) k₁ k₂ (E.sub_Ψ.trans h3) (E.sub_h.trans h3) n3 o3
    fun h => absurd h (by norm_num)).abs_tsum_le
  rw [tsum_twoE H E.cor Rm Ψ h Φ X, tsum_twoE H E.cor Rm' Ψ' h' Φ' X',
    ← A2.summable.tsum_sub A1.summable]
  refine B.trans ?_
  simp only [add_zero, zero_add, Nat.cast_zero, pow_zero, mul_one]
  gcongr

/-- The bound of the operator `𝖬`. -/
noncomputable def opBd (N e : ℝ) : ℝ := (3 * N) ^ 2 * ((2 * (N * e)) ^ 2 * N)

theorem Env.sumOp_le (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) {b : Finset (Fin 2 → ℤ)}
    (hb : ∀ y, y ∈ b ↔ ‖y‖ ≤ ℓ) (hcard : b.card = (2 * ℓ + 1) ^ 2) {R : Bond ℓ} {s : ℝ} (hs : 0 ≤ s)
    (hR : Short R (s * N)) (x : LocalSpace ℓ) : ‖sumOp μ D b R x‖ ≤ s * opBd N e * x.osc := by
  have := E.prob
  have hN := E.N_pos
  have h1 := norm_sumOp_apply_le E.cor hb hcard E.one_le_side R (mul_nonneg hs hN.le) hR x
  have h2 := E.size_le
  have h3 := E.side_le
  have h4 := E.cor.nonneg
  have h5 := osc_nonneg x
  refine h1.trans ?_
  calc (3 * (ℓ : ℝ)) ^ 2 * ((2 * A) ^ 2 * (s * N)) * x.osc
      ≤ (3 * N) ^ 2 * ((2 * (N * e)) ^ 2 * (s * N)) * x.osc := by gcongr
    _ = _ := by unfold opBd; ring

theorem sumOp_sub (hc : IsCor μ ℓ A D) [IsProbabilityMeasure μ] (b : Finset (Fin 2 → ℤ))
    (R R' : Bond ℓ) : sumOp μ D b (R - R') = sumOp μ D b R - sumOp μ D b R' := by
  simp only [sumOp, pairOp_sub hc, Finset.sum_sub_distrib]

private theorem triple (a b c t O : ℝ) (h1 : a ≤ t * O) (h2 : b ≤ t * O) (h3 : c ≤ t * O) :
    a + b + c ≤ 3 * t * O := by linarith

/-- The two sums at `K` and `K'`. -/
theorem short_diff (H : Flow.ChainBound.Stmt) (HI : Flow.Isolated.Stmt)
    (E : Env N e t K K' ℓ A Rm Rm' h h' D μ Ψ Ψ' I) (hK : K ≤ K') {Q : ℝ} (hμ : IsDriftLaw μ Q)
    (hD : IsCorrection ℓ A D) {b : Finset (Fin 2 → ℤ)} (hb : ∀ y, y ∈ b ↔ ‖y‖ ≤ ℓ)
    (hcard : b.card = (2 * ℓ + 1) ^ 2) {S S' : SourceSpace →L[ℝ] LocalSpace ℓ} {n : ℝ} (hn : 0 < n)
    (s1 : ∀ u, ‖S u‖ ≤ n * ‖u‖) (s2 : ∀ u, ‖S' u‖ ≤ n * ‖u‖)
    (s3 : ∀ u, ‖S' u - S u‖ ≤ t * n * ‖u‖) :
    |∑' w, twoE μ D Ψ' h' Ψ' (S' (sumOp μ D b Rm' h')) 0 w -
        ∑' w, twoE μ D Ψ h Ψ (S (sumOp μ D b Rm h)) 0 w| ≤
      4 * (3 * t * ((5 * N) ^ 4 * (2 * (2 * N) ^ 2) * e ^ 2 * (N * N * N * (n * opBd N e * N)))) ∧
    |∑' w, twoE μ D Ψ' h' ((Ψ'.comp (sumOp μ D b Rm')).comp S') h' 0 w -
        ∑' w, twoE μ D Ψ h ((Ψ.comp (sumOp μ D b Rm)).comp S) h 0 w| ≤
      4 * (3 * t * ((5 * N) ^ 4 * (2 * (2 * N) ^ 2) * e ^ 2 *
        (N * N * (n * opBd N e * N) * N))) := by
  have := E.prob
  have hN := E.N_pos
  have he := E.e_pos
  have ht := E.t_pos
  have he1 := E.e_le
  have hY : 0 < opBd N e := by unfold opBd; positivity
  set Y := opBd N e with hYdef
  set M := sumOp μ D b Rm with hM
  set M' := sumOp μ D b Rm' with hM'
  have m1 (x) : ‖M x‖ ≤ Y * x.osc := by
    simpa using E.sumOp_le hb hcard zero_le_one (by simpa using E.short) x
  have m2 (x) : ‖M' x‖ ≤ Y * x.osc := by
    simpa using E.sumOp_le hb hcard zero_le_one (by simpa using E.short' hK) x
  have m3 (x) : ‖(M' - M) x‖ ≤ t * Y * x.osc := by
    rw [hM, hM', ← sumOp_sub E.cor]
    exact E.sumOp_le hb hcard ht.le E.sub_bond x
  have o1 := E.osc_h
  have o2 := E.osc_h'
  have dh : (h' - h).osc ≤ t * N := E.sub_h.trans (by
    gcongr; exact mul_le_of_le_one_left ht.le he1)
  have dΨ : ‖Ψ' - Ψ‖ ≤ t * N := E.sub_Ψ.trans (by
    gcongr; exact mul_le_of_le_one_left ht.le he1)
  have nΨ := E.norm_Ψ
  have nΨ' := E.norm_Ψ'
  have hO : 0 < n * Y * N := by positivity
  constructor
  · refine abs_twoE_sub_le H HI E hμ hD hN hO E.norm_Ψ E.norm_Ψ' (by linarith [mul_pos ht hN])
      ((osc_le_norm _).trans ?_) ((osc_le_norm _).trans ?_) ((osc_le_norm _).trans ?_)
    · calc _ ≤ n * (Y * N) := (s1 _).trans (by gcongr; exact (m1 _).trans (by gcongr))
        _ = _ := by ring
    · calc _ ≤ n * (Y * N) := (s2 _).trans (by gcongr; exact (m2 _).trans (by gcongr))
        _ = _ := by ring
    · have e1 : S' (M' h') - S (M h) =
          (S' (M' h') - S (M' h')) + S ((M' - M) h') + S (M (h' - h)) := by
        simp only [sub_apply, map_sub]
        abel
      rw [e1]
      refine (norm_add₃_le).trans (triple _ _ _ _ _ ?_ ?_ ?_)
      · calc _ ≤ t * n * (Y * N) := (s3 _).trans (by gcongr; exact (m2 _).trans (by gcongr))
          _ = _ := by ring
      · calc _ ≤ n * (t * Y * N) := (s1 _).trans (by gcongr; exact (m3 _).trans (by gcongr))
          _ = _ := by ring
      · calc _ ≤ n * (Y * (t * N)) := (s1 _).trans (by gcongr; exact (m1 _).trans (by gcongr))
          _ = _ := by ring
  · have key {Θ : SourceSpace →L[ℝ] ℝ} {W : Op ℓ} {V : SourceSpace →L[ℝ] LocalSpace ℓ}
        {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h1 : ‖Θ‖ ≤ a) (h2 : ∀ x, ‖W x‖ ≤ c * x.osc)
        (h3 : ∀ u, ‖V u‖ ≤ d * ‖u‖) (u : SourceSpace) : ‖Θ (W (V u))‖ ≤ a * c * d * ‖u‖ := by
      calc ‖Θ (W (V u))‖ ≤ a * (c * (d * ‖u‖)) := (Θ.le_opNorm _).trans (by
            gcongr
            exact (h2 _).trans (by gcongr; exact (osc_le_norm _).trans (h3 u)))
        _ = _ := by ring
    refine abs_twoE_sub_le H HI E hμ hD hO hN ?_ ?_ ?_ E.osc_h E.osc_h'
      (by linarith [mul_pos ht hN])
    · refine ContinuousLinearMap.opNorm_le_bound _ hO.le fun u => ?_
      exact (key hN.le hY.le nΨ m1 s1 u).trans (le_of_eq (by ring))
    · refine ContinuousLinearMap.opNorm_le_bound _ hO.le fun u => ?_
      exact (key hN.le hY.le nΨ' m2 s2 u).trans (le_of_eq (by ring))
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      have e1 : ((Ψ'.comp M').comp S' - (Ψ.comp M).comp S) u =
          (Ψ' - Ψ) (M' (S' u)) + Ψ ((M' - M) (S' u)) + Ψ (M ((S' - S) u)) := by
        simp only [sub_apply, map_sub, ContinuousLinearMap.comp_apply]
        abel
      have k1 := key (V := S') (by positivity) hY.le dΨ m2 s2 u
      have k2 := key hN.le (by positivity) nΨ m3 s2 u
      have k3 := key (V := S' - S) hN.le hY.le nΨ m1 s3 u
      rw [e1]
      refine (norm_add₃_le).trans ((triple _ _ _ t (n * Y * N * ‖u‖) (k1.trans (le_of_eq ?_))
        (k2.trans (le_of_eq ?_)) (k3.trans (le_of_eq ?_))).trans (le_of_eq ?_)) <;> ring

/-- Lemma 7.9 (ii) and `u.s7.four`, from the statements on the bonds and on the clusters. -/
theorem _root_.PlanarDrift.Flow.FourShort.proof_of (H1 : Flow.MeanBond.Stmt)
    (H2 : Flow.MeanDot.Stmt) (H3 : Flow.MeanSum.Stmt) (H4 : Flow.MeanCorrection.Stmt)
    (H : Flow.ChainBound.Stmt) (HI : Flow.Isolated.Stmt) (HC : Flow.ClusterSum.Stmt) :
    Flow.FourShort.Stmt := by
  intro L
  obtain ⟨C₀, g₀, hg₀, hE⟩ := exists_env H1 H2 H3 H4 L
  obtain ⟨C₃, g₃, hg₃, HS⟩ := H3 L
  have lN := LogBd.logs C₀
  have l2 := LogBd.const (a := 2) zero_le_two
  have ln : LogBd fun g => 2 * logs C₃ g + 1 := (l2.mul (.logs C₃)).add (.const zero_le_one)
  obtain ⟨C, hC⟩ : LogBd fun g => 12 * ((5 * logs C₀ g) ^ 4 * (2 * (2 * logs C₀ g) ^ 2) *
      (logs C₀ g ^ 3 * ((2 * logs C₃ g + 1) * ((3 * logs C₀ g) ^ 2 * ((2 * logs C₀ g) ^ 2 *
        logs C₀ g)) * logs C₀ g))) :=
    (LogBd.const (by norm_num)).mul (((((LogBd.const (by norm_num)).mul lN).pow 4).mul
      (l2.mul ((l2.mul lN).pow 2))).mul ((lN.pow 3).mul ((ln.mul
        ((((LogBd.const (by norm_num)).mul lN).pow 2).mul (((l2.mul lN).pow 2).mul lN))).mul lN)))
  refine ⟨C, min g₀ g₃, by positivity, fun g σ K K' A ℓ R R' D μ _ Q hg hr hμ hD m m' hm c hcp hl =>
    ?_⟩
  obtain ⟨hgE, hgS⟩ := le_min_iff.1 hg
  obtain ⟨Ψ, Ψ', I, E⟩ := hE g σ K K' A ℓ R R' D μ Q hgE hr hμ hD
  have hg0 := hr.range.g_mem
  have hK := E.one_le_K
  have hK' := hK.trans hr.le
  have hN := E.N_pos
  have he := E.e_pos
  have ht := E.t_pos
  have ht1 : (K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  have hT := (H4 μ Q hμ ℓ A D E.one_le_side hD).1.2
  have l3 := logs_nonneg (C := C₃) hg0.1 hg0.2.le
  have S1 := (HS g σ K K' A ℓ R R' _ _ _ hgS hr hT rfl rfl).1
  have S1' := (HS g σ K' K' A ℓ R' R' _ _ _ hgS
    ⟨hr.range', hr.range', le_rfl, by linarith, hr.free', hr.free'⟩ hT rfl rfl).1
  have sm (u) : Summable fun x => lawBond μ K R D x u := (S1 u).1
  have sm' (u) : Summable fun x => lawBond μ K' R' D x u := (S1' u).1
  have sb (u) : ‖∑' x, lawBond μ K R D x u - (K ^ 2 * Ψ u) • LocalSpace.one ℓ‖ ≤
      logs C₃ g * ‖u‖ := by rw [E.Ψ_eq]; exact (S1 u).2.1
  have sb' (u) : ‖∑' x, lawBond μ K' R' D x u - (K' ^ 2 * Ψ' u) • LocalSpace.one ℓ‖ ≤
      logs C₃ g * ‖u‖ := by rw [E.Ψ_eq']; exact (S1' u).2.1
  obtain ⟨S, hS⟩ := exists_sum K (lawBond μ K R D) Ψ sm sb
  obtain ⟨S', hS'⟩ := exists_sum K' (lawBond μ K' R' D) Ψ' sm' sb'
  set n := 2 * logs C₃ g + 1 with hn
  have hn0 : 0 < n := by positivity
  have s1 (u) : ‖S u‖ ≤ n * ‖u‖ := by rw [hS]; exact (sb u).trans (by gcongr; linarith)
  have s2 (u) : ‖S' u‖ ≤ n * ‖u‖ := by rw [hS']; exact (sb' u).trans (by gcongr; linarith)
  have s3 (u) : ‖S' u - S u‖ ≤ (K ^ 2)⁻¹ * n * ‖u‖ := by
    rw [hS, hS', E.Ψ_eq, E.Ψ_eq']
    refine (S1 u).2.2.trans ?_
    rw [mul_comm (logs C₃ g)]
    gcongr
    linarith
  obtain ⟨b, hb, hcard⟩ := exists_box ℓ
  obtain ⟨V1, V2⟩ := short_diff H HI E hr.le hμ hD hb hcard hn0 s1 s2 s3
  have z1 (y) (hy : y ∉ b) : pairOp μ D (lawBond μ K R D) y = 0 :=
    pairOp_eq_zero HI E.cor hμ E.one_le_side hD _ (not_le.1 fun h => hy ((hb y).2 h))
  have z2 (y) (hy : y ∉ b) : pairOp μ D (lawBond μ K' R' D) y = 0 :=
    pairOp_eq_zero HI E.cor hμ E.one_le_side hD _ (not_le.1 fun h => hy ((hb y).2 h))
  have o1 : (LocalSpace.one ℓ : LocalSpace ℓ).osc ≤ 0 := by
    simpa using osc_le (LocalSpace.one ℓ : LocalSpace ℓ) 1
  have one0 {R : Bond ℓ} (hR : Short R (logs C₀ g)) : sumOp μ D b R (LocalSpace.one ℓ) = 0 := by
    have h1 := E.sumOp_le hb hcard zero_le_one (by simpa using hR) (LocalSpace.one ℓ)
    have h2 : 0 ≤ opBd (logs C₀ g) (g ^ (49 / 100 : ℝ)) := by unfold opBd; positivity
    exact norm_le_zero_iff.1 (h1.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) o1))
  obtain ⟨-, p1⟩ := summable_terms HC H HI E.cor hμ hD E.one_le_side hK hN.le E.bond hm Ψ
    (linearHat K (lawBond μ K R D) (∫ b, D b ∂μ) 0)
  obtain ⟨-, p2⟩ := summable_terms HC H HI E.cor hμ hD E.one_le_side hK' hN.le E.bond' hm Ψ'
    (linearHat K' (lawBond μ K' R' D) (∫ b, D b ∂μ) 0)
  have p1 := p1 c hcp
  have p2 := p2 c hcp
  have hfin := (hC g hg0).2
  have fin1 : 4 * (3 * (K ^ 2)⁻¹ * ((5 * logs C₀ g) ^ 4 * (2 * (2 * logs C₀ g) ^ 2) *
      (g ^ (49 / 100 : ℝ)) ^ 2 * (logs C₀ g * logs C₀ g * logs C₀ g *
        (n * opBd (logs C₀ g) (g ^ (49 / 100 : ℝ)) * logs C₀ g)))) ≤
      logs C g * (g ^ (49 / 100 : ℝ)) ^ 4 * (K ^ 2)⁻¹ := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfin
      (by positivity : 0 ≤ (g ^ (49 / 100 : ℝ)) ^ 4)) ht.le)
    unfold opBd
    ring
  rw [pairingTerm_eq H E.cor E.Ψ_eq, pairingTerm_eq H E.cor E.Ψ_eq']
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      m = 0 ∧ m' = 2 ∨ m = 1 ∧ m' = 1 ∨ m = 2 ∧ m' = 0 := by omega
  · rcases short_cases₀ c hcp hl with rfl | rfl
    · rw [tsum_datum E.cor z1 sm hS e₁ p1 (pairQ_AABB H E.cor),
        tsum_datum E.cor z2 sm' hS' e₁ p2 (pairQ_AABB H E.cor)]
      exact V1.trans fin1
    · rw [tsum_functional E.cor z1 (one0 E.short) sm hS e₂ p1 (pairQ_ABBA H E.cor),
        tsum_functional E.cor z2 (one0 (E.short' hr.le)) sm' hS' e₂ p2 (pairQ_ABBA H E.cor)]
      refine V2.trans (le_trans (le_of_eq ?_) fin1)
      ring
  · exact absurd (short_cases₁ c hcp) hl
  · rcases short_cases₂ c hcp hl with rfl | rfl
    · rw [tsum_datum E.cor z1 sm hS e₃ p1 (pairQ_ABB_A H E.cor),
        tsum_datum E.cor z2 sm' hS' e₃ p2 (pairQ_ABB_A H E.cor)]
      exact V1.trans fin1
    · rw [tsum_functional E.cor z1 (one0 E.short) sm hS e₄ p1 (pairQ_AAB_B H E.cor),
        tsum_functional E.cor z2 (one0 (E.short' hr.le)) sm' hS' e₄ p2 (pairQ_AAB_B H E.cor)]
      refine V2.trans (le_trans (le_of_eq ?_) fin1)
      ring

end PlanarDrift.FlowCoup
