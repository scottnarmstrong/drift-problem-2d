module

public import PlanarDrift.Proofs.Flow.Diffusivity.Near

/-! For `Flow.PairThree.Stmt` (§7.6). There is one cluster, so the term with two corrections
is a sum of `⟨second moments of 𝔼[𝖣'₀ X 𝖣'_w]⟩` with `X` the bond from `w` to `0`. Here: the
operator `pairOp`, linear in the bond; the functional of the second moments for `T = 0`, which does
not depend on the length, `exists_free`; and the bounds for the difference with the functional for
the mean correction `T`, at one length and at two lengths. -/

public section

open MeasureTheory Set
open PlanarDrift.FlowSeries (norm_coord_le norm_sq_le)

namespace PlanarDrift.FlowPairThree

open FlowDiff

variable {μ : Measure Drift} {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}

/-! ### The expectation of a chain with two corrections -/

/-- `𝔼[𝖣'₀ X 𝖣'_w]`. -/
@[expose] noncomputable def pairOp (μ : Measure Drift) (D : Drift → Oper ℓ) (w : Fin 2 → ℤ)
    (X : SourceSpace →L[ℝ] LocalSpace ℓ) : Oper ℓ :=
  ∫ b, ((centredAt μ D b 0).comp X).comp (centredAt μ D b w) ∂μ

/-- `pairOp` as a linear function of the bond. -/
noncomputable def pairLin [IsProbabilityMeasure μ] (hc : Cor μ ℓ A D) (w : Fin 2 → ℤ) :
    (SourceSpace →L[ℝ] LocalSpace ℓ) →ₗ[ℝ] Oper ℓ where
  toFun := pairOp μ D w
  map_add' X Y := by
    unfold pairOp
    rw [← integral_add (hc.integrable_pair X 0 w) (hc.integrable_pair Y 0 w)]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  map_smul' a X := by
    unfold pairOp
    rw [RingHom.id_apply, ← integral_smul]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]

theorem pairLin_apply [IsProbabilityMeasure μ] (hc : Cor μ ℓ A D) (w : Fin 2 → ℤ)
    (X : SourceSpace →L[ℝ] LocalSpace ℓ) : pairLin hc w X = pairOp μ D w X := by
  simp only [pairLin, LinearMap.coe_mk, AddHom.coe_mk]

theorem oscBd_pairOp [IsProbabilityMeasure μ] (hc : Cor μ ℓ A D) (w : Fin 2 → ℤ)
    {X : SourceSpace →L[ℝ] LocalSpace ℓ} {η : ℝ} (hη : 0 ≤ η) (hX : ∀ u, (X u).osc ≤ η * ‖u‖) :
    OscBd (pairOp μ D w X) (2 * A * η * (2 * A)) := by
  have hA := hc.two_nonneg
  exact OscBd.integral (by positivity) (hc.measurable_pair X 0 w) fun b =>
    (hc.bound b 0).comp hA hη hX (hc.bound b w)

theorem meanChain_one (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (p : Fin 1 → Fin 2 → ℤ) : meanChain μ D Rm p = pairOp μ D (p 0) (Rm (-(p 0))) := by
  unfold meanChain pairOp
  refine integral_congr_ae (.of_forall fun b => ?_)
  change ((centredAt μ D b 0).comp (Rm (0 - p 0))).comp (centredAt μ D b (p 0)) = _
  rw [zero_sub]

/-! ### The functional for `T = 0` -/

/-- The second moments of a source for `T = 0`: no length occurs. -/
theorem exists_free (ℓ : ℕ) (w : Fin 2 → ℤ) : ∃ Φ : Oper ℓ →L[ℝ] ℝ, ∀ S : Oper ℓ,
    Φ S = (S (LocalSpace.sq ℓ + ∑ i, (2 * (w i : ℝ)) • LocalSpace.coord ℓ i)).integral -
      2 * ∑ i, (S (LocalSpace.coord ℓ i)).moment i := by
  obtain ⟨I, hI, -⟩ := FlowBonds.exists_integralCLM
  choose J hJ _ using FlowBonds.exists_sourceMomentCLM
  refine ⟨I.comp (ContinuousLinearMap.apply ℝ SourceSpace
      (LocalSpace.sq ℓ + ∑ i, (2 * (w i : ℝ)) • LocalSpace.coord ℓ i)) -
    (2 : ℝ) • ∑ i, (J i).comp (ContinuousLinearMap.apply ℝ SourceSpace (LocalSpace.coord ℓ i)),
    fun S => ?_⟩
  simp only [sub_apply, smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, hI, hJ, smul_eq_mul]

/-- `|x|² + 2 w·x` is bounded on the square. -/
theorem osc_free_datum_le {G : ℝ} (h3 : 3 ≤ ℓ) (hG : (ℓ : ℝ) ≤ G) {w : Fin 2 → ℤ}
    (hw : ‖w‖ ≤ ℓ) :
    (LocalSpace.sq ℓ + ∑ i, (2 * (w i : ℝ)) • LocalSpace.coord ℓ i).osc ≤ 11 * G ^ 2 := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hwi (i : Fin 2) : |(w i : ℝ)| ≤ ℓ := by
    have := (norm_le_pi_norm w i).trans hw
    rwa [Int.norm_eq_abs] at this
  have h1 (i : Fin 2) : ((2 * (w i : ℝ)) • LocalSpace.coord ℓ i).osc ≤ 4 * G ^ 2 := by
    refine (FlowBonds.osc_smul_le _ _).trans ?_
    rw [abs_mul, abs_two]
    have := (FlowBonds.osc_le_norm _).trans (norm_coord_le (l := ℓ) hℓ i)
    calc _ ≤ 2 * (ℓ : ℝ) * (2 * ℓ) := by
          gcongr
          · exact FlowBonds.osc_nonneg _
          · exact hwi i
      _ ≤ 2 * G * (2 * G) := by
        have : (0 : ℝ) ≤ G := hℓ.le.trans hG
        gcongr
      _ = _ := by ring
  have h2 : (LocalSpace.sq ℓ).osc ≤ 3 * G ^ 2 :=
    ((FlowBonds.osc_le_norm _).trans (norm_sq_le (l := ℓ) hℓ)).trans (by gcongr)
  rw [Fin.sum_univ_two]
  refine (FlowBonds.osc_add_le _ _).trans ?_
  have := FlowBonds.osc_add_le ((2 * (w 0 : ℝ)) • LocalSpace.coord ℓ 0)
    ((2 * (w 1 : ℝ)) • LocalSpace.coord ℓ 1)
  linarith [h1 0, h1 1]

/-- The size of the functional for `T = 0`. -/
theorem abs_free_le {G : ℝ} (h3 : 3 ≤ ℓ) (hG : (ℓ : ℝ) ≤ G) {w : Fin 2 → ℤ} (hw : ‖w‖ ≤ ℓ)
    {Φ : Oper ℓ →L[ℝ] ℝ} (hΦ : ∀ S : Oper ℓ,
      Φ S = (S (LocalSpace.sq ℓ + ∑ i, (2 * (w i : ℝ)) • LocalSpace.coord ℓ i)).integral -
        2 * ∑ i, (S (LocalSpace.coord ℓ i)).moment i)
    {S : Oper ℓ} {N : ℝ} (hN : 0 ≤ N) (hS : OscBd S N) : |Φ S| ≤ 200 * G ^ 2 * N := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hG1 : 1 ≤ G := le_trans (by exact_mod_cast (by omega : 1 ≤ ℓ)) hG
  have a1 := (abs_integral_le _).trans (mul_le_mul_of_nonneg_left
    (hS.apply hN (osc_free_datum_le h3 hG hw)) (by norm_num : (0 : ℝ) ≤ 9))
  have a2 (i : Fin 2) : |(S (LocalSpace.coord ℓ i)).moment i| ≤ 9 * (N * (2 * G)) := by
    refine (abs_moment_le _ i).trans (mul_le_mul_of_nonneg_left (hS.apply hN ?_) (by norm_num))
    exact ((FlowBonds.osc_le_norm _).trans (norm_coord_le (l := ℓ) hℓ i)).trans (by gcongr)
  rw [hΦ, Fin.sum_univ_two (f := fun i => (S (LocalSpace.coord ℓ i)).moment i)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]
  have a3 := abs_add_le ((S (LocalSpace.coord ℓ 0)).moment 0)
    ((S (LocalSpace.coord ℓ 1)).moment 1)
  have a4 : N * G ≤ N * G ^ 2 := by
    gcongr
    exact le_self_pow₀ hG1 two_ne_zero
  have a5 : 0 ≤ N * G ^ 2 := mul_nonneg hN (sq_nonneg _)
  linarith only [a1, a2 0, a2 1, a3, a4, a5]

/-! ### The difference with the functional for `T` -/

/-- The functionals and polynomials of `T` are close to those of `T = 0` (`u.s7.xhat`). -/
structure Close (H ε K : ℝ) (ℓ : ℕ) (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) : Prop where
  psi : ∀ u : SourceSpace, |meanFunctional K Rm u - u.integral| ≤ H * ε * ‖u‖
  psi_moment : ∀ i (u : SourceSpace), |momentFunctional K Rm i u - u.moment i| ≤ H * ε * ‖u‖
  linear : ∀ i, (linearHat K Rm T i - LocalSpace.coord ℓ i).osc ≤ H * ε
  square : (squareHat K Rm T - LocalSpace.sq ℓ).osc ≤ H * ε

/-- `Close` from `Flow.MeanSum.Stmt`. -/
theorem exists_close (h : Flow.MeanSum.Stmt) (L : ℕ) : ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧
    ∀ (g σ K A : ℝ) (ℓ : ℕ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
      (T : LocalSpace ℓ →L[ℝ] SourceSpace), g ≤ g₀ → IsRange L g σ K ℓ A → IsFreeBond σ K ℓ R →
      IsMeanCorrection ℓ A T →
        Close (logs C g) (g ^ (49 / 100 : ℝ)) K ℓ (meanBond (1 - (K ^ 2)⁻¹) R T) T := by
  obtain ⟨C, g₀, hg₀, H⟩ := h L
  refine ⟨C, g₀, hg₀, fun g σ K A ℓ R T hg hr hf hT => ?_⟩
  have h2 : IsTwoLengths L g σ K K ℓ A R R :=
    ⟨hr, hr, le_rfl, by linarith [hr.length_mem.1], hf, hf⟩
  obtain ⟨-, s2, -, s4⟩ := H g σ K K A ℓ R R T _ _ hg h2 hT rfl rfl
  exact ⟨fun u => (s2 u).2.1, fun i u => ((s2 u).2.2.2 i).1,
    fun i => (FlowBonds.osc_le_norm _).trans (s4 i).1, (s4 0).2.2.1⟩

/-- The error of the functional at one length is at most `Λ ε`. -/
theorem abs_error_le {G H ε K : ℝ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    {T : LocalSpace ℓ →L[ℝ] SourceSpace} (h : Level G K ℓ Rm T) (hc : Close H ε K ℓ Rm T)
    (hH : 0 ≤ H) (hε : 0 ≤ ε) {w : Fin 2 → ℤ} (hw : ‖w‖ ≤ ℓ)
    {Φ : Oper ℓ →L[ℝ] ℝ} (hΦ : ∀ S : Oper ℓ,
      Φ S = (S (LocalSpace.sq ℓ + ∑ i, (2 * (w i : ℝ)) • LocalSpace.coord ℓ i)).integral -
        2 * ∑ i, (S (LocalSpace.coord ℓ i)).moment i)
    {S : Oper ℓ} {N : ℝ} (hN : 0 ≤ N) (hS : OscBd S N) :
    |secondMoment K Rm T S w - Φ S| ≤ 100 * G ^ 2 * H * ε * N := by
  have hG := h.one_le
  have hℓ : (0 : ℝ) < ℓ := by linarith [h.one_le_side]
  have hw' : ‖latticePoint w‖ ≤ 2 * G := (norm_lattice_le w).trans (by linarith [h.side])
  have hHε : 0 ≤ H * ε := mul_nonneg hH hε
  set q := squareHat K Rm T + ∑ i, (2 * (w i : ℝ)) • linearHat K Rm T i with hq
  set q₀ := LocalSpace.sq ℓ + ∑ i, (2 * (w i : ℝ)) • LocalSpace.coord ℓ i with hq₀
  have hqo : q.osc ≤ 15 * G ^ 2 := by
    have h1 : 1 + ‖latticePoint w‖ ≤ 3 * G := by linarith only [hw', hG]
    exact (h.osc_datum_le w).trans
      ((mul_le_mul_of_nonneg_left h1 (by linarith only [hG])).trans_eq (by ring))
  have hwi (i : Fin 2) : |(w i : ℝ)| ≤ G := by
    have h1 := (norm_le_pi_norm w i).trans hw
    rw [Int.norm_eq_abs] at h1
    exact h1.trans h.side
  have e1 (i : Fin 2) : ((2 * (w i : ℝ)) • (linearHat K Rm T i - LocalSpace.coord ℓ i)).osc ≤
      2 * G * (H * ε) := by
    refine (FlowBonds.osc_smul_le _ _).trans ?_
    rw [abs_mul, abs_two]
    gcongr
    · exact FlowBonds.osc_nonneg _
    · exact hwi i
    · exact hc.linear i
  have hd : (q - q₀).osc ≤ 5 * G ^ 2 * (H * ε) := by
    have e2 : q - q₀ = (squareHat K Rm T - LocalSpace.sq ℓ) +
        ((2 * (w 0 : ℝ)) • (linearHat K Rm T 0 - LocalSpace.coord ℓ 0) +
          (2 * (w 1 : ℝ)) • (linearHat K Rm T 1 - LocalSpace.coord ℓ 1)) := by
      rw [hq, hq₀, Fin.sum_univ_two, Fin.sum_univ_two]
      module
    rw [e2]
    have e3 := FlowBonds.osc_add_le (squareHat K Rm T - LocalSpace.sq ℓ)
      ((2 * (w 0 : ℝ)) • (linearHat K Rm T 0 - LocalSpace.coord ℓ 0) +
        (2 * (w 1 : ℝ)) • (linearHat K Rm T 1 - LocalSpace.coord ℓ 1))
    have e4 := FlowBonds.osc_add_le ((2 * (w 0 : ℝ)) • (linearHat K Rm T 0 - LocalSpace.coord ℓ 0))
      ((2 * (w 1 : ℝ)) • (linearHat K Rm T 1 - LocalSpace.coord ℓ 1))
    have e5 : 0 ≤ (G - 1) * (5 * G + 1) * (H * ε) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hHε
    linarith only [e1 0, e1 1, hc.square, e3, e4, e5]
  have b1 : |meanFunctional K Rm (S q) - (S q).integral| ≤ H * ε * (N * (15 * G ^ 2)) :=
    (hc.psi _).trans (mul_le_mul_of_nonneg_left (hS.apply hN hqo) hHε)
  have b2 : |(S (q - q₀)).integral| ≤ 9 * (N * (5 * G ^ 2 * (H * ε))) :=
    (abs_integral_le _).trans (mul_le_mul_of_nonneg_left (hS.apply hN hd) (by norm_num))
  have b3 (i : Fin 2) : |momentFunctional K Rm i (S (linearHat K Rm T i)) -
      (S (linearHat K Rm T i)).moment i| ≤ H * ε * (N * G) :=
    (hc.psi_moment i _).trans (mul_le_mul_of_nonneg_left (hS.apply hN (h.linear i)) hHε)
  have b4 (i : Fin 2) : |(S (linearHat K Rm T i - LocalSpace.coord ℓ i)).moment i| ≤
      9 * (N * (H * ε)) :=
    (abs_moment_le _ i).trans
      (mul_le_mul_of_nonneg_left (hS.apply hN (hc.linear i)) (by norm_num))
  have key : secondMoment K Rm T S w - Φ S =
      (meanFunctional K Rm (S q) - (S q).integral) + (S (q - q₀)).integral -
        2 * ∑ i, ((momentFunctional K Rm i (S (linearHat K Rm T i)) -
            (S (linearHat K Rm T i)).moment i) +
          (S (linearHat K Rm T i - LocalSpace.coord ℓ i)).moment i) := by
    have k1 : secondMoment K Rm T S w = meanFunctional K Rm (S q) -
        2 * ∑ i, momentFunctional K Rm i (S (linearHat K Rm T i)) := rfl
    have k2 : (S (q - q₀)).integral = (S q).integral - (S q₀).integral := by
      obtain ⟨I, hI, -⟩ := FlowBonds.exists_integralCLM
      simp only [← hI, map_sub]
    have k3 (i : Fin 2) : (S (linearHat K Rm T i - LocalSpace.coord ℓ i)).moment i =
        (S (linearHat K Rm T i)).moment i - (S (LocalSpace.coord ℓ i)).moment i := by
      obtain ⟨J, hJ, -⟩ := FlowBonds.exists_sourceMomentCLM i
      simp only [← hJ, map_sub]
    rw [k1, k2, hΦ, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, k3 0, k3 1]
    ring
  rw [key, Fin.sum_univ_two]
  have b5 : N * (H * ε) * G ≤ N * (H * ε) * G ^ 2 := by
    gcongr
    exact le_self_pow₀ hG two_ne_zero
  have b6 : N * (H * ε) ≤ N * (H * ε) * G ^ 2 :=
    le_mul_of_one_le_right (mul_nonneg hN hHε) (one_le_pow₀ hG)
  obtain ⟨c1, c1'⟩ := abs_le.1 b1
  obtain ⟨c2, c2'⟩ := abs_le.1 b2
  obtain ⟨c3, c3'⟩ := abs_le.1 (b3 0)
  obtain ⟨c4, c4'⟩ := abs_le.1 (b3 1)
  obtain ⟨c5, c5'⟩ := abs_le.1 (b4 0)
  obtain ⟨c6, c6'⟩ := abs_le.1 (b4 1)
  rw [abs_le]
  constructor <;> linarith only [b5, b6, c1, c1', c2, c2', c3, c3', c4, c4', c5, c5', c6, c6']

/-- The difference of the functional between two lengths is at most `Λ ε K⁻²`. -/
theorem abs_second_diff_le {G ε K K' : ℝ}
    {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    (h : Levels G ε K K' ℓ Rm Rm' T) (hε : 0 ≤ ε) {w : Fin 2 → ℤ} (hw : ‖w‖ ≤ ℓ)
    {S : Oper ℓ} {N : ℝ} (hN : 0 ≤ N) (hS : OscBd S N) :
    |secondMoment K' Rm' T S w - secondMoment K Rm T S w| ≤
      100 * G ^ 3 * ε * (K ^ 2)⁻¹ * N := by
  have hG := h.fst.one_le
  have hG0 : 0 ≤ G := by linarith
  set δ := (K ^ 2)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hη : 0 ≤ G * ε * δ := mul_nonneg (mul_nonneg hG0 hε) hδ0
  have hw' : ‖latticePoint w‖ ≤ 2 * G := (norm_lattice_le w).trans (by linarith [h.fst.side])
  have hwi (i : Fin 2) : |(w i : ℝ)| ≤ G := by
    have h1 := (norm_le_pi_norm w i).trans hw
    rw [Int.norm_eq_abs] at h1
    exact h1.trans h.fst.side
  set a := linearHat K Rm T
  set a' := linearHat K' Rm' T
  set q := squareHat K Rm T + ∑ i, (2 * (w i : ℝ)) • a i with hq
  set q' := squareHat K' Rm' T + ∑ i, (2 * (w i : ℝ)) • a' i with hq'
  have hqo : q'.osc ≤ 15 * G ^ 2 := by
    have h1 : 1 + ‖latticePoint w‖ ≤ 3 * G := by linarith only [hw', hG]
    exact (h.snd.osc_datum_le w).trans
      ((mul_le_mul_of_nonneg_left h1 (by linarith only [hG])).trans_eq (by ring))
  have e1 (i : Fin 2) : ((2 * (w i : ℝ)) • (a' i - a i)).osc ≤ 2 * G * (G * ε * δ) := by
    refine (FlowBonds.osc_smul_le _ _).trans ?_
    rw [abs_mul, abs_two]
    gcongr
    · exact FlowBonds.osc_nonneg _
    · exact hwi i
    · exact h.linear i
  have hd : (q' - q).osc ≤ 5 * G * (G * ε * δ) := by
    have e2 : q' - q = (squareHat K' Rm' T - squareHat K Rm T) +
        ((2 * (w 0 : ℝ)) • (a' 0 - a 0) + (2 * (w 1 : ℝ)) • (a' 1 - a 1)) := by
      rw [hq, hq', Fin.sum_univ_two, Fin.sum_univ_two]
      module
    rw [e2]
    have e3 := FlowBonds.osc_add_le (squareHat K' Rm' T - squareHat K Rm T)
      ((2 * (w 0 : ℝ)) • (a' 0 - a 0) + (2 * (w 1 : ℝ)) • (a' 1 - a 1))
    have e4 := FlowBonds.osc_add_le ((2 * (w 0 : ℝ)) • (a' 0 - a 0))
      ((2 * (w 1 : ℝ)) • (a' 1 - a 1))
    have e5 : 0 ≤ (G - 1) * (G * ε * δ) := mul_nonneg (by linarith) hη
    linarith only [e1 0, e1 1, h.square, e3, e4, e5]
  obtain ⟨Ψ, hΨ⟩ := h.fst.exists_psi
  obtain ⟨Ψ', hΨ'⟩ := h.snd.exists_psi
  choose Ψi hΨi using h.fst.exists_psi_moment
  choose Ψi' hΨi' using h.snd.exists_psi_moment
  have b1 : |Ψ' (S q') - Ψ (S q')| ≤ G * ε * δ * (N * (15 * G ^ 2)) := by
    rw [hΨ, hΨ']
    exact (h.psi _).trans (mul_le_mul_of_nonneg_left (hS.apply hN hqo) hη)
  have b2 : |Ψ (S (q' - q))| ≤ G * (N * (5 * G * (G * ε * δ))) := by
    rw [hΨ]
    exact (h.fst.psi _).trans (mul_le_mul_of_nonneg_left (hS.apply hN hd) hG0)
  have b3 (i : Fin 2) : |Ψi' i (S (a' i)) - Ψi i (S (a' i))| ≤ G * ε * δ * (N * G) := by
    rw [hΨi, hΨi']
    exact (h.psi_moment i _).trans (mul_le_mul_of_nonneg_left (hS.apply hN (h.snd.linear i)) hη)
  have b4 (i : Fin 2) : |Ψi i (S (a' i - a i))| ≤ G * (N * (G * ε * δ)) := by
    rw [hΨi]
    exact (h.fst.psi_moment i _).trans
      (mul_le_mul_of_nonneg_left (hS.apply hN (h.linear i)) hG0)
  have key : secondMoment K' Rm' T S w - secondMoment K Rm T S w =
      (Ψ' (S q') - Ψ (S q')) + Ψ (S (q' - q)) -
        2 * ∑ i, ((Ψi' i (S (a' i)) - Ψi i (S (a' i))) + Ψi i (S (a' i - a i))) := by
    have k1 : secondMoment K Rm T S w = Ψ (S q) - 2 * ∑ i, Ψi i (S (a i)) := by
      simp only [secondMoment, hΨ, hΨi]; rfl
    have k2 : secondMoment K' Rm' T S w = Ψ' (S q') - 2 * ∑ i, Ψi' i (S (a' i)) := by
      simp only [secondMoment, hΨ', hΨi']; rfl
    rw [k1, k2]
    simp only [map_sub, Fin.sum_univ_two]
    ring
  rw [key, Fin.sum_univ_two]
  have b5 : N * (G * ε * δ) * G ≤ N * (G * ε * δ) * G ^ 2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hG two_ne_zero) (mul_nonneg hN hη)
  have b6 : 0 ≤ N * (G * ε * δ) * G ^ 2 := mul_nonneg (mul_nonneg hN hη) (sq_nonneg _)
  obtain ⟨c1, c1'⟩ := abs_le.1 b1
  obtain ⟨c2, c2'⟩ := abs_le.1 b2
  obtain ⟨c3, c3'⟩ := abs_le.1 (b3 0)
  obtain ⟨c4, c4'⟩ := abs_le.1 (b3 1)
  obtain ⟨c5, c5'⟩ := abs_le.1 (b4 0)
  obtain ⟨c6, c6'⟩ := abs_le.1 (b4 1)
  rw [abs_le]
  constructor <;> linarith only [b5, b6, c1, c1', c2, c2', c3, c3', c4, c4', c5, c5', c6, c6']

end PlanarDrift.FlowPairThree
