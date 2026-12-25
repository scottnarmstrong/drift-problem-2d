module

public import PlanarDrift.Proofs.Flow.Diffusivity.Data
public import PlanarDrift.Proofs.Flow.Diffusivity.Weights
public import PlanarDrift.Proofs.Flow.Diffusivity.Logs
public import PlanarDrift.Proofs.Flow.Series.Data

/-! For `Statements/Flow/Diffusivity.lean`: what the proofs use about the mean bond at one length
and at two lengths (§7.3, §7.5), and the functional `secondMoment` of a chain: it is
linear and bounded, with the factor `1 + |w|` (§7.6). -/

public section

open MeasureTheory Set
open scoped ENNReal
open PlanarDrift.FlowSeries (exists_mean)

namespace PlanarDrift.FlowDiff

theorem tsum_apply_clm {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E →L[ℝ] F} (hf : Summable f) (u : E) :
    (∑' i, f i) u = ∑' i, f i u :=
  (ContinuousLinearMap.apply ℝ F u).map_tsum hf

/-- The bounds at one length, with one constant `G` of the class `Λ`. -/
structure Level (G K : ℝ) (ℓ : ℕ) (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) : Prop where
  one_le : 1 ≤ G
  length : 1 ≤ K
  three_le : 3 ≤ ℓ
  side : (ℓ : ℝ) ≤ G
  bond : IsBond G (1 / 10) (K + ℓ) Rm
  psi : ∀ u, |meanFunctional K Rm u| ≤ G * ‖u‖
  psi_moment : ∀ i u, |momentFunctional K Rm i u| ≤ G * ‖u‖
  linear : ∀ i, (linearHat K Rm T i).osc ≤ G
  square : (squareHat K Rm T).osc ≤ G

/-- The bounds at two lengths; `δ` is `K⁻²`, and the functionals and polynomials have the
additional factor `ε`. -/
structure Levels (G ε K K' : ℝ) (ℓ : ℕ) (Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) : Prop where
  fst : Level G K ℓ Rm T
  snd : Level G K' ℓ Rm' T
  bond : ∀ x u, (Rm' x u - Rm x u).osc ≤ G * (K ^ 2)⁻¹ * (1 + ‖latticePoint x‖) * ‖u‖
  psi : ∀ u, |meanFunctional K' Rm' u - meanFunctional K Rm u| ≤ G * ε * (K ^ 2)⁻¹ * ‖u‖
  psi_moment : ∀ i u, |momentFunctional K' Rm' i u - momentFunctional K Rm i u| ≤
    G * ε * (K ^ 2)⁻¹ * ‖u‖
  linear : ∀ i, (linearHat K' Rm' T i - linearHat K Rm T i).osc ≤ G * ε * (K ^ 2)⁻¹
  square : (squareHat K' Rm' T - squareHat K Rm T).osc ≤ G * ε * (K ^ 2)⁻¹

namespace Level

variable {G K : ℝ} {ℓ : ℕ} {Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {T : LocalSpace ℓ →L[ℝ] SourceSpace}

theorem one_le_side (h : Level G K ℓ Rm T) : (1 : ℝ) ≤ ℓ := by
  have := h.three_le
  exact_mod_cast (by omega : 1 ≤ ℓ)

theorem summable_norm (h : Level G K ℓ Rm T) : Summable fun x => ‖Rm x‖ := by
  obtain ⟨C, hC⟩ := Bg.LatticeSum.proof (1 / 10) (by norm_num)
  exact ((hC (K + ℓ) 0 (by linarith [h.length, h.one_le_side])).1.mul_left G).of_nonneg_of_le
    (fun _ => norm_nonneg _) h.bond.norm_le

theorem summable_weighted (h : Level G K ℓ Rm T) :
    Summable fun x => (1 + ‖latticePoint x‖) * ‖Rm x‖ := by
  obtain ⟨C, hC⟩ := Bg.LatticeSum.proof (1 / 20) (by norm_num)
  have hM : 1 ≤ K + ℓ := by linarith [h.length, h.one_le_side]
  refine ((hC (K + ℓ) 0 hM).1.mul_left (G * (20 * (K + ℓ)))).of_nonneg_of_le
    (fun _ => by positivity) fun x => ?_
  have h1 := h.bond.norm_le x
  have hG := h.one_le
  set t := ‖latticePoint x‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have h2 : 1 + t ≤ 20 * (K + ℓ) * Real.exp (1 / 20 * t / (K + ℓ)) := by
    have h3 := Real.add_one_le_exp (1 / 20 * t / (K + ℓ))
    have h4 : 20 * (K + ℓ) * (1 / 20 * t / (K + ℓ) + 1) = t + 20 * (K + ℓ) := by
      field_simp
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 20 * (K + ℓ) by linarith only [hM])
    rw [h4] at h6
    linarith only [h6, hM]
  have h5 : Real.exp (1 / 20 * t / (K + ℓ)) * Bg.weight 0 (1 / 10) (K + ℓ) x =
      Bg.weight 0 (1 / 20) (K + ℓ) x := by
    rw [Bg.weight, Bg.weight, pow_zero, div_one, div_one, ← Real.exp_add]
    congr 1
    ring
  have hw := weight_nonneg' 0 (1 / 10) (K + ℓ) x
  calc (1 + t) * ‖Rm x‖ ≤ (20 * (K + ℓ) * Real.exp (1 / 20 * t / (K + ℓ))) *
        (G * Bg.weight 0 (1 / 10) (K + ℓ) x) := by gcongr
    _ = G * (20 * (K + ℓ)) * (Real.exp (1 / 20 * t / (K + ℓ)) *
        Bg.weight 0 (1 / 10) (K + ℓ) x) := by ring
    _ = _ := by rw [h5]

/-- `Ψ` and `Ψ_i` are bounded functionals, given by the series of operators. -/
theorem exists_psi (h : Level G K ℓ Rm T) : ∃ Ψ : SourceSpace →L[ℝ] ℝ, ∀ u,
    Ψ u = meanFunctional K Rm u := by
  obtain ⟨I, hI, -⟩ := exists_mean (l := ℓ) h.one_le_side
  have hs : Summable fun x => I.comp (Rm x) := by
    refine .of_norm_bounded (h.summable_norm.mul_left ‖I‖) fun x => I.opNorm_comp_le _
  refine ⟨(K ^ 2)⁻¹ • ∑' x, I.comp (Rm x), fun u => ?_⟩
  rw [smul_apply, meanFunctional, smul_eq_mul, tsum_apply_clm hs]
  simp [hI]

theorem exists_psi_moment (h : Level G K ℓ Rm T) (i : Fin 2) : ∃ Ψ : SourceSpace →L[ℝ] ℝ, ∀ u,
    Ψ u = momentFunctional K Rm i u := by
  obtain ⟨I, hI, -⟩ := exists_mean (l := ℓ) h.one_le_side
  obtain ⟨J, hJ⟩ := exists_moment_clm (l := ℓ) h.one_le_side i
  have hs : Summable fun x : Fin 2 → ℤ => (x i : ℝ) • I.comp (Rm x) + J.comp (Rm x) := by
    refine .add (.of_norm_bounded (h.summable_weighted.mul_left ‖I‖) fun x => ?_)
      (.of_norm_bounded (h.summable_norm.mul_left ‖J‖) fun x => J.opNorm_comp_le _)
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (1 + ‖latticePoint x‖) * (‖I‖ * ‖Rm x‖) := by
          gcongr
          · linarith [abs_int_le' x i]
          · exact I.opNorm_comp_le _
      _ = _ := by ring
  refine ⟨(K ^ 2)⁻¹ • ∑' x : Fin 2 → ℤ, ((x i : ℝ) • I.comp (Rm x) + J.comp (Rm x)), fun u => ?_⟩
  rw [smul_apply, momentFunctional, smul_eq_mul, tsum_apply_clm hs]
  simp [hI, hJ]

/-- `secondMoment` is a bounded linear functional of the operator. -/
theorem exists_second (h : Level G K ℓ Rm T) (w : Fin 2 → ℤ) :
    ∃ Φ : (LocalSpace ℓ →L[ℝ] SourceSpace) →L[ℝ] ℝ, ∀ S, Φ S = secondMoment K Rm T S w := by
  obtain ⟨Ψ, hΨ⟩ := h.exists_psi
  choose Ψi hΨi using h.exists_psi_moment
  refine ⟨Ψ.comp (ContinuousLinearMap.apply ℝ SourceSpace
      (squareHat K Rm T + ∑ i, (2 * (w i : ℝ)) • linearHat K Rm T i)) -
    (2 : ℝ) • ∑ i, (Ψi i).comp (ContinuousLinearMap.apply ℝ SourceSpace (linearHat K Rm T i)),
    fun S => ?_⟩
  simp only [secondMoment, sub_apply, smul_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hΨ, hΨi, smul_eq_mul]

theorem osc_datum_le (h : Level G K ℓ Rm T) (w : Fin 2 → ℤ) :
    (squareHat K Rm T + ∑ i, (2 * (w i : ℝ)) • linearHat K Rm T i).osc ≤
      5 * G * (1 + ‖latticePoint w‖) := by
  have h1 (i : Fin 2) : ((2 * (w i : ℝ)) • linearHat K Rm T i).osc ≤
      2 * ‖latticePoint w‖ * G := by
    refine (FlowBonds.osc_smul_le _ _).trans ?_
    rw [abs_mul, abs_two]
    gcongr
    · exact FlowBonds.osc_nonneg _
    · exact abs_int_le' w i
    · exact h.linear i
  rw [Fin.sum_univ_two]
  have h2 := FlowBonds.osc_add_le (squareHat K Rm T)
    ((2 * (w 0 : ℝ)) • linearHat K Rm T 0 + (2 * (w 1 : ℝ)) • linearHat K Rm T 1)
  have h3 := FlowBonds.osc_add_le ((2 * (w 0 : ℝ)) • linearHat K Rm T 0)
    ((2 * (w 1 : ℝ)) • linearHat K Rm T 1)
  have h4 : 0 ≤ G * ‖latticePoint w‖ :=
    mul_nonneg (by linarith only [h.one_le]) (norm_nonneg _)
  linarith only [h2, h3, h1 0, h1 1, h.square, h4, h.one_le]

/-- `Λ (1+|w|)` times the norm of the chain, §7.6. -/
theorem abs_second_le (h : Level G K ℓ Rm T) {S : LocalSpace ℓ →L[ℝ] SourceSpace} {N : ℝ}
    (hN : 0 ≤ N) (hS : OscBd S N) (w : Fin 2 → ℤ) :
    |secondMoment K Rm T S w| ≤ 9 * G ^ 2 * ((1 + ‖latticePoint w‖) * N) := by
  have hG := h.one_le
  have h1 := (h.psi _).trans (mul_le_mul_of_nonneg_left (hS.apply hN (h.osc_datum_le w))
    (by linarith))
  have h2 (i : Fin 2) := (h.psi_moment i _).trans (mul_le_mul_of_nonneg_left
    (hS.apply hN (h.linear i)) (by linarith))
  have h3 : |momentFunctional K Rm 0 (S (linearHat K Rm T 0)) +
      momentFunctional K Rm 1 (S (linearHat K Rm T 1))| ≤ 2 * (G * (N * G)) := by
    linarith [abs_add_le (momentFunctional K Rm 0 (S (linearHat K Rm T 0)))
      (momentFunctional K Rm 1 (S (linearHat K Rm T 1))), h2 0, h2 1]
  unfold secondMoment
  rw [Fin.sum_univ_two (f := fun i => momentFunctional K Rm i (S (linearHat K Rm T i)))]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]
  have h4 : 0 ≤ G ^ 2 * N * ‖latticePoint w‖ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hN) (norm_nonneg _)
  linarith only [h1, h3, h4]

end Level

/-- The difference of `secondMoment` between two lengths, for the same operator. -/
theorem Levels.abs_second_sub_le {G ε K K' : ℝ} {ℓ : ℕ}
    {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    (h : Levels G ε K K' ℓ Rm Rm' T) (hε1 : ε ≤ 1)
    {S : LocalSpace ℓ →L[ℝ] SourceSpace} {N : ℝ} (hN : 0 ≤ N) (hS : OscBd S N) (w : Fin 2 → ℤ) :
    |secondMoment K' Rm' T S w - secondMoment K Rm T S w| ≤
      18 * G ^ 2 * (K ^ 2)⁻¹ * ((1 + ‖latticePoint w‖) * N) := by
  obtain ⟨Ψ, hΨ⟩ := h.fst.exists_psi
  obtain ⟨Ψ', hΨ'⟩ := h.snd.exists_psi
  choose Ψi hΨi using h.fst.exists_psi_moment
  choose Ψi' hΨi' using h.snd.exists_psi_moment
  set δ := (K ^ 2)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hG := h.fst.one_le
  have hG0 : 0 ≤ G := by linarith
  have hGε : G * ε * δ ≤ G * δ := by
    have := mul_le_mul_of_nonneg_left hε1 (mul_nonneg hG0 hδ0)
    linarith
  set t := ‖latticePoint w‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  set a := linearHat K Rm T
  set a' := linearHat K' Rm' T
  set q := squareHat K Rm T + ∑ i, (2 * (w i : ℝ)) • a i with hq
  set q' := squareHat K' Rm' T + ∑ i, (2 * (w i : ℝ)) • a' i with hq'
  have e1 (i : Fin 2) : ((2 * (w i : ℝ)) • (a' i - a i)).osc ≤ 2 * t * (G * δ) := by
    refine (FlowBonds.osc_smul_le _ _).trans ?_
    rw [abs_mul, abs_two]
    gcongr
    · exact FlowBonds.osc_nonneg _
    · exact abs_int_le' w i
    · exact (h.linear i).trans hGε
  have e2 : (q' - q).osc ≤ 4 * (G * δ) * (1 + t) + G * δ := by
    have e3 : q' - q = (squareHat K' Rm' T - squareHat K Rm T) +
        ((2 * (w 0 : ℝ)) • (a' 0 - a 0) + (2 * (w 1 : ℝ)) • (a' 1 - a 1)) := by
      rw [hq, hq', Fin.sum_univ_two, Fin.sum_univ_two]
      module
    rw [e3]
    have e4 := FlowBonds.osc_add_le (squareHat K' Rm' T - squareHat K Rm T)
      ((2 * (w 0 : ℝ)) • (a' 0 - a 0) + (2 * (w 1 : ℝ)) • (a' 1 - a 1))
    have e5 := FlowBonds.osc_add_le ((2 * (w 0 : ℝ)) • (a' 0 - a 0))
      ((2 * (w 1 : ℝ)) • (a' 1 - a 1))
    have e6 : 0 ≤ G * δ := mul_nonneg hG0 hδ0
    linarith only [e4, e5, e6, e1 0, e1 1, h.square.trans hGε]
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
  have b1 : |Ψ' (S q') - Ψ (S q')| ≤ G * δ * (N * (5 * G * (1 + t))) := by
    rw [hΨ, hΨ']
    refine (h.psi _).trans (mul_le_mul hGε (hS.apply hN (h.snd.osc_datum_le w)) (norm_nonneg _)
      (by positivity))
  have b2 : |Ψ (S (q' - q))| ≤ G * (N * (4 * (G * δ) * (1 + t) + G * δ)) := by
    rw [hΨ]
    exact (h.fst.psi _).trans (mul_le_mul_of_nonneg_left (hS.apply hN e2) hG0)
  have b3 (i : Fin 2) : |Ψi' i (S (a' i)) - Ψi i (S (a' i))| ≤ G * δ * (N * G) := by
    rw [hΨi, hΨi']
    exact (h.psi_moment i _).trans (mul_le_mul hGε (hS.apply hN (h.snd.linear i)) (norm_nonneg _)
      (by positivity))
  have b4 (i : Fin 2) : |Ψi i (S (a' i - a i))| ≤ G * (N * (G * δ)) := by
    rw [hΨi]
    exact (h.fst.psi_moment i _).trans (mul_le_mul_of_nonneg_left
      (hS.apply hN ((h.linear i).trans hGε)) hG0)
  rw [key, Fin.sum_univ_two]
  have b5 : 0 ≤ G ^ 2 * δ * N * t := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hδ0) hN) ht0
  obtain ⟨c1, c1'⟩ := abs_le.1 b1
  obtain ⟨c2, c2'⟩ := abs_le.1 b2
  obtain ⟨c3, c3'⟩ := abs_le.1 (b3 0)
  obtain ⟨c4, c4'⟩ := abs_le.1 (b3 1)
  obtain ⟨c5, c5'⟩ := abs_le.1 (b4 0)
  obtain ⟨c6, c6'⟩ := abs_le.1 (b4 1)
  rw [abs_le]
  constructor <;> linarith only [b5, c1, c1', c2, c2', c3, c3', c4, c4', c5, c5', c6, c6']

end PlanarDrift.FlowDiff
