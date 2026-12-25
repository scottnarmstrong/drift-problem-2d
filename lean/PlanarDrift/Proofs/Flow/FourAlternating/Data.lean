module

public import PlanarDrift.Proofs.Flow.CouplingB.KitMean
public import PlanarDrift.Proofs.Flow.Diffusivity.Level
public import PlanarDrift.Proofs.Flow.FourAlternating.Chain

/-! For `Flow.FourAlternating.Stmt` (§7.6): the functionals and the data of `secondMoment`.
In the datum `|x|² + 2 (s+v)·x`, with the corrected functions, only `2 s·x` is in the leading part;
the rest is smaller by a factor `1+|s|`. The first moments have no leading part. -/

public section

open MeasureTheory Set
open PlanarDrift.FlowBonds (osc_add_le osc_le_norm osc_nonneg)
open PlanarDrift.FlowSeries (latticePoint_add norm_coord_le)

namespace PlanarDrift.FourAlt

open CouplingB FlowDiff

variable {G ε K K' : ℝ} {ℓ : ℕ} {Rm Rm' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {T : LocalSpace ℓ →L[ℝ] SourceSpace}

/-- `1 + |s|` times the relative error. -/
theorem errors_le (hε : 0 ≤ ε) (hK : 1 ≤ K) (hℓ : 1 ≤ (ℓ : ℝ)) (s : Fin 2 → ℤ) :
    ε ≤ relErr (2 * (ε * K)) ℓ s ∧ (K ^ 2)⁻¹ ≤ rate K s ∧
      1 ≤ (1 + ‖latticePoint s‖) * relErr (2 * (ε * K)) ℓ s := by
  have hn : 0 < 1 + ‖latticePoint s‖ := by positivity
  have hd : 0 ≤ 11 * (ℓ : ℝ) / (1 + ‖latticePoint s‖) := by positivity
  have h1 : ε ≤ ε * K := le_mul_of_one_le_right hε hK
  refine ⟨by rw [relErr]; linarith, ?_, ?_⟩
  · rw [rate]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith [norm_nonneg (latticePoint s)]))
  · rw [relErr, mul_add, mul_div_cancel₀ _ hn.ne']
    have : 0 ≤ (1 + ‖latticePoint s‖) * (2 * (ε * K)) := by positivity
    linarith

theorem osc_two (f g : Fin 2 → ℝ) (v : Fin 2 → LocalSpace ℓ) {N B : ℝ} (hN : ∀ i, |f i| ≤ N)
    (hB : ∀ i, (v i).osc ≤ B) (hg : ∀ i, g i = 2 * f i) : (∑ i, g i • v i).osc ≤ 4 * (N * B) := by
  have h0 : 0 ≤ N := (abs_nonneg _).trans (hN 0)
  have h (i : Fin 2) : (g i • v i).osc ≤ 2 * (N * B) := by
    refine (FlowBonds.osc_smul_le _ _).trans ?_
    rw [hg, abs_mul, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hN i) (hB i) (osc_nonneg _) h0) zero_le_two
  rw [Fin.sum_univ_two]
  linarith [osc_add_le (g 0 • v 0) (g 1 • v 1), h 0, h 1]

/-- The datum of the second moments. -/
@[expose] noncomputable def momentDatum (K : ℝ)
    (Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) (s v : Fin 2 → ℤ) : LocalSpace ℓ :=
  squareHat K Rm T + ∑ i, (2 * ((s + v) i : ℝ)) • linearHat K Rm T i

/-- The datum minus its leading part. -/
theorem osc_datum_sub_le (hG : 1 ≤ G) (hℓG : (ℓ : ℝ) ≤ G)
    (hq : (squareHat K Rm T).osc ≤ G) (hl : ∀ i, (linearHat K Rm T i).osc ≤ G)
    {e : ℝ} (he : ∀ i, ‖linearHat K Rm T i - LocalSpace.coord ℓ i‖ ≤ 2 * (G * e))
    {s v : Fin 2 → ℤ} (hv : ‖v‖ ≤ ℓ) :
    (momentDatum K Rm T s v - altDatum ℓ s).osc ≤
      5 * G ^ 2 + 8 * (‖latticePoint s‖ * (G * e)) := by
  have e1 : momentDatum K Rm T s v - altDatum ℓ s = squareHat K Rm T +
      (∑ i, (2 * (v i : ℝ)) • linearHat K Rm T i +
        ∑ i, (2 * (s i : ℝ)) • (linearHat K Rm T i - LocalSpace.coord ℓ i)) := by
    simp only [momentDatum, altDatum, Fin.sum_univ_two, Pi.add_apply, Int.cast_add]
    module
  have h1 := osc_two (fun i => (v i : ℝ)) _ (linearHat K Rm T) (N := G) (fun i => by
    have h2 := (norm_le_pi_norm v i).trans hv
    rw [Int.norm_eq_abs] at h2
    exact h2.trans hℓG) hl fun i => rfl
  have h2 := osc_two (fun i => (s i : ℝ)) _ (fun i => linearHat K Rm T i - LocalSpace.coord ℓ i)
    (fun i => abs_int_le' s i) (fun i => (osc_le_norm _).trans (he i)) fun i => rfl
  rw [e1]
  have h3 := osc_add_le (squareHat K Rm T) (∑ i, (2 * (v i : ℝ)) • linearHat K Rm T i +
        ∑ i, (2 * (s i : ℝ)) • (linearHat K Rm T i - LocalSpace.coord ℓ i))
  have h4 := osc_add_le (∑ i, (2 * (v i : ℝ)) • linearHat K Rm T i)
        (∑ i, (2 * (s i : ℝ)) • (linearHat K Rm T i - LocalSpace.coord ℓ i))
  have h5 : G ≤ G ^ 2 := le_self_pow₀ hG two_ne_zero
  linarith

theorem norm_shift_le (hG : 1 ≤ G) (hℓG : (ℓ : ℝ) ≤ G) (s : Fin 2 → ℤ) {v : Fin 2 → ℤ}
    (hv : ‖v‖ ≤ ℓ) : 1 + ‖latticePoint (s + v)‖ ≤ 3 * G * (1 + ‖latticePoint s‖) := by
  have h1 := norm_add_le (latticePoint s) (latticePoint v)
  rw [← latticePoint_add] at h1
  have h2 := norm_lattice_le v
  have h3 := mul_le_mul_of_nonneg_right hG (norm_nonneg (latticePoint s))
  nlinarith [norm_nonneg (latticePoint s)]

theorem oscVec_datum (h : Levels G ε K K' ℓ Rm Rm' T) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (he : ∀ i, ‖linearHat K Rm T i - LocalSpace.coord ℓ i‖ ≤ 2 * (G * ε))
    (he' : ∀ i, ‖linearHat K' Rm' T i - LocalSpace.coord ℓ i‖ ≤ 2 * (G * ε))
    (s : Fin 2 → ℤ) {v : Fin 2 → ℤ} (hv : ‖v‖ ≤ ℓ) :
    OscVec (15 * G ^ 2 * (1 + ‖latticePoint s‖)) (relErr (2 * (ε * K)) ℓ s) (rate K s)
      (momentDatum K Rm T s v) (momentDatum K' Rm' T s v) (altDatum ℓ s) (altDatum ℓ s) := by
  have hG := h.fst.one_le
  have hG0 : 0 < G := by linarith
  have hℓG := h.fst.side
  obtain ⟨d1, d2, d3⟩ := errors_le hε h.fst.length h.fst.one_le_side s
  have hs := norm_shift_le hG hℓG s hv
  have hs0 := norm_nonneg (latticePoint s)
  set n := 1 + ‖latticePoint s‖ with hn
  set δ := relErr (2 * (ε * K)) ℓ s
  set ρ := rate K s
  set θ := (K ^ 2)⁻¹
  have hθ : 0 ≤ θ := by positivity
  have hn1 : 1 ≤ n := by linarith
  have hδ := hε.trans d1
  have hρ := hθ.trans d2
  have hGG : G ≤ G ^ 2 := le_self_pow₀ hG two_ne_zero
  have v1 : 5 * G * (1 + ‖latticePoint (s + v)‖) ≤ 15 * G ^ 2 * n := by
    calc _ ≤ 5 * G * (3 * G * n) := by gcongr
      _ = _ := by ring
  have v2 : (altDatum ℓ s).osc ≤ 15 * G ^ 2 * n := by
    have h1 := osc_two (fun i => (s i : ℝ)) _ (LocalSpace.coord ℓ) (fun i => abs_int_le' s i)
      (fun i => (osc_le_norm _).trans (norm_coord_le (by linarith [h.fst.one_le_side]) i))
      fun i => rfl
    refine h1.trans ?_
    calc 4 * (‖latticePoint s‖ * (2 * (ℓ : ℝ))) ≤ 4 * (n * (2 * G ^ 2)) := by
          gcongr
          · exact hn.symm ▸ le_add_of_nonneg_left zero_le_one
          · linarith
      _ ≤ _ := by nlinarith [mul_pos (pow_pos hG0 2) (by linarith : 0 < n)]
  have v3 : 5 * G ^ 2 + 8 * (‖latticePoint s‖ * (G * ε)) ≤ 15 * G ^ 2 * n * δ := by
    have c1 : 5 * G ^ 2 ≤ 5 * G ^ 2 * (n * δ) := le_mul_of_one_le_right (by positivity) d3
    have c2 : ‖latticePoint s‖ * (G * ε) ≤ n * (G ^ 2 * δ) := by
      gcongr
      linarith
    have c3 : 0 ≤ G ^ 2 * n * δ := by positivity
    linarith
  have v4 : (momentDatum K' Rm' T s v - momentDatum K Rm T s v).osc ≤
      13 * G ^ 2 * n * (ε * θ) := by
    have e1 : momentDatum K' Rm' T s v - momentDatum K Rm T s v =
        (squareHat K' Rm' T - squareHat K Rm T) +
          ∑ i, (2 * ((s + v) i : ℝ)) • (linearHat K' Rm' T i - linearHat K Rm T i) := by
      simp only [momentDatum, Fin.sum_univ_two]
      module
    have h1 := osc_two (fun i => ((s + v) i : ℝ)) _
      (fun i => linearHat K' Rm' T i - linearHat K Rm T i) (N := 3 * G * n)
      (fun i => (abs_int_le' (s + v) i).trans (by linarith)) h.linear fun i => rfl
    rw [e1]
    refine (osc_add_le _ _).trans ((add_le_add h.square h1).trans ?_)
    have h2 : G * (ε * θ) ≤ G ^ 2 * n * (ε * θ) := by
      gcongr
      exact hGG.trans (le_mul_of_one_le_right (by positivity) hn1)
    linarith
  refine ⟨(h.fst.osc_datum_le (s + v)).trans v1, (h.snd.osc_datum_le (s + v)).trans v1, v2, v2,
    (osc_datum_sub_le hG hℓG h.fst.square h.fst.linear he hv).trans v3,
    (osc_datum_sub_le hG hℓG h.snd.square h.snd.linear he' hv).trans v3, v4.trans ?_, ?_, ?_⟩
  · calc _ ≤ 15 * G ^ 2 * n * (1 * ρ) := by gcongr; norm_num
      _ = _ := by ring
  · rw [sub_self]
    exact ((osc_le_norm _).trans_eq norm_zero).trans (by positivity)
  · rw [sub_sub_sub_cancel_right]
    refine v4.trans ?_
    calc _ ≤ 15 * G ^ 2 * n * (δ * ρ) := by gcongr; norm_num
      _ = _ := by ring

theorem oscVec_linear (h : Levels G ε K K' ℓ Rm Rm' T) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (he : ∀ i, ‖linearHat K Rm T i - LocalSpace.coord ℓ i‖ ≤ 2 * (G * ε))
    (he' : ∀ i, ‖linearHat K' Rm' T i - LocalSpace.coord ℓ i‖ ≤ 2 * (G * ε))
    (s : Fin 2 → ℤ) (i : Fin 2) :
    OscVec (2 * G) (relErr (2 * (ε * K)) ℓ s) (rate K s)
      (linearHat K Rm T i) (linearHat K' Rm' T i) (LocalSpace.coord ℓ i)
      (LocalSpace.coord ℓ i) := by
  have hG := h.fst.one_le
  have hG0 : 0 < G := by linarith
  obtain ⟨d1, d2, -⟩ := errors_le hε h.fst.length h.fst.one_le_side s
  have hδ := hε.trans d1
  have hθ : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have hρ := hθ.trans d2
  have hc : (LocalSpace.coord (ℓ : ℝ) i).osc ≤ 2 * G := (osc_le_norm _).trans
    ((norm_coord_le (by linarith [h.fst.one_le_side]) i).trans (by linarith [h.fst.side]))
  have e1 : 2 * (G * ε) ≤ 2 * G * relErr (2 * (ε * K)) ℓ s := by
    rw [← mul_assoc]; gcongr
  refine ⟨(h.fst.linear i).trans (by linarith), (h.snd.linear i).trans (by linarith), hc, hc,
    (osc_le_norm _).trans ((he i).trans e1), (osc_le_norm _).trans ((he' i).trans e1),
    (h.linear i).trans ?_, ?_, ?_⟩
  · calc _ ≤ 2 * G * 1 * rate K s := by gcongr; linarith
      _ = _ := by ring
  · rw [sub_self]
    exact ((osc_le_norm _).trans_eq norm_zero).trans (by positivity)
  · rw [sub_sub_sub_cancel_right]
    refine (h.linear i).trans ?_
    gcongr
    linarith

/-- The functional of the first moments has no leading part: without the factor `1+|s|` it is of
the order of the error. -/
theorem approx_moment (h : Levels G ε K K' ℓ Rm Rm' T) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {i : Fin 2}
    {φ φ' : SourceSpace →L[ℝ] ℝ} (hφ : ∀ u, φ u = momentFunctional K Rm i u)
    (hφ' : ∀ u, φ' u = momentFunctional K' Rm' i u) (s : Fin 2 → ℤ) :
    Approx (G * (1 + ‖latticePoint s‖)) (relErr (2 * (ε * K)) ℓ s) (rate K s) φ φ' 0 0 := by
  have hG := h.fst.one_le
  have hG0 : 0 < G := by linarith
  obtain ⟨d1, d2, d3⟩ := errors_le hε h.fst.length h.fst.one_le_side s
  have hs0 := norm_nonneg (latticePoint s)
  set n := 1 + ‖latticePoint s‖ with hn
  have hn1 : 1 ≤ n := by linarith
  set δ := relErr (2 * (ε * K)) ℓ s
  set ρ := rate K s
  have hδ := hε.trans d1
  have hθ : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have hρ := hθ.trans d2
  have n1 : ‖φ‖ ≤ G := ContinuousLinearMap.opNorm_le_bound _ hG0.le fun u => by
    rw [hφ]; exact h.fst.psi_moment i u
  have n2 : ‖φ'‖ ≤ G := ContinuousLinearMap.opNorm_le_bound _ hG0.le fun u => by
    rw [hφ']; exact h.snd.psi_moment i u
  have n3 : ‖φ' - φ‖ ≤ G * ε * (K ^ 2)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
      rw [sub_apply, hφ, hφ']; exact h.psi_moment i u
  have g1 : G ≤ G * n := le_mul_of_one_le_right hG0.le hn1
  have g2 : G ≤ G * n * δ := by rw [mul_assoc]; exact le_mul_of_one_le_right hG0.le d3
  have g3 : G * ε * (K ^ 2)⁻¹ ≤ G * ρ := by
    calc _ ≤ G * 1 * ρ := by gcongr
      _ = _ := by ring
  have hz : ‖(0 : SourceSpace →L[ℝ] ℝ)‖ = 0 := norm_zero
  refine ⟨n1.trans g1, n2.trans g1, ?_, ?_, ?_, ?_, n3.trans (g3.trans (by gcongr)), ?_, ?_⟩
  · rw [hz]; positivity
  · rw [hz]; positivity
  · rw [sub_zero]; exact n1.trans g2
  · rw [sub_zero]; exact n2.trans g2
  · rw [sub_zero, hz]; positivity
  · rw [sub_zero, sub_zero]; exact n3.trans (g3.trans (by gcongr))

end PlanarDrift.FourAlt
