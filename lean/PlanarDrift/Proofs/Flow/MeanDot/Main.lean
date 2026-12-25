module

public import PlanarDrift.Proofs.Flow.MeanDot.Even
public import PlanarDrift.Proofs.Flow.MeanDot.Free
public import PlanarDrift.Proofs.Flow.Bonds.Scale
public import PlanarDrift.Proofs.Flow.Bonds.Born
public import PlanarDrift.Proofs.Flow.Bonds.FreeBond
public import PlanarDrift.Proofs.Flow.Series.Data
public import PlanarDrift.Proofs.Flow.Space.Maps

/-! `Flow.MeanDot.Stmt`, the third bound of Lemma 7.6 (i) and (ii), §7.3, for differences.
The proof is that of `docs/mean-resolvent.md`, table, rows 2–5, with the weights
`e^{-κ|x|/(K'+ℓ)}`. -/

public section

open MeasureTheory Set

namespace PlanarDrift.FlowMeanDot

open FlowBonds

/-- The data of the table for the bonds of the statement. -/
theorem dot_of {B F σ K K' A C C₀ : ℝ} {ℓ : ℕ}
    {R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {ρ : SourceSpace →L[ℝ] SourceSpace}
    {I : SourceSpace →L[ℝ] ℝ} (hB : Flow.SpaceBasic.Stmt)
    (hK : 1 ≤ K) (hKK : K ≤ K') (hℓ : 3 ≤ ℓ) (hfree : Free B σ K K' ℓ R R')
    (hR : IsFreeBond σ K ℓ R) (hR' : IsFreeBond σ K' ℓ R') (hT : IsMeanCorrection ℓ A T)
    (hs : IsReflection s ρ) (hI : ∀ u, I u = u.integral) (hI' : ‖I‖ ≤ 9)
    (hC : ∀ j, (∀ x, |slopeOne σ K ℓ j x| ≤ C ∧ |slopeTwo σ K K' ℓ j x| ≤ C) ∧
      ∀ x y, |slopeOne σ K ℓ j (x - y) - slopeOne σ K ℓ j (-y)| ≤
          C * ℓ * size x * ((size (x - y))⁻¹ * (size y)⁻¹) ∧
        |slopeTwo σ K K' ℓ j (x - y) - slopeTwo σ K K' ℓ j (-y)| ≤
          C * ℓ * (1 + Real.log K') * (K ^ 2)⁻¹ * size x)
    (hC₀ : SumConst C₀) (hA : 0 ≤ A) (hF9 : 9 ≤ F) (hFC : C₀ ≤ F) (hFB : 10 * B * ℓ ≤ F)
    (hFs : C * ℓ * (1 + Real.log K') ≤ F) (hFs' : C * ℓ ≤ F) (hFM : K' + ℓ ≤ F * K)
    (hFl : Real.log (2 * (K' + ℓ)) ≤ F) (hsmall : 8 * F ^ 5 * (A * K) ≤ 1 / 2) :
    Dot F K (K' + ℓ) A I ρ T R R' (fun x => (1 - (K ^ 2)⁻¹) • R x)
      (fun x => (1 - (K' ^ 2)⁻¹) • R' x - (1 - (K ^ 2)⁻¹) • R x)
      (meanBond (1 - (K ^ 2)⁻¹) R T) (meanBond (1 - (K' ^ 2)⁻¹) R' T)
      (slopeOne σ K ℓ) (slopeTwo σ K K' ℓ) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hK' := hK.trans hKK
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hB1 := hfree.B_ge
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hF0 : 0 < F := (by norm_num : (0 : ℝ) < 9).trans_le hF9
  have hM := side_pos hK hKK ℓ
  have hBF : 2 * B ≤ F := by
    linarith only [mul_le_mul_of_nonneg_left hℓ' hB0, hFB, hB0]
  have hBF' : B ≤ F := by linarith only [hBF, hB0]
  have hk : 0 ≤ (K ^ 2)⁻¹ := by positivity
  obtain ⟨g0, g1⟩ := gamma_mem hK
  obtain ⟨g0', g1'⟩ := gamma_mem hK'
  have w := weight_nonneg
  have c0 := hC₀.one_le
  -- the two Neumann series
  have small : ∀ M : ℝ, 0 ≤ M → M ≤ K' + ℓ → B * A * (C₀ * M) ≤ 1 / 2 := fun M h0 hM => by
    calc _ ≤ F * A * (F * (F * K)) := mul_le_mul (mul_le_mul_of_nonneg_right hBF' hA)
          (mul_le_mul hFC (hM.trans hFM) h0 hF0.le) (mul_nonneg (by linarith only [c0]) h0)
          (mul_nonneg hF0.le hA)
      _ = F ^ 3 * (A * K) := by ring
      _ ≤ F ^ 5 * (A * K) := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith only [hF9]) (by norm_num)) (mul_nonneg hA hK0.le)
      _ ≤ _ := by
        have : 0 ≤ F ^ 5 * (A * K) := by positivity
        linarith only [this, hsmall]
  have n1 : Small (1 - (K ^ 2)⁻¹) B A (K + ℓ) C₀ R T :=
    ⟨hfree.bond, hT.norm_le, hT.one, g0, g1, hB0, hA,
      hK.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)), hC₀.conv,
      small _ (add_nonneg hK0.le (Nat.cast_nonneg _)) (add_le_add hKK le_rfl)⟩
  have n2 : Small (1 - (K' ^ 2)⁻¹) B A (K' + ℓ) C₀ R' T :=
    ⟨hfree.bond', hT.norm_le, hT.one, g0', g1', hB0, hA,
      hK'.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)), hC₀.conv,
      small _ (add_nonneg (zero_le_one.trans hK') (Nat.cast_nonneg _)) le_rfl⟩
  have up : ∀ {c w w' n : ℝ}, c ≤ F → 0 ≤ w → w ≤ w' → 0 ≤ n → c * w * n ≤ F * w' * n :=
    fun hc h0 hw hn => mul_le_mul_of_nonneg_right (mul_le_mul hc hw h0 hF0.le) hn
  have up' : ∀ {c w n : ℝ}, c ≤ F → 0 ≤ w → 0 ≤ n → c * w * n ≤ F * w * n :=
    fun hc hw hn => up hc hw le_rfl hn
  -- parity
  have zero : ∀ u, ρ u = -u → u.integral = 0 := fun u hu => by
    have h1 := hs.integral_ρ u
    rw [hu, ← hI, ← hI, map_neg] at h1
    rw [← hI]; linarith only [h1]
  have par : ∀ (Q : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ),
      (∀ x u, Q (-x) (ρ u) = s (Q x u)) → ∀ u, ρ u = u → ∀ y,
        I (T (Q (-y) u)) = I (T (Q y u)) := fun Q hQ u hu y => by
    have h1 := hQ y u
    rw [hu] at h1
    rw [h1, hs.T_s hB hT, hI, hI, hs.integral_ρ]
  have eqn : ∀ {γ M : ℝ} {S : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ},
      Small γ B A M C₀ S T → ∀ x u, HasSum (fun y => (γ • S (x - y)) (T (meanBond γ S T y u)))
        (meanBond γ S T x u - S x u) := fun hS x u =>
    (hS.equation_left x).mapL (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) u)
  refine
    { F_ge := le_trans (by norm_num) hF9
      K_ge := hK
      K_le := hKK.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      M_le := hFM
      log_le := hFl
      sums := ⟨C₀, hFC, hC₀⟩
      a_nonneg := hA
      small := hsmall
      T_le := fun v => (norm_apply_le_osc T hT.one v).trans
        (mul_le_mul_of_nonneg_right hT.norm_le (osc_nonneg v))
      I_le := fun v => (I.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hI'.trans hF9) (norm_nonneg v))
      coord_le := fun j => (osc_le_norm _).trans
        ((FlowSeries.norm_coord_le (zero_lt_three.trans_le hℓ') j).trans (by
          have h0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
          linarith only [le_mul_of_one_le_left h0 hB1, hFB, h0]))
      G_norm := fun z => ?_
      G_osc := fun z v => (hfree.G_osc hK hKK z v).trans (up' hBF' (w _ _ _ _) (norm_nonneg v))
      GH_osc := fun z v => ?_
      H_osc := fun z v => (hfree.H_osc hK hKK z v).trans ?_
      G_exp := fun z v => ?_
      H_exp := fun z v => ?_
      α_odd := fun j z => (slopes_odd σ K K' ℓ j z).1
      β_odd := fun j z => (slopes_odd σ K K' ℓ j z).2
      α_bdd := ⟨C, fun j z => ((hC j).1 z).1⟩
      β_bdd := ⟨C, fun j z => ((hC j).1 z).2⟩
      α_sub := fun x j y => (((hC j).2 x y).1).trans ?_
      β_sub := fun x j y => (((hC j).2 x y).2).trans ?_
      R_sub := fun z u => (hfree.sub z u).trans ?_
      R_sub_odd := fun z u hu => (hfree.sub_zero_integral hK hKK hℓ z (zero u hu)).trans ?_
      R_odd := fun z u hu => (hfree.zero_integral hK hKK hℓ z (zero u hu)).trans
        (up' hFB (w _ _ _ _) (norm_nonneg u))
      eq := eqn n1
      eq' := fun x u => hasSum_congr' (eqn n2 x u) fun y => by rw [add_sub_cancel]
      P_osc := fun z u => (n1.isBond_mean.osc_le z u).trans (up hBF (w _ _ _ _)
        (weight_mono le_rfl (by norm_num) le_rfl (by positivity) (add_le_add hKK le_rfl) z)
        (norm_nonneg u))
      P'_osc := fun z u => (n2.isBond_mean.osc_le z u).trans
        (up' hBF (w _ _ _ _) (norm_nonneg u))
      even := par _ (mean_reflect (hs.free hB hℓ hR) (hs.T_s hB hT) n1.summable_inner
        n1.summable_born)
      even' := par _ (mean_reflect (hs.free hB hℓ hR') (hs.T_s hB hT) n2.summable_inner
        n2.summable_born) }
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg g0]
    refine (mul_le_of_le_one_left (norm_nonneg _) g1).trans ((hfree.bond.norm_le z).trans ?_)
    exact (mul_le_of_le_one_right hB0 (weight_le_one (by norm_num) (by positivity) z)).trans hBF'
  · rw [add_sub_cancel]
    exact osc_smul_le_of (by rwa [abs_of_nonneg g0']) ((hfree.bond'.osc_le z v).trans
      (up' hBF' (w _ _ _ _) (norm_nonneg v)))
  · exact mul_le_mul_of_nonneg_right
      (up' hBF hk (mul_nonneg (size_pos z).le (w _ _ _ _))) (norm_nonneg v)
  · rw [hI]
    exact (hfree.G_exp hK hKK hℓ z v).trans (up' hFB (w _ _ _ _) (norm_nonneg v))
  · rw [hI]
    exact (hfree.H_exp hK hKK hℓ z v).trans
      (mul_le_mul_of_nonneg_right (up' hFB hk (w _ _ _ _)) (norm_nonneg v))
  · exact up' hFs' (size_pos x).le
      (mul_nonneg (inv_nonneg.2 (size_pos _).le) (inv_nonneg.2 (size_pos _).le))
  · exact up' hFs hk (size_pos x).le
  · have h2 : Bg.weight 0 (1 / 4) (K' + ℓ) z ≤ Bg.weight 0 (1 / 10) (K' + ℓ) z :=
      weight_mono le_rfl (by norm_num) (by norm_num) hM le_rfl z
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hBF' hk)
      (mul_le_mul_of_nonneg_left h2 (size_pos z).le) (mul_nonneg (size_pos z).le (w _ _ _ _))
      (mul_nonneg hF0.le hk)) (norm_nonneg u)
  · exact mul_le_mul_of_nonneg_right (up' hFB hk (w _ _ _ _)) (norm_nonneg u)

end PlanarDrift.FlowMeanDot

namespace PlanarDrift

open FlowBonds FlowMeanDot in
/-- Lemma 7.6 and Lemma 7.6 (ii) (third bound), §7.3, for differences. -/
theorem Flow.MeanDot.proof : Flow.MeanDot.Stmt := by
  intro L
  have hB := Flow.SpaceBasic.proof
  have hM := Flow.SpaceMaps.proof
  have hF := Flow.FreeBond.proof_of hB hM
  obtain ⟨Cf, hCf⟩ := exists_free hF
  obtain ⟨Cs, hCs1, hCs⟩ := exists_slopes
  obtain ⟨C₀, hC₀⟩ := exists_sumConst
  obtain ⟨I, hI, hI'⟩ := exists_integralCLM
  set D₀ : ℕ := Cf + 40 + ⌈Cs⌉₊ + ⌈C₀⌉₊ with hD
  set N : ℕ := Cf + 6 with hN
  obtain ⟨C, g₀, Z, hg₀, hZ⟩ := exists_scale L D₀ (6 * N + 2)
  refine ⟨C, g₀, hg₀, fun g σ K K' A ℓ R R' T hg h hT x u => ?_⟩
  obtain ⟨d, hlogs, hsm⟩ := hZ g σ K A ℓ hg h.range
  obtain ⟨d', -, -⟩ := hZ g σ K' A ℓ hg h.range'
  have hK := h.range.length_mem.1
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hKK := h.le
  have hℓ := h.range.three_le
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hσ := h.range.sigma_mem
  have hA := h.range.size_nonneg
  have hg1 := h.range.g_mem.1
  set ε := g ^ (49 / 100 : ℝ) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hg1 _
  set z := Z g with hz
  have hDr : (D₀ : ℝ) = Cf + 40 + ⌈Cs⌉₊ + ⌈C₀⌉₊ := by push_cast [hD]; ring
  have r1 : (0 : ℝ) ≤ Cf := Nat.cast_nonneg _
  have r2 : (0 : ℝ) ≤ ⌈Cs⌉₊ := Nat.cast_nonneg _
  have r3 : (0 : ℝ) ≤ ⌈C₀⌉₊ := Nat.cast_nonneg _
  have hD1 := d.const_le
  have z40 : 40 ≤ z := by linarith only [hD1, hDr, r1, r2, r3]
  have zf : (Cf : ℝ) ≤ z := by linarith only [hD1, hDr, r2, r3]
  have zs : Cs ≤ z := by linarith only [hD1, hDr, r1, r3, Nat.le_ceil Cs]
  have zc : C₀ ≤ z := by linarith only [hD1, hDr, r1, r2, Nat.le_ceil C₀]
  have z1 : 1 ≤ z := le_trans (by norm_num) z40
  have z0 : 0 < z := zero_lt_one.trans_le z1
  have zl : (ℓ : ℝ) ≤ z := d.side_le
  have hl : 0 ≤ Real.log K' := Real.log_nonneg (hK.trans hKK)
  have pw : ∀ {m n : ℕ}, m ≤ n → z ^ m ≤ z ^ n := fun hmn => pow_le_pow_right₀ z1 hmn
  set F := z ^ N with hF'
  have F0 : 0 < F := by positivity
  have F2 : z ^ 3 ≤ F := pw (by omega)
  have F1 : z ≤ F := by simpa using pw (show 1 ≤ N by omega)
  have F1' : 1 ≤ F := z1.trans F1
  -- the free bonds
  have hfree : Free (z ^ (Cf + 2)) σ K K' ℓ R R' := by
    refine hCf _ σ K K' ℓ R R' hσ hK hKK h.le_two hℓ h.free h.free' (one_le_pow₀ z1) ?_
    calc _ ≤ z * z ^ Cf * z := mul_le_mul
          (mul_le_mul zf (pow_le_pow_left₀ (Nat.cast_nonneg _) zl _) (by positivity) z0.le)
          d'.log_le (by linarith only [hl]) (by positivity)
      _ = _ := by ring
  obtain ⟨s, ρ, hs⟩ := exists_reflection hM hℓ
  have hAK : A * K ≤ z * (ε * K) :=
    (mul_le_mul_of_nonneg_right d.size_le hK0.le).trans_eq (by ring)
  have hεK : 0 ≤ ε * K := by positivity
  have hsmall : 8 * F ^ 5 * (A * K) ≤ 1 / 2 := by
    have h1 : 16 * (F ^ 5 * z) ≤ z ^ (6 * N + 2) := by
      calc _ ≤ z * (F ^ 5 * z) :=
            mul_le_mul_of_nonneg_right (by linarith only [z40]) (by positivity)
        _ = z ^ (5 * N + 2) := by rw [hF', ← pow_mul]; ring
        _ ≤ _ := pw (by omega)
    have h2 := (mul_le_mul_of_nonneg_right h1 hεK).trans hsm
    calc _ ≤ 8 * F ^ 5 * (z * (ε * K)) := mul_le_mul_of_nonneg_left hAK (by positivity)
      _ ≤ _ := by linarith only [h2]
  have key := dot_of (I := I) (F := F) (C := Cs) hB hK hKK hℓ hfree h.free h.free' hT hs hI hI'
    (fun j => hCs σ K K' ℓ j hσ hK hKK hℓ) hC₀ hA
    ((by norm_num : (9 : ℝ) ≤ 40).trans (z40.trans F1)) (zc.trans F1) ?_ ?_ ?_ ?_
    (d'.log_sum_le.trans F1) hsmall
  · -- the decomposition of the source
    set v : SourceSpace := (1 / 2 : ℝ) • (u + ρ u) with hv
    set w : SourceSpace := (1 / 2 : ℝ) • (u - ρ u) with hw
    have huvw : v + w = u := by rw [hv, hw]; module
    have e1 : ρ v = v := by rw [hv, map_smul, map_add, hs.ρ_ρ hB, add_comm]
    have e2 : ρ w = -w := by rw [hw, map_smul, map_sub, hs.ρ_ρ hB]; module
    have nr := hs.norm_ρ u
    have n1 : ‖v‖ ≤ ‖u‖ := by
      rw [hv, norm_smul]
      have := norm_add_le u (ρ u)
      norm_num; linarith only [this, nr]
    have n2 : ‖w‖ ≤ ‖u‖ := by
      rw [hw, norm_smul]
      have := norm_sub_le u (ρ u)
      norm_num; linarith only [this, nr]
    have b := key.bounds x v w ‖u‖ e1 e2 n1 n2
    rw [huvw] at b
    have b' := key.R_sub x u
    set W := size x * Bg.weight 0 (1 / 10) (K' + ℓ) x with hW
    have hW0 : 0 ≤ W := mul_nonneg (size_pos x).le (weight_nonneg _ _ _ _)
    change _ ≤ logs C g * (K ^ 2)⁻¹ * W * ‖u‖ ∧ _ ≤ logs C g * (ε * K) * (K ^ 2)⁻¹ * W * ‖u‖
    have hF7 : 38 * F ^ 6 * z ≤ z ^ (6 * N + 2) := by
      calc _ ≤ z * F ^ 6 * z := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [z40]) (by positivity)) z0.le
        _ = _ := by rw [hF', ← pow_mul]; ring
    have c1 : 38 * F ^ 6 * (A * K) ≤ z ^ (6 * N + 2) * (ε * K) := by
      calc _ ≤ 38 * F ^ 6 * (z * (ε * K)) := mul_le_mul_of_nonneg_left hAK (by positivity)
        _ = 38 * F ^ 6 * z * (ε * K) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hF7 hεK
    have hp : 0 ≤ (K ^ 2)⁻¹ * W * ‖u‖ :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg K)) hW0) (norm_nonneg u)
    constructor
    · have e : meanBond (1 - (K' ^ 2)⁻¹) R' T x u - meanBond (1 - (K ^ 2)⁻¹) R T x u =
          ((meanBond (1 - (K' ^ 2)⁻¹) R' T x u - R' x u) -
            (meanBond (1 - (K ^ 2)⁻¹) R T x u - R x u)) + (R' x u - R x u) := by abel
      rw [e]
      refine (osc_add_le _ _).trans ((add_le_add b b').trans ?_)
      have c2 : 38 * F ^ 6 * (A * K) + F ≤ logs C g := by
        have h1 : 1 + F ≤ z * F := by
          linarith only [mul_le_mul_of_nonneg_right z40 F0.le, F1']
        have h2 : z * F ≤ z ^ (6 * N + 2) := by
          calc _ = z ^ (N + 1) := by rw [hF']; ring
            _ ≤ _ := pw (by omega)
        linarith only [c1.trans hsm, h1, h2, hlogs]
      calc _ = (38 * F ^ 6 * (A * K) + F) * ((K ^ 2)⁻¹ * W * ‖u‖) := by ring
        _ ≤ logs C g * ((K ^ 2)⁻¹ * W * ‖u‖) := mul_le_mul_of_nonneg_right c2 hp
        _ = _ := by ring
    · refine b.trans ?_
      calc _ ≤ logs C g * (ε * K) * ((K ^ 2)⁻¹ * W * ‖u‖) := by
            refine mul_le_mul_of_nonneg_right (c1.trans ?_) hp
            exact mul_le_mul_of_nonneg_right hlogs hεK
        _ = _ := by ring
  · calc _ ≤ z * z ^ (Cf + 2) * z := mul_le_mul
          (mul_le_mul_of_nonneg_right (by linarith only [z40]) (by positivity)) zl
          (Nat.cast_nonneg _) (by positivity)
      _ = z ^ (Cf + 4) := by ring
      _ ≤ _ := pw (by omega)
  · calc _ ≤ z * z * z := mul_le_mul (mul_le_mul zs zl (Nat.cast_nonneg _) z0.le) d'.log_le
          (by linarith only [hl]) (mul_nonneg z0.le z0.le)
      _ = z ^ 3 := by ring
      _ ≤ _ := F2
  · calc _ ≤ z * z := mul_le_mul zs zl (Nat.cast_nonneg _) z0.le
      _ = z ^ 2 := by ring
      _ ≤ _ := pw (by omega)
  · calc _ ≤ z * K' := d'.sum_le
      _ ≤ z * (z * K) := mul_le_mul_of_nonneg_left
          (h.le_two.trans (mul_le_mul_of_nonneg_right (by linarith only [z40]) hK0.le)) z0.le
      _ = z ^ 2 * K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pw (by omega)) hK0.le

end PlanarDrift
