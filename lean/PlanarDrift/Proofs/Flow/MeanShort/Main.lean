module

public import PlanarDrift.Proofs.Flow.MeanShort.Parity
public import PlanarDrift.Proofs.Flow.MeanShort.FreePair
public import PlanarDrift.Proofs.Flow.Bonds.Scale
public import PlanarDrift.Proofs.Flow.Bonds.BornRight
public import PlanarDrift.Proofs.Flow.Series.Data
public import PlanarDrift.Proofs.Flow.Space.Maps
public import PlanarDrift.Statements.Flow.ThreeShort

/-! `Flow.MeanShort.Stmt`, the third bound of Lemma 7.6 (ii) for short bonds, §7.3
(`docs/mean-resolvent.md`, second part). The proof gives the bound `Λ ε K⁻²`, without the
term `(εK)³` of the statement. -/

public section

open MeasureTheory Set

namespace PlanarDrift.FlowMeanShort

open FlowBonds FlowMeanDot

section series

variable {ℓ : ℕ} {γ B A M C₀ : ℝ} {S : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {T : LocalSpace ℓ →L[ℝ] SourceSpace}

/-- The equation with the free bond on the left. -/
private theorem eq_left (h : Small γ B A M C₀ S T) (x : Fin 2 → ℤ) (u : SourceSpace) :
    HasSum (fun y => S (x - y) (T ((γ • meanBond γ S T y) u))) (meanBond γ S T x u - S x u) :=
  hasSum_congr' ((h.equation_left x).mapL (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) u))
    fun y => by simp

private theorem eq_left' (h : Small γ B A M C₀ S T) (x : Fin 2 → ℤ) (u : SourceSpace) :
    HasSum (fun y => (γ • S (x - y)) (T ((γ • meanBond γ S T y) u)))
      ((γ • (meanBond γ S T x - S x)) u) := by
  rw [smul_apply, sub_apply]
  exact hasSum_congr' ((eq_left h x u).const_smul γ) fun y => by rw [smul_apply]

/-- The equation with the free bond on the right. -/
private theorem eq_right (h : Small γ B A M C₀ S T) (x : Fin 2 → ℤ) (u : SourceSpace) :
    HasSum (fun y => (γ • meanBond γ S T (x - y)) (T (S y u))) (meanBond γ S T x u - S x u) :=
  hasSum_congr' ((h.equation_right x).mapL (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) u))
    fun y => by simp

private theorem init_le (h : Small γ B A M C₀ S T) {M' : ℝ} (hM : M ≤ M') (z : Fin 2 → ℤ)
    (u : SourceSpace) : ((γ • (meanBond γ S T z - S z)) u).osc ≤
      B * Bg.weight 1 (1 / 10) M' z * ‖u‖ := by
  refine osc_smul_le_of (by rw [abs_of_nonneg h.nonneg]; exact h.le_one)
    ((h.isBond_mean_sub.osc_le z u).trans ?_)
  have h1 := weight_mono (a := 1) le_rfl (by norm_num) (le_refl (1 / 10 : ℝ)) h.M_pos hM z
  have h2 := h.small
  have h3 := weight_nonneg 1 (1 / 10) M z
  have h4 := h.B_nonneg
  calc _ ≤ 2 * B * (1 / 2) * Bg.weight 1 (1 / 10) M' z * ‖u‖ := by gcongr
    _ = _ := by ring

end series

/-- The two Neumann series. -/
private theorem small_of {B F σ K K' A C₀ : ℝ} {ℓ : ℕ}
    {R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    (hK : 1 ≤ K) (hKK : K ≤ K') (hfree : Free B σ K K' ℓ R R') (hT : IsMeanCorrection ℓ A T)
    (hC₀ : SumConst C₀) (hA : 0 ≤ A) (hF1 : 1 ≤ F) (hBF' : B ≤ F) (hFC : C₀ ≤ F)
    (hFM : K' + ℓ ≤ F * K) (hsmall : 200 * F ^ 12 * (A * K) ≤ 1) :
    Small (1 - (K ^ 2)⁻¹) B A (K + ℓ) C₀ R T ∧ Small (1 - (K' ^ 2)⁻¹) B A (K' + ℓ) C₀ R' T := by
  have hK0 : 0 < K := by linarith
  have hK' := hK.trans hKK
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hB0 : 0 ≤ B := by linarith [hfree.B_ge]
  have hF0 : 0 < F := by linarith
  obtain ⟨g0, g1⟩ := FlowMeanDot.gamma_mem hK
  obtain ⟨g0', g1'⟩ := FlowMeanDot.gamma_mem hK'
  have c0 := hC₀.one_le
  have small : ∀ M : ℝ, 0 ≤ M → M ≤ K' + ℓ → B * A * (C₀ * M) ≤ 1 / 2 := fun M h0 hM => by
    calc _ ≤ F * A * (F * (F * K)) := by gcongr; exact hM.trans hFM
      _ = F ^ 3 * (A * K) := by ring
      _ ≤ F ^ 12 * (A * K) := by
        gcongr
        norm_num
      _ ≤ _ := by
        have : 0 ≤ F ^ 12 * (A * K) := by positivity
        linarith
  exact ⟨⟨hfree.bond, hT.norm_le, hT.one, g0, g1, hB0, hA, by linarith, hC₀.conv,
      small _ (by linarith) (by linarith)⟩,
    ⟨hfree.bond', hT.norm_le, hT.one, g0', g1', hB0, hA, by linarith, hC₀.conv,
      small _ (by linarith) le_rfl⟩⟩

/-- The data for the bonds of the statement. -/
private theorem data_of {B F σ K K' A C₀ D : ℝ} {ℓ : ℕ}
    {R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {ρ : SourceSpace →L[ℝ] SourceSpace}
    {I : SourceSpace →L[ℝ] ℝ} (hB : Flow.SpaceBasic.Stmt)
    (hD : ∀ F₁ : ℝ, 125 * B * (ℓ : ℝ) ^ 3 ≤ F₁ → D * (ℓ : ℝ) ^ 3 * (1 + Real.log K') ≤ F₁ →
      Pair F₁ K (K' + ℓ) I ρ R R' (slo σ K ℓ) (slo σ K' ℓ) (sect σ K ℓ) (sect σ K' ℓ))
    (hK : 1 ≤ K) (hKK : K ≤ K') (hℓ : 3 ≤ ℓ) (hfree : Free B σ K K' ℓ R R')
    (hT : IsMeanCorrection ℓ A T)
    (hs : IsReflection s ρ) (hI : ∀ u, I u = u.integral) (hI' : ‖I‖ ≤ 9)
    (hC₀ : SumConst C₀) (hA : 0 ≤ A) (hF9 : 9 ≤ F) (hFC : C₀ ≤ F)
    (hFB : 2 * (125 * B * (ℓ : ℝ) ^ 3) ≤ F)
    (hFD : 2 * (D * (ℓ : ℝ) ^ 3 * (1 + Real.log K')) ≤ F) (hFM : K' + ℓ ≤ F * K)
    (hFl : Real.log (2 * (K' + ℓ)) ≤ F) (hsmall : 200 * F ^ 12 * (A * K) ≤ 1)
    (n1 : Small (1 - (K ^ 2)⁻¹) B A (K + ℓ) C₀ R T)
    (n2 : Small (1 - (K' ^ 2)⁻¹) B A (K' + ℓ) C₀ R' T) :
    Data F K (K' + ℓ) A I ρ T R R' (fun z => (1 - (K ^ 2)⁻¹) • R z)
      (fun z => (1 - (K' ^ 2)⁻¹) • R' z) (fun z => (1 - (K ^ 2)⁻¹) • meanBond (1 - (K ^ 2)⁻¹) R T z)
      (fun z => (1 - (K' ^ 2)⁻¹) • meanBond (1 - (K' ^ 2)⁻¹) R' T z)
      (fun z => (1 - (K ^ 2)⁻¹) • (meanBond (1 - (K ^ 2)⁻¹) R T z - R z))
      (fun z => (1 - (K' ^ 2)⁻¹) • (meanBond (1 - (K' ^ 2)⁻¹) R' T z - R' z))
      (slo σ K ℓ) (slo σ K' ℓ)
      (fun z j => (1 - (K ^ 2)⁻¹) * slo σ K ℓ z j) (fun z j => (1 - (K' ^ 2)⁻¹) * slo σ K' ℓ z j)
      (sect σ K ℓ) (sect σ K' ℓ) (fun z q j => (1 - (K ^ 2)⁻¹) * sect σ K ℓ z q j)
      (fun z q j => (1 - (K' ^ 2)⁻¹) * sect σ K' ℓ z q j) := by
  have hK0 : 0 < K := by linarith
  have hK' := hK.trans hKK
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hB1 := hfree.B_ge
  have hB0 : 0 ≤ B := by linarith
  have hF0 : 0 < F := by linarith
  have hF1 : 1 ≤ F := by linarith
  have hM := side_pos hK hKK ℓ
  have hM1 : 1 ≤ K' + ℓ := by linarith
  have p3 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hl0 : 0 ≤ (ℓ : ℝ) ^ 3 := by positivity
  have hBl : (ℓ : ℝ) ^ 3 ≤ B * (ℓ : ℝ) ^ 3 := le_mul_of_one_le_left hl0 hB1
  have hBB : B ≤ B * (ℓ : ℝ) ^ 3 := le_mul_of_one_le_right hB0 (by linarith)
  have hBF' : B ≤ F := by linarith
  obtain ⟨g0, g1⟩ := FlowMeanDot.gamma_mem hK
  obtain ⟨g0', g1'⟩ := FlowMeanDot.gamma_mem hK'
  have zero : ∀ u, ρ u = -u → I u = 0 := fun u hu => by
    have h1 := hs.integral_ρ u
    rw [hu, ← hI, ← hI, map_neg] at h1
    linarith
  have pG := (hD (F / 2) (by linarith) (by linarith)).smul (c := 1 - (K ^ 2)⁻¹)
    (c' := 1 - (K' ^ 2)⁻¹) (by linarith) hM (by rwa [abs_of_nonneg g0])
    (by rwa [abs_of_nonneg g0']) (FlowMeanDot.gamma_sub hK hKK)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at pG
  have hDpos := hD F (by linarith [mul_nonneg hB0 hl0]) (by
    by_contra hc
    linarith [not_le.1 hc])
  exact
    { F_ge := hF1
      a_nonneg := hA
      T_le := fun v => (norm_apply_le_osc T hT.one v).trans
        (mul_le_mul_of_nonneg_right hT.norm_le (osc_nonneg v))
      T_coord := fun j => by rw [← hs.T_s hB hT, hs.s_coord hB hℓ, map_neg]
      I_le := fun v => (I.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hI'.trans hF9) (norm_nonneg v))
      I_odd := zero
      coord_le := fun j => (osc_le_norm _).trans
        ((FlowSeries.norm_coord_le (by linarith) j).trans (by nlinarith))
      K_ge := hK
      M_ge := hM1
      M_le := hFM
      small := hsmall
      sums := sums_of hC₀ hFC hM1 hFl
      pairR := hDpos
      pairG := pG
      N_eq := fun z v => by simp only [smul_apply, sub_apply]; module
      N_eq' := fun z v => by simp only [smul_apply, sub_apply]; module
      eqU := eq_left' n1
      eqU' := eq_left' n2
      init := ⟨B, hB0, fun z u => ⟨init_le n1 (by linarith) z u, init_le n2 le_rfl z u⟩⟩ }

/-- The bound with the constant `F`. -/
theorem short_of {B F σ K K' A C₀ D : ℝ} {ℓ : ℕ}
    {R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
    {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {ρ : SourceSpace →L[ℝ] SourceSpace}
    {I : SourceSpace →L[ℝ] ℝ} (hB : Flow.SpaceBasic.Stmt)
    (hD : ∀ F₁ : ℝ, 125 * B * (ℓ : ℝ) ^ 3 ≤ F₁ → D * (ℓ : ℝ) ^ 3 * (1 + Real.log K') ≤ F₁ →
      Pair F₁ K (K' + ℓ) I ρ R R' (slo σ K ℓ) (slo σ K' ℓ) (sect σ K ℓ) (sect σ K' ℓ))
    (hK : 1 ≤ K) (hKK : K ≤ K') (hℓ : 3 ≤ ℓ) (hfree : Free B σ K K' ℓ R R')
    (hR : IsFreeBond σ K ℓ R) (hR' : IsFreeBond σ K' ℓ R') (hT : IsMeanCorrection ℓ A T)
    (hs : IsReflection s ρ) (hI : ∀ u, I u = u.integral) (hI' : ‖I‖ ≤ 9)
    (hC₀ : SumConst C₀) (hA : 0 ≤ A) (hF9 : 9 ≤ F) (hFC : C₀ ≤ F)
    (hFB : 2 * (125 * B * (ℓ : ℝ) ^ 3) ≤ F)
    (hFD : 2 * (D * (ℓ : ℝ) ^ 3 * (1 + Real.log K')) ≤ F) (hFM : K' + ℓ ≤ F * K)
    (hFl : Real.log (2 * (K' + ℓ)) ≤ F) (hsmall : 200 * F ^ 12 * (A * K) ≤ 1)
    {x : Fin 2 → ℤ} (hx : ‖x‖ ≤ ℓ) (u : SourceSpace) :
    ((meanBond (1 - (K' ^ 2)⁻¹) R' T x u - R' x u) -
        (meanBond (1 - (K ^ 2)⁻¹) R T x u - R x u)).osc ≤
      30 * F ^ 7 * (A * (K ^ 2)⁻¹ * ‖u‖) := by
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hF1 : 1 ≤ F := by linarith
  have hl0 : 1 ≤ (ℓ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hB1 := hfree.B_ge
  have hBB : B ≤ B * (ℓ : ℝ) ^ 3 := le_mul_of_one_le_right (by linarith) hl0
  have hBl : (ℓ : ℝ) ^ 3 ≤ B * (ℓ : ℝ) ^ 3 := le_mul_of_one_le_left (by linarith) hB1
  obtain ⟨n1, n2⟩ := small_of hK hKK hfree hT hC₀ hA hF1 (by linarith) hFC hFM hsmall
  have key := data_of hB hD hK hKK hℓ hfree hT hs hI hI' hC₀ hA hF9 hFC hFB hFD hFM hFl
    hsmall n1 n2
  have par : ∀ (c : ℝ) (Q : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ),
      (∀ x u, Q (-x) (ρ u) = s (Q x u)) → ∀ u, ρ u = u → ∀ y,
        I (T ((c • Q (-y)) u)) = I (T ((c • Q y) u)) := fun c Q hQ u hu y => by
    have h1 := hQ y u
    rw [hu] at h1
    simp only [smul_apply, map_smul]
    rw [h1, hs.T_s hB hT, hI, hI, hs.integral_ρ]
  have near : Near F (K' + ℓ) x := near_of hℓ (by linarith) (by linarith) hx
  -- the decomposition of the source
  set v : SourceSpace := (1 / 2 : ℝ) • (u + ρ u) with hv
  set q : SourceSpace := (1 / 2 : ℝ) • (u - ρ u) with hq
  have huvq : v + q = u := by rw [hv, hq]; module
  have e1 : ρ v = v := by rw [hv, map_smul, map_add, hs.ρ_ρ hB, add_comm]
  have e2 : ρ q = -q := by rw [hq, map_smul, map_sub, hs.ρ_ρ hB]; module
  have nr := hs.norm_ρ u
  have m1 : ‖v‖ ≤ ‖u‖ := by
    rw [hv, norm_smul]
    have := norm_add_le u (ρ u)
    norm_num; linarith
  have m2 : ‖q‖ ≤ ‖u‖ := by
    rw [hq, norm_smul]
    have := norm_sub_le u (ρ u)
    norm_num; linarith
  have b1 := key.even_le hx near
    (par _ _ (mean_reflect (hs.free hB hℓ hR) (hs.T_s hB hT) n1.summable_inner n1.summable_born)
      v e1)
    (par _ _ (mean_reflect (hs.free hB hℓ hR') (hs.T_s hB hT) n2.summable_inner n2.summable_born)
      v e1) (eq_left n1 x v) (eq_left n2 x v)
  have b2 := key.odd_le near e2 (eq_right n1 x q) (eq_right n2 x q)
  have e : (meanBond (1 - (K' ^ 2)⁻¹) R' T x u - R' x u) -
      (meanBond (1 - (K ^ 2)⁻¹) R T x u - R x u) =
      ((meanBond (1 - (K' ^ 2)⁻¹) R' T x v - R' x v) -
        (meanBond (1 - (K ^ 2)⁻¹) R T x v - R x v)) +
      ((meanBond (1 - (K' ^ 2)⁻¹) R' T x q - R' x q) -
        (meanBond (1 - (K ^ 2)⁻¹) R T x q - R x q)) := by
    conv_lhs => rw [← huvq]
    simp only [map_add]; abel
  rw [e]
  refine (osc_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
  have f7 : F ^ 6 ≤ F ^ 7 := pow_le_pow_right₀ hF1 (by norm_num)
  have f1 : 1 ≤ F ^ 7 := one_le_pow₀ hF1
  calc _ ≤ (18 * F ^ 5 * F ^ 2 + 3) * (A * (K ^ 2)⁻¹ * ‖u‖) +
        (6 * F ^ 4 * F ^ 2 + 3) * (A * (K ^ 2)⁻¹ * ‖u‖) := by gcongr
    _ = (18 * F ^ 7 + 6 * F ^ 6 + 6) * (A * (K ^ 2)⁻¹ * ‖u‖) := by ring
    _ ≤ _ := by gcongr; linarith

end PlanarDrift.FlowMeanShort

namespace PlanarDrift

open FlowBonds FlowMeanDot FlowMeanShort in
/-- Lemma 7.6 (ii), third bound, for short bonds, §7.3. -/
theorem Flow.MeanShort.proof : Flow.MeanShort.Stmt := by
  intro L
  have hB := Flow.SpaceBasic.proof
  have hM := Flow.SpaceMaps.proof
  have hF := Flow.FreeBond.proof_of hB hM
  obtain ⟨Cf, hCf⟩ := exists_free hF
  obtain ⟨D, hD1, hD⟩ := exists_pair hB
  obtain ⟨C₀, hC₀⟩ := exists_sumConst
  obtain ⟨I, hI, hI'⟩ := exists_integralCLM
  set D₀ : ℕ := Cf + 250 + ⌈D⌉₊ + ⌈C₀⌉₊ with hD₀
  set N : ℕ := Cf + 6 with hN
  obtain ⟨C, g₀, Z, hg₀, hZ⟩ := exists_scale L D₀ (12 * N + 2)
  refine ⟨C, g₀, hg₀, fun g σ K K' A ℓ R R' T hg h hT x u hx => ?_⟩
  obtain ⟨d, hlogs, hsm⟩ := hZ g σ K A ℓ hg h.range
  obtain ⟨d', -, -⟩ := hZ g σ K' A ℓ hg h.range'
  have hK := h.range.length_mem.1
  have hK0 : 0 < K := by linarith
  have hKK := h.le
  have hℓ := h.range.three_le
  have hσ := h.range.sigma_mem
  have hA := h.range.size_nonneg
  have hg1 := h.range.g_mem.1
  set ε := g ^ (49 / 100 : ℝ) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hg1 _
  set z := Z g with hz
  have hDr : (D₀ : ℝ) = Cf + 250 + ⌈D⌉₊ + ⌈C₀⌉₊ := by push_cast [hD₀]; ring
  have r1 : (0 : ℝ) ≤ Cf := Nat.cast_nonneg _
  have r2 : (0 : ℝ) ≤ ⌈D⌉₊ := Nat.cast_nonneg _
  have r3 : (0 : ℝ) ≤ ⌈C₀⌉₊ := Nat.cast_nonneg _
  have hD2 := d.const_le
  have z250 : 250 ≤ z := by linarith
  have zf : (Cf : ℝ) ≤ z := by linarith
  have zs : D ≤ z := by linarith [Nat.le_ceil D]
  have zc : C₀ ≤ z := by linarith [Nat.le_ceil C₀]
  have z1 : 1 ≤ z := by linarith
  have z0 : 0 < z := by linarith
  have zl : (ℓ : ℝ) ≤ z := d.side_le
  have hl : 0 ≤ Real.log K' := Real.log_nonneg (hK.trans hKK)
  have pw : ∀ {m n : ℕ}, m ≤ n → z ^ m ≤ z ^ n := fun hmn => pow_le_pow_right₀ z1 hmn
  set F := z ^ N with hF'
  have F0 : 0 < F := by positivity
  have F1 : z ≤ F := by simpa using pw (show 1 ≤ N by omega)
  -- the free bonds
  have hfree : Free (z ^ (Cf + 2)) σ K K' ℓ R R' := by
    refine hCf _ σ K K' ℓ R R' hσ hK hKK h.le_two hℓ h.free h.free' (one_le_pow₀ z1) ?_
    calc _ ≤ z * z ^ Cf * z := by gcongr; exact d'.log_le
      _ = _ := by ring
  obtain ⟨s, ρ, hs⟩ := exists_reflection hM hℓ
  have hAK : A * K ≤ z * (ε * K) :=
    (mul_le_mul_of_nonneg_right d.size_le hK0.le).trans_eq (by ring)
  have hεK : 0 ≤ ε * K := by positivity
  have hsmall : 200 * F ^ 12 * (A * K) ≤ 1 := by
    calc _ ≤ z * F ^ 12 * (z * (ε * K)) := by gcongr; linarith
      _ = z ^ (12 * N + 2) * (ε * K) := by rw [hF', ← pow_mul]; ring
      _ ≤ _ := hsm
  refine (short_of (F := F) (B := z ^ (Cf + 2)) (D := D) hB
    (fun F₁ h1 h2 => hD _ F₁ σ K K' ℓ R R' s ρ I hσ hK hKK hℓ hfree h.free h.free' hs hI h1 h2)
    hK hKK hℓ hfree h.free h.free' hT hs hI hI' hC₀ hA (by linarith) (zc.trans F1) ?_ ?_ ?_
    (d'.log_sum_le.trans F1) hsmall hx u).trans ?_
  · calc _ = 250 * z ^ (Cf + 2) * (ℓ : ℝ) ^ 3 := by ring
      _ ≤ z * z ^ (Cf + 2) * z ^ 3 := by gcongr
      _ = _ := by rw [hF', hN]; ring
  · calc _ ≤ z * (z * z ^ 3 * z) := by gcongr; · linarith
                                       · exact d'.log_le
      _ = z ^ 6 := by ring
      _ ≤ _ := pw (by omega)
  · calc _ ≤ z * K' := d'.sum_le
      _ ≤ z * (z * K) := by
        gcongr
        refine h.le_two.trans ?_
        gcongr
        linarith
      _ = z ^ 2 * K := by ring
      _ ≤ _ := by gcongr; exact pw (by omega)
  · have h1 : 30 * F ^ 7 * z ≤ logs C g := by
      calc _ ≤ z * F ^ 7 * z := by gcongr; linarith
        _ = z ^ (7 * N + 2) := by rw [hF', ← pow_mul]; ring
        _ ≤ z ^ (12 * N + 2) := pw (by omega)
        _ ≤ _ := hlogs
    have h2 : 0 ≤ logs C g := by
      have : 0 ≤ 30 * F ^ 7 * z := by positivity
      linarith
    have h3 := d.size_le
    calc _ ≤ 30 * F ^ 7 * (z * ε * (K ^ 2)⁻¹ * ‖u‖) := by gcongr
      _ = 30 * F ^ 7 * z * ε * (K ^ 2)⁻¹ * ‖u‖ := by ring
      _ ≤ logs C g * (ε + (ε * K) ^ 3) * (K ^ 2)⁻¹ * ‖u‖ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)

end PlanarDrift
