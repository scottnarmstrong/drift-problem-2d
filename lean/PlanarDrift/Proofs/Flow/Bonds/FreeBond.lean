module

public import PlanarDrift.Proofs.Flow.Bonds.FreeOsc

/-! `Flow.FreeBond.Stmt` (`u.s7.free`, (7.20), §7.6): the free bond `1 + γG`
exists and has the bounds of Lemma 7.6 (i), with constants which are powers of `ℓ` and one
logarithm. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FlowBonds

theorem datum_fn_sub {l : ℝ} (w v : LocalSpace l) :
    (w - v).fn =ᵐ[volume] fun x => w.fn x - v.fn x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
  filter_upwards [fn_add w ((-1 : ℝ) • v), fn_smul (-1) v] with x h1 h2
  rw [h1, h2]; ring

/-- The operator `u ↦ G * u` at a point. -/
theorem exists_convCLM (hB : Flow.SpaceBasic.Stmt) {θ : ℝ} (hθ : 0 < θ) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (a : Plane) : ∃ G : SourceSpace →L[ℝ] LocalSpace ℓ, ∀ u,
      ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) → (G u).fn y = yconv θ u.fn a y := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  obtain ⟨c, -, hc⟩ := exists_datum_norm
  obtain ⟨α, hα, hk⟩ := exists_crude hθ
  let g : SourceSpace → LocalSpace ℓ := fun u =>
    LocalSpace.ofH1 (isH1_yconv hθ (isLocalFun_source u) a hℓ1)
  have hg : ∀ u, ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) → (g u).fn y = yconv θ u.fn a y := fun u => by
    filter_upwards [fn_ofH1 (isH1_yconv hθ (isLocalFun_source u) a hℓ1)] with y h1 hy
    rw [h1, indicator_of_mem hy]
  let G : SourceSpace →ₗ[ℝ] LocalSpace ℓ :=
    { toFun := g
      map_add' := fun u v => data_ext hB hℓ <| by
        filter_upwards [hg (u + v), hg u, hg v, fn_add (g u) (g v),
          ae_integrable_yconv hθ (isLocalFun_source u) a,
          ae_integrable_yconv hθ (isLocalFun_source v) a] with y h1 h2 h3 h4 h5 h6 hy
        rw [h1 hy, h4, h2 hy, h3 hy, yconv, yconv, yconv, ← integral_add h5 h6]
        refine integral_congr_ae ?_
        filter_upwards [source_fn_add u v] with y' h7
        rw [h7]; ring
      map_smul' := fun r u => data_ext hB hℓ <| by
        filter_upwards [hg (r • u), hg u, fn_smul r (g u)] with y h1 h2 h4 hy
        rw [RingHom.id_apply, h1 hy, h4, h2 hy, yconv, yconv, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [source_fn_smul r u] with y' h7
        rw [h7]; ring }
  exact ⟨G.mkContinuous _ fun u => hc ℓ θ α α a u hθ hℓ1 hα hα fun z _ hz => hk z hz, hg⟩

theorem freeSlope_eq {σ K : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) {x : Plane} (hx : x ≠ 0)
    (j : Fin 2) : freeSlope σ K j x = σ⁻¹ * (∇ (yukawa (mass σ K)) x) j := by
  have h1 := (Kernels.differentiableAt_yukawa (mass_pos hσ hK) hx).hasFDerivAt.const_mul σ⁻¹
  have h2 : ∇ (fun y => σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) y) x = σ⁻¹ • ∇ (yukawa (mass σ K)) x := by
    rw [gradient, gradient, ← map_smul]
    congr 1
    exact h1.fderiv
  rw [freeSlope, h2]; simp

/-- The free bond is the sum of the translation and of `γG`. -/
theorem free_fn {σ K : ℝ} {ℓ : ℕ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    (hR : IsFreeBond σ K ℓ R) (x : Fin 2 → ℤ) (u : SourceSpace) :
    ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) → (R x u).fn y = u.fn (y + latticePoint x) +
      (1 - (K ^ 2)⁻¹) * σ⁻¹ * yconv (mass σ K) u.fn (latticePoint x) y := by
  filter_upwards [(ae_restrict_iff' (measurableSet_square 0 _)).1 (hR x u)] with y h hy
  have e : ∫ y', σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) (y + latticePoint x - y') * u.fn y' =
      σ⁻¹ * yconv (mass σ K) u.fn (latticePoint x) y := by
    rw [yconv, ← integral_const_mul]
    simp only [mass, mul_assoc]
  rw [h hy, e, mul_assoc]

theorem translate_zero {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {a : Plane} (ha : 4 * (ℓ : ℝ) < ‖a‖) (u : SourceSpace)
    {y : Plane} (hy : y ∈ openSquare 0 (ℓ : ℝ)) : u.fn (y + a) = 0 := by
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  refine source_outside u fun h => ?_
  have h1 := norm_square_le hy
  have h2 := norm_square_le h
  rw [sub_zero] at h1 h2
  have h3 := norm_sub_le (y + a) y
  rw [add_sub_cancel_left] at h3
  linarith

theorem gamma_mem {K : ℝ} (hK : 1 ≤ K) : 0 ≤ 1 - (K ^ 2)⁻¹ ∧ 1 - (K ^ 2)⁻¹ ≤ 1 := by
  have h1 : (K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  have h2 : 0 ≤ (K ^ 2)⁻¹ := by positivity
  constructor <;> linarith

theorem coef_mem {σ K : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) :
    0 ≤ (1 - (K ^ 2)⁻¹) * σ⁻¹ ∧ (1 - (K ^ 2)⁻¹) * σ⁻¹ ≤ 2 := by
  have h1 := gamma_mem hK
  have h2 : σ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith [hσ.1]) (by norm_num)]; linarith [hσ.1]
  have h3 : 0 < σ⁻¹ := inv_pos.2 (by linarith [hσ.1])
  exact ⟨mul_nonneg h1.1 h3.le, by nlinarith⟩

theorem weight_near {ℓ : ℕ} {M : ℝ} (hℓ : 3 ≤ ℓ) (hM : (ℓ : ℝ) ≤ M) {x : Fin 2 → ℤ}
    (hx : ‖latticePoint x‖ ≤ 4 * ℓ) :
    1 ≤ 3 * Bg.weight 0 (1 / 4) M x ∧ 1 ≤ 15 * ℓ * Bg.weight 1 (1 / 4) M x := by
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hn := norm_nonneg (latticePoint x)
  have h1 : 1 ≤ 3 * Bg.weight 0 (1 / 4) M x := by
    have h2 : 1 / 4 * ‖latticePoint x‖ / M ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h3 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
    have h4 : Real.exp (-1) ≤ Real.exp (-(1 / 4 * ‖latticePoint x‖ / M)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Bg.weight, pow_zero, div_one]
    linarith
  refine ⟨h1, h1.trans ?_⟩
  rw [← mul_weight_succ 0]
  have h5 := weight_nonneg 1 (1 / 4) M x
  simp only [zero_add]
  nlinarith

theorem exists_isFreeBond (hB : Flow.SpaceBasic.Stmt) (hM : Flow.SpaceMaps.Stmt) {σ K : ℝ}
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃ R, IsFreeBond σ K ℓ R := by
  obtain ⟨CJ, hJ⟩ := hM
  choose J _ hJ2 using (hJ ℓ hℓ).1
  choose G hG using exists_convCLM hB (mass_pos hσ hK) hℓ
  refine ⟨fun x => J x + ((1 - (K ^ 2)⁻¹) * σ⁻¹) • G (latticePoint x), fun x u => ?_⟩
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_square 0 _)]
  filter_upwards [(ae_restrict_iff' (measurableSet_square 0 _)).1 (hJ2 x u), hG (latticePoint x) u,
    fn_add (J x u) (((1 - (K ^ 2)⁻¹) * σ⁻¹) • G (latticePoint x) u),
    fn_smul ((1 - (K ^ 2)⁻¹) * σ⁻¹) (G (latticePoint x) u)] with y h1 h2 h3 h4 hy
  change (J x u + ((1 - (K ^ 2)⁻¹) * σ⁻¹) • G (latticePoint x) u).fn y = _
  rw [h3, h4, h1 hy, h2 hy, yconv, mul_assoc, ← integral_const_mul]
  simp only [mass, mul_assoc]

/-- The norm of `γG` as a bond. -/
theorem exists_norm_free (hB : Flow.SpaceBasic.Stmt) : ∃ c : ℝ, 0 < c ∧ ∀ (σ K b : ℝ) (ℓ : ℕ)
    (x : Fin 2 → ℤ) (u : SourceSpace) (w : LocalSpace ℓ), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → 3 ≤ ℓ →
    0 ≤ b → b ≤ 2 → (∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) →
      w.fn y = b * yconv (mass σ K) u.fn (latticePoint x) y) →
    ‖w‖ ≤ c * (ℓ : ℝ) ^ 3 * (1 + Real.log K) * Bg.weight 0 (1 / 4) (K + ℓ) x * ‖u‖ := by
  obtain ⟨c, hc, h⟩ := exists_datum_norm
  obtain ⟨C, hC, hk⟩ := exists_kernel_le
  refine ⟨12 * C * c, by positivity, fun σ K b ℓ x u w hσ hK hℓ hb hb2 hw => ?_⟩
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hm := mass_pos hσ hK
  have hl0 := Real.log_nonneg hK
  set W := Bg.weight 0 (1 / 4) (K + ℓ) x with hW
  have hW0 : 0 ≤ W := weight_nonneg _ _ _ _
  set α := 3 * C * (1 + Real.log K) * W with hα
  have hα0 : 0 ≤ α := by positivity
  have h1 := h ℓ (mass σ K) α α (latticePoint x) u hm hℓ1 hα0 hα0 fun z hz hz0 => by
    have h2 := exp_le_weight hσ hK hℓ x hz
    have hi : 0 ≤ ‖z‖⁻¹ := by positivity
    constructor
    · calc _ ≤ C * (1 + Real.log K) * (1 + ‖z‖⁻¹) * (3 * W) :=
            (hk σ K z hσ hK hz0).1.trans (by gcongr)
        _ = _ := by rw [hα]; ring
    · calc _ ≤ C * ‖z‖⁻¹ * (3 * W) := (hk σ K z hσ hK hz0).2.1.trans (by gcongr)
        _ = 3 * C * 1 * W * ‖z‖⁻¹ := by ring
        _ ≤ α * ‖z‖⁻¹ := by rw [hα]; gcongr; linarith
        _ ≤ _ := by linarith
  have e : w = b • LocalSpace.ofH1 (isH1_yconv hm (isLocalFun_source u) (latticePoint x) hℓ1) := by
    refine data_ext hB hℓ ?_
    filter_upwards [hw, fn_ofH1 (isH1_yconv hm (isLocalFun_source u) (latticePoint x) hℓ1),
      fn_smul b (LocalSpace.ofH1 (isH1_yconv hm (isLocalFun_source u) (latticePoint x) hℓ1))]
      with y h3 h4 h5 hy
    rw [h3 hy, h5, h4, indicator_of_mem hy]
  rw [e, norm_smul, Real.norm_of_nonneg hb]
  calc _ ≤ 2 * (c * (α + α) * (ℓ : ℝ) ^ 3 * ‖u‖) := mul_le_mul hb2 h1 (norm_nonneg _) (by norm_num)
    _ = _ := by rw [hα]; ring

end PlanarDrift.FlowBonds

namespace PlanarDrift

open FlowBonds

theorem Flow.FreeBond.proof_of (hB : Flow.SpaceBasic.Stmt) (hM : Flow.SpaceMaps.Stmt) :
    Flow.FreeBond.Stmt := by
  obtain ⟨CJ, hJ⟩ := id hM
  obtain ⟨c₁, hc₁, h1⟩ := exists_norm_free hB
  obtain ⟨c₂, hc₂, h2⟩ := exists_osc_free hB
  obtain ⟨c₃, hc₃, h3⟩ := exists_linear_free hB
  obtain ⟨c₄, hc₄, h4⟩ := exists_free_sub hB
  set c := 15 * (CJ : ℝ) + c₁ + c₂ + c₃ + c₄ with hc
  have hCJ : (0 : ℝ) ≤ CJ := Nat.cast_nonneg _
  obtain ⟨C, hC1, hC⟩ := exists_nat_power c (CJ + 4)
  refine ⟨C, fun σ K ℓ hσ hK hℓ => ⟨exists_isFreeBond hB hM hσ hK hℓ, fun R hR => ?_⟩⟩
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hpow : ∀ (t : ℝ) (k : ℕ), 0 ≤ t → t ≤ c → k ≤ CJ + 4 →
      t * (ℓ : ℝ) ^ k ≤ C * (ℓ : ℝ) ^ C := fun t k h0 ht hk =>
    (mul_le_mul ht (pow_le_pow_right₀ hℓ1 hk) (by positivity) (by positivity)).trans
      (hC C le_rfl ℓ (by omega))
  have hP : 0 ≤ C * (ℓ : ℝ) ^ C := by positivity
  have hl0 := Real.log_nonneg hK
  obtain ⟨hb0, hb2⟩ := coef_mem hσ hK
  set b := (1 - (K ^ 2)⁻¹) * σ⁻¹ with hb
  choose J hJ1 hJ2 using (hJ ℓ hℓ).1
  have hw : ∀ x u, ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) →
      (R x u - J x u).fn y = b * yconv (mass σ K) u.fn (latticePoint x) y := fun x u => by
    filter_upwards [free_fn hR x u, (ae_restrict_iff' (measurableSet_square 0 _)).1 (hJ2 x u),
      datum_fn_sub (R x u) (J x u)] with y g1 g2 g3 hy
    rw [g3, g1 hy, g2 hy]; ring
  have hfar : ∀ x u, 4 * (ℓ : ℝ) < ‖latticePoint x‖ → J x u = 0 := fun x u hx => by
    refine data_ext hB hℓ ?_
    filter_upwards [(ae_restrict_iff' (measurableSet_square 0 _)).1 (hJ2 x u),
      fn_smul 0 (J x u)] with y g2 g3 hy
    rw [g2 hy, translate_zero hℓ hx u hy]
    rw [zero_smul] at g3
    rw [g3, zero_mul]
  have hsum : ∀ (t k : ℝ) (n m : ℕ) (Y : ℝ), 0 ≤ t → 0 ≤ k → t + k ≤ c → n ≤ CJ + 4 →
      m ≤ CJ + 4 → 0 ≤ Y → t * (ℓ : ℝ) ^ n * Y + k * (ℓ : ℝ) ^ m * Y ≤ C * (ℓ : ℝ) ^ C * Y := by
    intro t k n m Y ht hk htk hn hm hY
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hY
    calc _ ≤ t * (ℓ : ℝ) ^ (CJ + 4) + k * (ℓ : ℝ) ^ (CJ + 4) := by gcongr
      _ = (t + k) * (ℓ : ℝ) ^ (CJ + 4) := by ring
      _ ≤ _ := hpow _ _ (by positivity) htk le_rfl
  have hJn : ∀ x u, ‖J x u‖ ≤ CJ * (ℓ : ℝ) ^ CJ * ‖u‖ := fun x u =>
    ((J x).le_opNorm u).trans (by gcongr; exact hJ1 x)
  refine ⟨⟨fun x => ?_, fun x u => ?_⟩, fun x u hx => ?_, fun K' R' hKK hK2 hR' x u => ?_⟩
  · have hW0 := weight_nonneg 0 (1 / 4) (K + ℓ) x
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have g1 := h1 σ K b ℓ x u _ hσ hK hℓ hb0 hb2 (hw x u)
    have hn := norm_nonneg u
    have hY : 0 ≤ (1 + Real.log K) * Bg.weight 0 (1 / 4) (K + ℓ) x * ‖u‖ := by positivity
    have g2 : ‖J x u‖ ≤ 3 * CJ * (ℓ : ℝ) ^ CJ *
        ((1 + Real.log K) * Bg.weight 0 (1 / 4) (K + ℓ) x * ‖u‖) := by
      rcases lt_or_ge (4 * (ℓ : ℝ)) ‖latticePoint x‖ with hx | hx
      · rw [hfar x u hx, norm_zero]; positivity
      · have g3 := (weight_near hℓ (by linarith : (ℓ : ℝ) ≤ K + ℓ) hx).1
        refine (hJn x u).trans ?_
        calc _ = CJ * (ℓ : ℝ) ^ CJ * ‖u‖ * 1 * 1 := by ring
          _ ≤ CJ * (ℓ : ℝ) ^ CJ * ‖u‖ * (1 + Real.log K) *
              (3 * Bg.weight 0 (1 / 4) (K + ℓ) x) := by gcongr; linarith
          _ = _ := by ring
    have g4 := norm_add_le (R x u - J x u) (J x u)
    rw [sub_add_cancel] at g4
    have g5 := hsum c₁ (3 * CJ) 3 CJ _ hc₁.le (by positivity) (by linarith) (by omega) (by omega) hY
    calc _ ≤ _ := g4.trans (add_le_add g1 g2)
      _ = c₁ * (ℓ : ℝ) ^ 3 * ((1 + Real.log K) * Bg.weight 0 (1 / 4) (K + ℓ) x * ‖u‖) +
          3 * CJ * (ℓ : ℝ) ^ CJ *
            ((1 + Real.log K) * Bg.weight 0 (1 / 4) (K + ℓ) x * ‖u‖) := by ring
      _ ≤ _ := g5
      _ = _ := by ring
  · have hW0 := weight_nonneg 1 (1 / 4) (K + ℓ) x
    have g1 := h2 σ K b ℓ x u _ hσ hK hℓ hb0 hb2 (hw x u)
    have hn := norm_nonneg u
    have hY : 0 ≤ Bg.weight 1 (1 / 4) (K + ℓ) x * ‖u‖ := by positivity
    have g2 : (J x u).osc ≤ 15 * CJ * (ℓ : ℝ) ^ (CJ + 1) *
        (Bg.weight 1 (1 / 4) (K + ℓ) x * ‖u‖) := by
      rcases lt_or_ge (4 * (ℓ : ℝ)) ‖latticePoint x‖ with hx | hx
      · rw [hfar x u hx, osc_zero]; positivity
      · have g3 := (weight_near hℓ (by linarith : (ℓ : ℝ) ≤ K + ℓ) hx).2
        refine ((osc_le_norm _).trans (hJn x u)).trans ?_
        calc _ = CJ * (ℓ : ℝ) ^ CJ * ‖u‖ * 1 := by ring
          _ ≤ CJ * (ℓ : ℝ) ^ CJ * ‖u‖ * (15 * ℓ * Bg.weight 1 (1 / 4) (K + ℓ) x) := by gcongr
          _ = _ := by ring
    have g4 := osc_add_le (R x u - J x u) (J x u)
    rw [sub_add_cancel] at g4
    have g5 := hsum c₂ (15 * CJ) 4 (CJ + 1) _ hc₂.le (by positivity) (by linarith) (by omega)
      (by omega) hY
    calc _ ≤ _ := g4.trans (add_le_add g1 g2)
      _ = c₂ * (ℓ : ℝ) ^ 4 * (Bg.weight 1 (1 / 4) (K + ℓ) x * ‖u‖) + 15 * CJ *
          (ℓ : ℝ) ^ (CJ + 1) * (Bg.weight 1 (1 / 4) (K + ℓ) x * ‖u‖) := by ring
      _ ≤ _ := g5
      _ = C * (ℓ : ℝ) ^ C * 1 * (Bg.weight 1 (1 / 4) (K + ℓ) x * ‖u‖) := by ring
      _ ≤ C * (ℓ : ℝ) ^ C * (1 + Real.log K) * (Bg.weight 1 (1 / 4) (K + ℓ) x * ‖u‖) := by
        gcongr; linarith
      _ = _ := by ring
  · have hW0 := weight_nonneg 2 (1 / 4) (K + ℓ) x
    have g1 := h3 σ K b ℓ x u _ hσ hK hℓ hb0 hb2 hx (hw x u)
    rw [hfar x u hx, sub_zero] at g1
    have hx0 : latticePoint x ≠ 0 := norm_pos_iff.1 (by linarith)
    have e : u.integral • ∑ j, (b • ∇ (yukawa (mass σ K)) (latticePoint x)) j •
        LocalSpace.coord ℓ j = ((1 - (K ^ 2)⁻¹) * u.integral) • ∑ j,
          freeSlope σ K j (latticePoint x) • LocalSpace.coord ℓ j := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [freeSlope_eq hσ hK hx0, smul_smul, smul_smul, PiLp.smul_apply, smul_eq_mul, hb]
      congr 1; ring
    rw [← e]
    have hp := hpow c₃ 4 hc₃.le (by linarith) (by omega)
    exact g1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hW0)
      (norm_nonneg u))
  · have hK' := hK.trans hKK
    have hl0' := Real.log_nonneg hK'
    set b' := (1 - (K' ^ 2)⁻¹) * σ⁻¹ with hb'
    have hbb : |b' - b| ≤ 2 * (K ^ 2)⁻¹ := by
      have i1 : (K' ^ 2)⁻¹ ≤ (K ^ 2)⁻¹ := by gcongr
      have i2 : 0 ≤ (K' ^ 2)⁻¹ := by positivity
      have i3 : σ⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith [hσ.1]) (by norm_num)]; linarith [hσ.1]
      have i4 : 0 < σ⁻¹ := inv_pos.2 (by linarith [hσ.1])
      have i5 : b' - b = ((K ^ 2)⁻¹ - (K' ^ 2)⁻¹) * σ⁻¹ := by rw [hb, hb']; ring
      rw [i5, abs_of_nonneg (mul_nonneg (by linarith) i4.le), mul_comm 2]
      exact mul_le_mul (by linarith) i3 i4.le (by positivity)
    have hw' : ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) → (R' x u - R x u).fn y =
        b' * yconv (mass σ K') u.fn (latticePoint x) y +
          (-b) * yconv (mass σ K) u.fn (latticePoint x) y := by
      filter_upwards [free_fn hR x u, free_fn hR' x u, datum_fn_sub (R' x u) (R x u)]
        with y g1 g2 g3 hy
      rw [g3, g1 hy, g2 hy]; ring
    obtain ⟨g1, g2⟩ := h4 σ K K' b b' ℓ x u _ hσ hK hKK hK2 hℓ hb0 hb2 hbb hw'
    have hW0 := weight_nonneg 0 (1 / 4) (K' + ℓ) x
    have hp := hpow c₄ 4 hc₄.le (by linarith) (by omega)
    constructor
    · refine g1.trans ?_
      calc _ ≤ C * (ℓ : ℝ) ^ C * ((K ^ 2)⁻¹ * (1 + Real.log K) *
            ((1 + ‖latticePoint x‖) * Bg.weight 0 (1 / 4) (K' + ℓ) x)) * ‖u‖ := by gcongr
        _ = _ := by ring
    · intro hx
      have hx0 : latticePoint x ≠ 0 := norm_pos_iff.1 (by linarith)
      have e : ∑ j, (b' • ∇ (yukawa (mass σ K')) (latticePoint x) +
          (-b) • ∇ (yukawa (mass σ K)) (latticePoint x)) j • LocalSpace.coord ℓ j =
          ∑ j, ((1 - (K' ^ 2)⁻¹) * freeSlope σ K' j (latticePoint x) -
            (1 - (K ^ 2)⁻¹) * freeSlope σ K j (latticePoint x)) • LocalSpace.coord ℓ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [freeSlope_eq hσ hK hx0, freeSlope_eq hσ hK' hx0, PiLp.add_apply, PiLp.smul_apply,
          PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hb, hb']
        congr 1; ring
      rw [← e]
      refine (g2 hx).trans ?_
      calc _ ≤ C * (ℓ : ℝ) ^ C * ((K ^ 2)⁻¹ * (1 + Real.log K) *
            Bg.weight 0 (1 / 4) (K' + ℓ) x) * ‖u‖ := by gcongr
        _ = _ := by ring

end PlanarDrift
