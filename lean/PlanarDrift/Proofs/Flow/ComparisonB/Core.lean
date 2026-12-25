module

public import PlanarDrift.Proofs.Flow.ComparisonB.Sources
public import PlanarDrift.Proofs.Flow.Space.Maps
public import PlanarDrift.Proofs.Flow.SeriesClose.SeriesClose
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! For `Flow.Close.Stmt`, §7.7: the sources at all points of `ℤ²`, with a crude bound far
away, and the comparison with the series for one realization of the drift. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.FlowSpace (fn_smul fn_sub source_ext)

namespace PlanarDrift.FlowClose

/-- The three terms of a source far away, against the crude bound. -/
private theorem source_crude {G t : ℝ} (hG : 3 ≤ G) (ht : 0 ≤ t) :
    G ^ 13 + (G ^ 2 * (1 + t) + G ^ 10) ≤ G ^ 20 * (1 + t) := by
  have h1 : 1 ≤ G := by linarith only [hG]
  have ht1 : 1 ≤ 1 + t := le_add_of_nonneg_right ht
  have ht0 : 0 ≤ 1 + t := zero_le_one.trans ht1
  have h19 : 0 ≤ G ^ 19 := pow_nonneg (zero_le_one.trans h1) _
  have hle : ∀ k ≤ 19, G ^ k ≤ G ^ 19 * (1 + t) := fun k hk =>
    (pow_le_pow_right₀ h1 hk).trans (le_mul_of_one_le_right h19 ht1)
  have k1 := hle 13 (by norm_num)
  have k2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 19)) ht0
  have k3 := hle 10 (by norm_num)
  have k4 := mul_le_mul_of_nonneg_right hG (mul_nonneg h19 ht0)
  rw [pow_succ' G 19, mul_assoc]
  linarith only [k1, k2, k3, k4]

/-- The bound of the comparison with the series in powers of `g = G⁻¹`. -/
private theorem series_crude {g G Bb C₀ L e : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hgG : g * G = 1)
    (hG : 322 ≤ G) (hBb : Bb ≤ G) (hC0 : 0 ≤ C₀) (hC : C₀ ≤ G) (hL0 : 0 ≤ L)
    (hL : L ≤ G) (he0 : 0 ≤ e) (he : e ≤ g ^ 50) :
    2 * Bb * (C₀ * L ^ 2 * g ^ 40 + 160 * C₀ * L ^ 3 * G ^ 20 * e) ≤ g ^ 23 := by
  have hG0 : 0 ≤ G := by linarith only [hG]
  have h1 : C₀ * L ^ 2 * g ^ 40 ≤ G * G ^ 2 * g ^ 40 :=
    mul_le_mul_of_nonneg_right (mul_le_mul hC (pow_le_pow_left₀ hL0 hL 2) (pow_nonneg hL0 2) hG0)
      (pow_nonneg hg.le _)
  have h2 : 160 * C₀ * L ^ 3 * G ^ 20 * e ≤ 160 * G * G ^ 3 * G ^ 20 * g ^ 50 :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hC (by norm_num)) (pow_le_pow_left₀ hL0 hL 3) (pow_nonneg hL0 3)
      (mul_nonneg (by norm_num) hG0)) (pow_nonneg hG0 _)) he he0 (by positivity)
  have h3 : 322 * g ≤ 1 := by
    rw [← hgG, mul_comm]; exact mul_le_mul_of_nonneg_left hG hg.le
  have h4 : g ^ 36 ≤ g ^ 25 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
  have h5 : 322 * g ^ 25 ≤ g ^ 23 := by
    have h6 : g ^ 25 ≤ g * g ^ 23 := by
      rw [← pow_succ']; exact pow_le_pow_of_le_one hg.le hg1 (by norm_num)
    calc 322 * g ^ 25 ≤ 322 * (g * g ^ 23) := mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ = 322 * g * g ^ 23 := by ring
      _ ≤ g ^ 23 := mul_le_of_le_one_left (pow_nonneg hg.le _) h3
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hBb zero_le_two) (add_le_add h1 h2)
    (by positivity) (mul_nonneg zero_le_two hG0)).trans ?_
  calc _ = 2 * g ^ 36 * (g * G) ^ 4 + 320 * g ^ 25 * (g * G) ^ 25 := by ring
    _ = 2 * g ^ 36 + 320 * g ^ 25 := by rw [hgG, one_pow, one_pow, mul_one, mul_one]
    _ ≤ g ^ 23 := by linarith only [h4, h5]

/-- The data and the sources: `w = 𝖯_θ N - N - c₀` near `0`, and the equation of the series with
additional sources, which are small for `|z| ≤ 1/(2g)`. -/
theorem exists_sources : ∃ (c δ : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < δ ∧ ∀ ω : Plane → ℝ, IsWindow ω →
    ∃ X₀ : ℝ, ∀ {ε a g σ K A c₀ Bb C₀ : ℝ} {n ℓ : ℕ}
      {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} {b : Drift} {N : Plane → ℝ}
      {T : (Fin 2 → ℤ) → LocalSpace ℓ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ},
      IsData ε a g σ K A c₀ n ℓ ω D b N T → n₀ ≤ n → ε ≤ δ → X₀ ≤ g⁻¹ →
      Real.exp (-(c * ℓ)) ≤ g ^ 50 → IsFreeBond σ K ℓ R →
      FlowSeries.Small (1 - (K ^ 2)⁻¹) Bb A (K + ℓ) C₀ R (correctionAt D b) →
      (∀ z, ‖correctionAt D b z (T z)‖ ≤ g⁻¹ ^ 2 * (1 + ‖latticePoint z‖)) →
      ∃ (ws : (Fin 2 → ℤ) → LocalSpace ℓ) (f : (Fin 2 → ℤ) → SourceSpace),
        ((ws 0).fn =ᵐ[volume.restrict (openSquare 0 1)]
          fun x => resolventMean a b K N x - N x - c₀) ∧
        (∀ z, ‖ws z‖ ≤ g⁻¹ ^ 10) ∧ (∀ z, ‖f z‖ ≤ g⁻¹ ^ 20 * (1 + ‖latticePoint z‖)) ∧
        (∀ z, ‖latticePoint z‖ ≤ g⁻¹ / 2 → ‖f z‖ ≤ g ^ 40) ∧
        ∀ z, HasSum (fun z' => R (z - z') (correctionAt D b z' (T z') + f z' +
          (1 - (K ^ 2)⁻¹) • correctionAt D b z' (ws z'))) (ws z) := by
  obtain ⟨δ, n₁, hδ, H1⟩ := exists_data_bound
  obtain ⟨c, n₂, hc, H2⟩ := exists_near_sources
  obtain ⟨n₃, H3⟩ := Flow.SpaceMaps.proof
  obtain ⟨X₁, hX₁, H4⟩ := exists_cutoff
  obtain ⟨X₂, hX₂, H5⟩ := exists_free_smooth
  refine ⟨c, δ, n₁ + n₂ + n₃, hc, hδ, fun ω hω => ?_⟩
  obtain ⟨B, hB0, hB⟩ := H2 ω hω
  obtain ⟨X₃, hX₃, hωb⟩ := exists_test_bound hω.test
  refine ⟨n₁ * X₁ + X₂ + n₃ * X₃ + B, fun {ε a g σ K A c₀ Bb C₀ n ℓ D b N T R} h hn hε hX hexp hR hS
    hT => ?_⟩
  have hG := h.G_ge
  have hℓ := h.three_le'
  have hside := h.side_le
  have hg := h.g_pos
  have p1 : 0 ≤ n₁ * X₁ := by positivity
  have p3 : 0 ≤ n₃ * X₃ := by positivity
  obtain ⟨φ, f1, f2, f3, f4, f5⟩ := H4 g⁻¹ (by linarith only [hG])
  have hφ : IsCut X₁ g φ := ⟨f1, f2, f3, f4, f5⟩
  have hn₃ : (ℓ : ℝ) ^ n₃ ≤ g⁻¹ :=
    (pow_le_pow_right₀ (le_trans (by norm_num) hℓ) (by omega)).trans h.pow_le
  have hσ0 : 0 < σ := one_half_pos.trans_le h.sigma.1
  have hl : (0 : ℝ) < ℓ := three_pos.trans_le hℓ
  have hγ0 := hS.nonneg
  have hγ1 := hS.le_one
  set γ := 1 - (K ^ 2)⁻¹ with hγ
  have hdata := fun z hw => H1 h hφ (by omega) hε (by linarith only [hX, p3, hX₂, hB0]) z hw
  have hnear := fun z hz => hB h hφ (by omega) (by linarith only [hX, p1, p3, hX₂]) hexp z hz
  have hQ := h.abs_cut_le hφ
  have hwC := h.contDiff_cut hφ
  have hone := fun x hx => hφ.one x hx
  set w := cutValue φ a K c₀ b N with hw
  obtain ⟨hHC, hHb⟩ := H5 σ (g⁻¹ ^ 8) w h.sigma hwC.continuous.measurable hQ
  set Hw := resolventMean 0 0 (√σ) w with hHw
  set G := g⁻¹ with hGd
  have cw : ∀ z : Fin 2 → ℤ, ContDiff ℝ 1 fun x => w (x + latticePoint z) := fun z =>
    hwC.comp (by fun_prop)
  have ch : ∀ z : Fin 2 → ℤ, ContDiff ℝ 1 fun x => Hw (x + latticePoint z) := fun z =>
    hHC.comp (by fun_prop)
  let ws : (Fin 2 → ℤ) → LocalSpace ℓ := fun z => LocalSpace.ofContDiff ℓ _ (cw z)
  let hs : (Fin 2 → ℤ) → LocalSpace ℓ := fun z => LocalSpace.ofContDiff ℓ _ (ch z)
  obtain ⟨M, hM, hMf⟩ := (H3 ℓ h.three_le).2.1 ω X₃ (hω.test.contDiff.of_le (by
    exact_mod_cast le_top)) hω.test.support hωb
  let S : (Fin 2 → ℤ) → SourceSpace := fun z => M (ws z - γ • hs z)
  let f : (Fin 2 → ℤ) → SourceSpace := fun z => S z - correctionAt D b z (T z + γ • ws z)
  have hws : ∀ z, ‖ws z‖ ≤ G ^ 10 := fun z => hdata z (cw z)
  have hhs : ∀ z, ‖hs z‖ ≤ G ^ 10 := fun z => by
    refine (FlowSeries.norm_ofContDiff_le hl (ch z) (a := X₂ * G ^ 8) (c := X₂ * G ^ 8)
      (by positivity) (by positivity) (fun x _ => (hHb _).1) fun x _ => ?_).trans ?_
    · rw [Basic.norm_gradient_eq, fderiv_comp_add_right, ← Basic.norm_gradient_eq]
      exact (hHb _).2
    · have h1 : X₂ ≤ G := by linarith only [hX, p1, p3, hB0]
      have h2 : 1 + (ℓ : ℝ) ≤ G := by linarith only [hside, hℓ]
      calc X₂ * G ^ 8 + ℓ * (X₂ * G ^ 8) = (1 + ℓ) * (X₂ * G ^ 8) := by ring
        _ ≤ G * (G * G ^ 8) := mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 (by positivity))
            (by positivity) (by positivity)
        _ = _ := by ring
  have hMn : ‖M‖ ≤ G ^ 2 := hM.trans (by
    calc n₃ * (ℓ : ℝ) ^ n₃ * X₃ = (n₃ * X₃) * (ℓ : ℝ) ^ n₃ := by ring
      _ ≤ G * G := mul_le_mul (by linarith only [hX, p1, hX₂, hB0]) hn₃ (by positivity)
          (by positivity)
      _ = _ := by ring)
  have hSn : ∀ z, ‖S z‖ ≤ G ^ 13 := fun z => by
    have h1 : ‖ws z - γ • hs z‖ ≤ 2 * G ^ 10 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0]
      have := mul_le_of_le_one_left (norm_nonneg (hs z)) hγ1
      linarith only [this, hws z, hhs z]
    calc ‖S z‖ ≤ G ^ 2 * (2 * G ^ 10) :=
          (M.le_opNorm _).trans (mul_le_mul hMn h1 (norm_nonneg _) (by positivity))
      _ = 2 * G ^ 12 := by ring
      _ ≤ G * G ^ 12 :=
          mul_le_mul_of_nonneg_right (by linarith only [hG]) (by positivity)
      _ = _ := by ring
  have hSf : ∀ z, (S z).fn =ᵐ[volume] fun x => ω x * (w (x + latticePoint z) -
      γ * Hw (x + latticePoint z)) := fun z => by
    have k1 := (ae_restrict_iff' (NormsGrid.measurableSet_openSquare 0 ℓ)).1
        (fn_ofContDiff hl (cw z))
    have k2 := (ae_restrict_iff' (NormsGrid.measurableSet_openSquare 0 ℓ)).1
        (fn_ofContDiff hl (ch z))
    filter_upwards [hMf (ws z - γ • hs z), fn_sub hl (ws z) (γ • hs z), fn_smul hl γ (hs z), k1, k2]
      with x a1 a2 a3 a4 a5
    rw [a1, a2, a3]
    by_cases hx : x ∈ openSquare 0 (2 : ℝ)
    · have hx' : x ∈ openSquare 0 (ℓ : ℝ) := fun i => (hx i).trans_le (by linarith only [hℓ])
      rw [a4 hx', a5 hx']
    · rw [hω.test.eq_zero_of_notMem hx, zero_mul, zero_mul]
  refine ⟨ws, f, ?_, hws, fun z => ?_, fun z hz => ?_, fun z => ?_⟩
  · have h1 : openSquare (0 : Plane) 1 ⊆ openSquare 0 ℓ := fun x hx i =>
      (hx i).trans_le (by linarith only [hℓ])
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h1 (fn_ofContDiff hl (cw 0)),
      ae_restrict_mem (NormsGrid.measurableSet_openSquare 0 1)] with x hx hx1
    have h2 := FlowSeries.norm_le_of_mem hx1
    rw [hx, FlowComparison.latticePoint_zero, add_zero, hw, cutValue,
      hone x (by linarith only [h2, hG]), one_mul]
  · have ht := norm_nonneg (latticePoint z)
    have h1 : ‖correctionAt D b z (T z + γ • ws z)‖ ≤ G ^ 2 * (1 + ‖latticePoint z‖) + G ^ 10 := by
      rw [map_add, map_smul]
      refine (norm_add_le _ _).trans (add_le_add (hT z) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0]
      have k1 : ‖correctionAt D b z (ws z)‖ ≤ 1 * G ^ 10 :=
        ((correctionAt D b z).le_of_opNorm_le ((h.corr.norm_le _).trans h.A_le) _).trans
          (mul_le_mul_of_nonneg_left (hws z) zero_le_one)
      rw [one_mul] at k1
      exact (mul_le_of_le_one_left (norm_nonneg _) hγ1).trans k1
    exact ((norm_sub_le _ _).trans (add_le_add (hSn z) h1)).trans
      (source_crude (by linarith only [hG]) ht)
  · obtain ⟨f', k1, k2⟩ := hnear z hz (ws z) (fn_ofContDiff hl (cw z))
    have e : f z = f' := by
      refine source_ext ?_
      filter_upwards [source_fn_sub (S z) (correctionAt D b z (T z + γ • ws z)), hSf z, k2]
        with x a1 a2 a3
      rw [a1, a2, a3]
    rw [e]; exact k1
  · have hs' := (hS.source (Q := fun _ => G ^ 13)
      (FlowSeries.admissible_const hS.conv hS.one_le (by positivity)) hSn z).1
    have h1 := hasSum_free hω (by have := h.three_le; omega) hσ0 h.one_le hR
      hwC.continuous.measurable hQ hSf z hs' (fn_ofContDiff hl (cw z))
    refine h1.congr_fun fun z' => ?_
    have e : correctionAt D b z' (T z') + f z' + γ • correctionAt D b z' (ws z') = S z' := by
      simp only [f, map_add, map_smul]
      abel
    rw [e]

/-- The comparison with the series for one realization of the drift. -/
theorem exists_core : ∃ (c δ : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < δ ∧ ∀ ω : Plane → ℝ, IsWindow ω →
    ∃ X₀ : ℝ, ∀ {ε a g σ K A c₀ Bb C₀ : ℝ} {n ℓ : ℕ}
      {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} {b : Drift} {N : Plane → ℝ}
      {T : (Fin 2 → ℤ) → LocalSpace ℓ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ},
      IsData ε a g σ K A c₀ n ℓ ω D b N T → n₀ ≤ n → ε ≤ δ → X₀ ≤ g⁻¹ →
      Real.exp (-(c * ℓ)) ≤ g ^ 50 → Real.exp (-(g⁻¹ / 2 / (80 * (K + ℓ)))) ≤ g ^ 50 →
      Bb ≤ g⁻¹ → C₀ ≤ g⁻¹ → K + ℓ ≤ g⁻¹ → IsFreeBond σ K ℓ R →
      FlowSeries.Small (1 - (K ^ 2)⁻¹) Bb A (K + ℓ) C₀ R (correctionAt D b) →
      (∀ z, ‖correctionAt D b z (T z)‖ ≤ g⁻¹ ^ 2 * (1 + ‖latticePoint z‖)) →
      ∫⁻ x in openSquare 0 1, ‖resolventMean a b K N x - N x - c₀ -
        (seriesSum (1 - (K ^ 2)⁻¹) R (correctionAt D b)
          (fun z => correctionAt D b z (T z)) 0).fn x‖ₑ ^ 2 ≤ ENNReal.ofReal (g ^ 42) := by
  obtain ⟨c, δ, n₀, hc, hδ, H⟩ := exists_sources
  refine ⟨c, δ, n₀, hc, hδ, fun ω hω => ?_⟩
  obtain ⟨X₀, HX⟩ := H ω hω
  refine ⟨max X₀ 322, fun {ε a g σ K A c₀ Bb C₀ n ℓ D b N T R} h hn hε hX hexp hexp' hBb hC₀ hM hR
    hS hT => ?_⟩
  obtain ⟨ws, f, e0, e1, e2, e3, e4⟩ := HX h hn hε ((le_max_left _ _).trans hX) hexp hR hS hT
  have hG : 322 ≤ g⁻¹ := (le_max_right _ _).trans hX
  have hg := h.g_pos
  have hℓ := h.three_le'
  have hside := h.side_le
  have hl : (0 : ℝ) < ℓ := three_pos.trans_le hℓ
  have hgG : g * g⁻¹ = 1 := mul_inv_cancel₀ hg.ne'
  have hC0 : 0 ≤ C₀ := zero_le_one.trans hS.conv.one_le
  have hM0 := hS.M_pos
  set F := seriesSum (1 - (K ^ 2)⁻¹) R (correctionAt D b) (fun z => correctionAt D b z (T z)) 0
  have k1 := seriesClose ℓ (1 - (K ^ 2)⁻¹) Bb A (K + ℓ) C₀ (g⁻¹ ^ 2) (g⁻¹ ^ 10) (g⁻¹ ^ 20)
    (g ^ 40) (g⁻¹ / 2) R (correctionAt D b) (fun z => correctionAt D b z (T z)) f ws hS
    (by positivity) (by positivity) (by positivity) (by positivity) hT e1 e2 e3 e4
  set G := g⁻¹ with hGd
  have hg1 : g ≤ 1 := by
    by_contra h2
    have : G < 1 := inv_lt_one_of_one_lt₀ (not_le.1 h2)
    linarith only [this, hG]
  have k2 : ‖ws 0 - F‖ ≤ g ^ 23 :=
    k1.trans (series_crude hg hg1 hgG hG hBb hC0 hC₀ hM0.le hM (Real.exp_pos _).le hexp')
  have hsub : openSquare (0 : Plane) 1 ⊆ openSquare 0 ℓ := fun x hx i =>
    (hx i).trans_le (by linarith only [hℓ])
  calc _ = ∫⁻ x in openSquare 0 1, ‖(ws 0 - F).fn x‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [e0, ae_restrict_of_ae (fn_sub hl (ws 0) F)] with x a1 a2
        rw [a2, a1]
    _ ≤ ∫⁻ x, ‖(ws 0 - F).fn x‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
    _ = eLpNorm (ws 0 - F).fn 2 volume ^ 2 :=
        (Spaces.eLpNorm_two_sq (FlowSpace.memLp_fn hl _).aestronglyMeasurable).symm
    _ ≤ ENNReal.ofReal (ℓ * g ^ 23) ^ 2 :=
        pow_le_pow_left' ((FlowSpace.eLpNorm_fn_le hl _).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left k2 hl.le))) 2
    _ = ENNReal.ofReal ((ℓ * g ^ 23) ^ 2) := (ENNReal.ofReal_pow (by positivity) 2).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (ℓ : ℝ) ≤ G := by linarith only [hside, hl]
        calc (ℓ * g ^ 23) ^ 2 ≤ (G * g ^ 23) ^ 2 := pow_le_pow_left₀
              (mul_nonneg hl.le (pow_nonneg hg.le _))
              (mul_le_mul_of_nonneg_right h1 (pow_nonneg hg.le _)) 2
          _ = g ^ 44 * (g * G) ^ 2 := by ring
          _ = g ^ 44 := by rw [hgG, one_pow, mul_one]
          _ ≤ _ := pow_le_pow_of_le_one hg.le hg1 (by norm_num)

end PlanarDrift.FlowClose
