module

public import PlanarDrift.Proofs.Flow.ComparisonB.CoreTools
public import PlanarDrift.Proofs.Flow.ComparisonB.Cut
public import PlanarDrift.Proofs.Flow.ComparisonB.Shift
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! For `Flow.Close.Stmt`, §7.7: the data of `w = φ (𝖯_θ N - N - c₀)` at all points of `ℤ²`,
and the sources at the points with `|z| ≤ 1/(2g)`, for one realization of the drift. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.FlowSpace (fn_add fn_smul)

namespace PlanarDrift.FlowClose

private theorem fifty_sq_le {G : ℝ} (hG : 12 ≤ G) : 50 * G ^ 2 ≤ G ^ 8 := by
  have h : (12 : ℝ) ^ 6 ≤ G ^ 6 := pow_le_pow_left₀ (by norm_num) hG 6
  rw [show G ^ 8 = G ^ 6 * G ^ 2 from pow_add G 6 2]
  exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h) (sq_nonneg G)

/-- One realization of the drift, and a polynomial `N` with `𝖧N = N + θc₀`; `T z` is the datum of
`N` at `z` up to a constant. All constants are at most `g⁻¹`. -/
structure IsData (ε a g σ K A c₀ : ℝ) (n ℓ : ℕ) (ω : Plane → ℝ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (b : Drift) (N : Plane → ℝ)
    (T : (Fin 2 → ℤ) → LocalSpace ℓ) : Prop where
  a_nonneg : 0 ≤ a
  g_pos : 0 < g
  sigma : σ ∈ Icc (1 / 2 : ℝ) 2
  one_le : 1 ≤ K
  odd : Odd ℓ
  three_le : 3 ≤ ℓ
  window : IsWindow ω
  corr : IsCorrection ℓ A D
  loc : ∀ b : Drift, IsGoodCells a b σ ε 0 ℓ → ∀ h,
    (D b h).fn =ᵐ[volume] localDifference ω ℓ a σ b h.fn
  good : ∀ z : Fin 2 → ℤ, ‖latticePoint z‖ ≤ 4 * g⁻¹ → IsGoodCell a b σ ε (latticePoint z)
  pow_le : (ℓ : ℝ) ^ n ≤ g⁻¹
  side_le : 4 * (ℓ : ℝ) ≤ g⁻¹
  eps_nonneg : 0 ≤ ε
  eps_pow : (ℓ : ℝ) ^ n * ε ≤ 1
  A_le : A ≤ 1
  contDiff : ContDiff ℝ 1 N
  growth : ∀ x, |N x| + ‖fderiv ℝ N x‖ ≤ 2 * (1 + ‖x‖) ^ 2
  mean : ∀ x, Integrable N (resolventLaw 0 0 (√σ) x) ∧
    resolventMean 0 0 (√σ) N x = N x + (K ^ 2)⁻¹ * c₀
  const_le : |c₀| ≤ g⁻¹ ^ 8
  datum : ∀ z, ∃ m : ℝ, (T z).fn =ᵐ[volume.restrict (openSquare 0 ℓ)]
    fun x => N (x + latticePoint z) - m
  value_le : ∀ x : Plane, ‖x‖ ≤ 4 * g⁻¹ → |resolventMean a b K N x - N x - c₀| ≤ g⁻¹ ^ 8

/-- The function `w = φ (𝖯_θ N - N - c₀)`. -/
noncomputable def cutValue (φ : Plane → ℝ) (a K c₀ : ℝ) (b : Drift) (N : Plane → ℝ) (x : Plane) :
    ℝ :=
  φ x * (resolventMean a b K N x - N x - c₀)

/-- The properties of the cut-off function. -/
structure IsCut (X g : ℝ) (φ : Plane → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 φ
  bound : ∀ x, |φ x| ≤ X ∧ ‖fderiv ℝ φ x‖ ≤ X
  le_one : ∀ x, |φ x| ≤ 1
  one : ∀ x, ‖x‖ ≤ 3 / 2 * g⁻¹ → φ x = 1
  zero : ∀ x, φ x ≠ 0 → ‖x‖ ≤ 3 * g⁻¹

section

variable {ε a g σ K A c₀ X : ℝ} {n ℓ : ℕ} {ω φ : Plane → ℝ}
  {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} {b : Drift} {N : Plane → ℝ}
  {T : (Fin 2 → ℤ) → LocalSpace ℓ}

namespace IsData

variable (h : IsData ε a g σ K A c₀ n ℓ ω D b N T)
include h

theorem three_le' : (3 : ℝ) ≤ ℓ := by exact_mod_cast h.three_le

theorem G_ge : 12 ≤ g⁻¹ := by linarith only [h.three_le', h.side_le]

theorem abs_le (x : Plane) : |N x| ≤ 2 * (1 + ‖x‖) ^ 2 :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (h.growth x)

theorem smooth : ContDiff ℝ 1 (resolventMean a b K N) ∧
    IsWeakDriftSol univ a b (K ^ 2)⁻¹ (fun x => (K ^ 2)⁻¹ * N x) (resolventMean a b K N)
      (∇ (resolventMean a b K N)) :=
  mean_smooth h.a_nonneg (zero_lt_one.trans_le h.one_le) b h.contDiff.continuous h.abs_le

theorem contDiff_cut (hφ : IsCut X g φ) : ContDiff ℝ 1 (cutValue φ a K c₀ b N) :=
  hφ.contDiff.mul ((h.smooth.1.sub h.contDiff).sub contDiff_const)

theorem abs_cut_le (hφ : IsCut X g φ) (x : Plane) : |cutValue φ a K c₀ b N x| ≤ g⁻¹ ^ 8 := by
  have hG := h.G_ge
  by_cases hx : φ x = 0
  · rw [cutValue, hx, zero_mul, abs_zero]; positivity
  · have h1 := h.value_le x ((hφ.zero x hx).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.2 h.g_pos.le)))
    rw [cutValue, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hφ.le_one x)).trans h1

/-- The shift of `N` near a point which is not too far. -/
theorem growth_shift {p : Plane} (hp : ‖p‖ ≤ 4 * g⁻¹) (x : Plane) :
    |N (x + p)| + ‖fderiv ℝ (fun y => N (y + p)) x‖ ≤ g⁻¹ ^ 8 * (1 + ‖x‖) ^ 2 := by
  have hG := h.G_ge
  set G := g⁻¹
  rw [fderiv_comp_add_right]
  refine (h.growth _).trans ?_
  have h1 : 1 + ‖x + p‖ ≤ 5 * G * (1 + ‖x‖) := by
    have k := le_mul_of_one_le_left (norm_nonneg x) (by linarith only [hG] : 1 ≤ G)
    linarith only [norm_add_le x p, hp, hG, k, norm_nonneg x]
  calc 2 * (1 + ‖x + p‖) ^ 2 ≤ 2 * (5 * G * (1 + ‖x‖)) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) h1 2) zero_le_two
    _ = 50 * G ^ 2 * (1 + ‖x‖) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (fifty_sq_le hG) (sq_nonneg _)

theorem mean_shift' (z : Fin 2 → ℤ) (x : Plane) :
    resolventMean a (Drift.shift (latticePoint z) b) K (fun y => N (y + latticePoint z)) x =
      resolventMean a b K N (x + latticePoint z) :=
  mean_shift (zero_lt_one.trans_le h.one_le) b _ x h.contDiff.continuous

theorem smooth_shift (z : Fin 2 → ℤ) :
    ContDiff ℝ 1 (fun x => resolventMean a b K N (x + latticePoint z)) ∧
    IsWeakDriftSol univ a (Drift.shift (latticePoint z) b) (K ^ 2)⁻¹
      (fun x => (K ^ 2)⁻¹ * N (x + latticePoint z))
      (fun x => resolventMean a b K N (x + latticePoint z))
      (∇ fun x => resolventMean a b K N (x + latticePoint z)) := by
  have h1 := mean_smooth (Q := 2 * (1 + ‖latticePoint z‖) ^ 2) h.a_nonneg
    (zero_lt_one.trans_le h.one_le) (Drift.shift (latticePoint z) b)
    (N := fun y => N (y + latticePoint z)) (h.contDiff.continuous.comp (by fun_prop)) fun x => by
      refine (h.abs_le _).trans ?_
      rw [mul_assoc, ← mul_pow]
      have h2 := mul_nonneg (norm_nonneg x) (norm_nonneg (latticePoint z))
      have h3 : 1 + ‖x + latticePoint z‖ ≤ (1 + ‖latticePoint z‖) * (1 + ‖x‖) := by
        linarith only [norm_add_le x (latticePoint z), h2]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) h3 2) zero_le_two
  rwa [funext (h.mean_shift' z)] at h1

end IsData

/-- The data of `w` at all points. -/
theorem exists_data_bound : ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧
    ∀ {ε a g σ K A c₀ X : ℝ} {n ℓ : ℕ} {ω φ : Plane → ℝ}
      {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} {b : Drift} {N : Plane → ℝ}
      {T : (Fin 2 → ℤ) → LocalSpace ℓ}, IsData ε a g σ K A c₀ n ℓ ω D b N T → IsCut X g φ →
      n₀ ≤ n → ε ≤ δ → n₀ * X ≤ g⁻¹ → ∀ (z : Fin 2 → ℤ)
      (hw : ContDiff ℝ 1 fun x => cutValue φ a K c₀ b N (x + latticePoint z)),
      ‖LocalSpace.ofContDiff ℓ _ hw‖ ≤ g⁻¹ ^ 10 := by
  obtain ⟨δ, n₀, hδ, H⟩ := exists_datum_bound
  refine ⟨δ, n₀, hδ, fun {ε a g σ K A c₀ X n ℓ ω φ D b N T} h hφ hn hε hX z hw => ?_⟩
  have hG := h.G_ge
  have hℓ := h.three_le'
  have hside := h.side_le
  have hℓn : (ℓ : ℝ) ^ n₀ ≤ g⁻¹ := (pow_le_pow_right₀ (le_trans (by norm_num) hℓ) hn).trans h.pow_le
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hφ.bound 0).1
  set G := g⁻¹ with hGd
  by_cases hz : ‖latticePoint z‖ + (ℓ + 2 : ℕ) ≤ 4 * G
  · have hp : ‖latticePoint z‖ ≤ 4 * G := by push_cast at hz; linarith only [hz, hℓ]
    have hmem : ∀ x ∈ openSquare 0 (ℓ + 2 : ℝ), ‖x + latticePoint z‖ ≤ 4 * G := fun x hx => by
      have h1 := FlowSeries.norm_le_of_mem hx
      have h2 := norm_add_le x (latticePoint z)
      push_cast at hz
      linarith only [h1, h2, hz]
    have hcells : IsGoodCells a (Drift.shift (latticePoint z) b) σ δ 0 (ℓ + 2) :=
      (goodCells_shift h.a_nonneg b h.good (h.odd.add_even even_two) hz).mono hε
    refine (H a σ K (G ^ 8) X c₀ (Drift.shift (latticePoint z) b) ℓ h.a_nonneg
      (Drift.measurable_coe _) (Drift.norm_value_le _) h.sigma h.odd h.three_le h.one_le hcells
      (fun x => φ (x + latticePoint z)) (fun x => N (x + latticePoint z))
      (fun x => resolventMean a b K N (x + latticePoint z))
      (hφ.contDiff.comp (by fun_prop)) (h.contDiff.comp (by fun_prop)) (h.smooth_shift z).1
      (h.smooth_shift z).2 (fun x => ?_) (fun x hx => ?_) (fun x hx => h.value_le _ (hmem x hx))
      h.const_le hw).trans ?_
    · rw [fderiv_comp_add_right]; exact hφ.bound _
    · rw [fderiv_comp_add_right]
      refine (h.growth _).trans ?_
      have h1 := hmem x hx
      calc 2 * (1 + ‖x + latticePoint z‖) ^ 2 ≤ 2 * (5 * G) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _))
              (by linarith only [h1, hG]) 2) zero_le_two
        _ = 50 * G ^ 2 := by ring
        _ ≤ _ := fifty_sq_le hG
    · calc n₀ * (ℓ : ℝ) ^ n₀ * X * G ^ 8 = (n₀ * X) * (ℓ : ℝ) ^ n₀ * G ^ 8 := by ring
        _ ≤ G * G * G ^ 8 := mul_le_mul_of_nonneg_right
            (mul_le_mul hX hℓn (pow_nonneg (Nat.cast_nonneg _) _) (by positivity))
            (by positivity)
        _ = _ := by ring
  · have h0 : ∀ x ∈ openSquare 0 (ℓ : ℝ), cutValue φ a K c₀ b N (x + latticePoint z) = 0 :=
      fun x hx => by
        have h1 := FlowSeries.norm_le_of_mem hx
        have h2 := norm_sub_le (x + latticePoint z) x
        rw [add_sub_cancel_left] at h2
        push_cast at hz
        have h3 : φ (x + latticePoint z) = 0 := by
          by_contra h4
          have := hφ.zero _ h4
          linarith only [this, h1, h2, hz, hside, hℓ]
        rw [cutValue, h3, zero_mul]
    refine (FlowSeries.norm_ofContDiff_le (by linarith) hw (a := 0) (c := 0) le_rfl le_rfl
      (fun x hx => by rw [h0 x hx, abs_zero]) fun x hx => ?_).trans (by simp; positivity)
    have h1 : (fun x => cutValue φ a K c₀ b N (x + latticePoint z)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(LocalSpace.isOpen_square 0 _).mem_nhds hx] with y hy using h0 y hy
    rw [Basic.norm_gradient_eq, h1.fderiv_eq]
    simp

/-- The sources at the points near `0`. -/
theorem exists_near_sources : ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ ω : Plane → ℝ, IsWindow ω →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε a g σ K A c₀ X : ℝ} {n ℓ : ℕ} {φ : Plane → ℝ}
      {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace} {b : Drift} {N : Plane → ℝ}
      {T : (Fin 2 → ℤ) → LocalSpace ℓ}, IsData ε a g σ K A c₀ n ℓ ω D b N T → IsCut X g φ →
      n₀ ≤ n → B ≤ g⁻¹ → Real.exp (-(c * ℓ)) ≤ g ^ 50 →
      ∀ z : Fin 2 → ℤ, ‖latticePoint z‖ ≤ g⁻¹ / 2 → ∀ W : LocalSpace ℓ,
      (W.fn =ᵐ[volume.restrict (openSquare 0 ℓ)] fun x =>
        cutValue φ a K c₀ b N (x + latticePoint z)) →
      ∃ f : SourceSpace, ‖f‖ ≤ g ^ 40 ∧ f.fn =ᵐ[volume] fun x =>
        ω x * (cutValue φ a K c₀ b N (x + latticePoint z) - (1 - (K ^ 2)⁻¹) *
          resolventMean 0 0 (√σ) (cutValue φ a K c₀ b N) (x + latticePoint z)) -
        (correctionAt D b z (T z + (1 - (K ^ 2)⁻¹) • W)).fn x := by
  obtain ⟨c, n₀, hc, H⟩ := exists_near
  refine ⟨c, n₀, hc, fun ω hω => ?_⟩
  obtain ⟨B, hB0, hB⟩ := H ω hω
  refine ⟨B, hB0, fun {ε a g σ K A c₀ X n ℓ φ D b N T} h hφ hn hBg hexp z hz W hW => ?_⟩
  have hG := h.G_ge
  have hℓ := h.three_le'
  have hside := h.side_le
  have hg := h.g_pos
  have hℓn : (ℓ : ℝ) ^ n₀ ≤ g⁻¹ := (pow_le_pow_right₀ (le_trans (by norm_num) hℓ) hn).trans h.pow_le
  have hgG : g * g⁻¹ = 1 := mul_inv_cancel₀ hg.ne'
  set G := g⁻¹ with hGd
  set b' := Drift.shift (latticePoint z) b with hb'
  set w := cutValue φ a K c₀ b N with hw
  have hwc : Continuous w := (h.contDiff_cut hφ).continuous
  have hcells : IsGoodCells a b' σ ε 0 (ℓ + 2) :=
    goodCells_shift h.a_nonneg b h.good (h.odd.add_even even_two)
      (by push_cast; linarith only [hz, hside, hG])
  have hcells' : IsGoodCells a b' σ ε 0 ℓ :=
    hcells.sub (fun _ => 1) (fun _ => by omega) fun i => by push_cast; simp; ring
  obtain ⟨f, hf1, hf2⟩ := hB a σ ε K (G ^ 8) c₀ b' ℓ h.a_nonneg
    (Drift.measurable_coe _) (Drift.norm_value_le _) h.sigma h.odd h.three_le h.one_le h.eps_nonneg
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_trans (by norm_num) hℓ) hn)
      h.eps_nonneg).trans h.eps_pow)
    hcells (fun x => N (x + latticePoint z)) (fun x => resolventMean a b K N (x + latticePoint z))
    (fun x => w (x + latticePoint z)) (h.contDiff.comp (by fun_prop)) (h.smooth_shift z).1
    (h.smooth_shift z).2 (hwc.comp (by fun_prop)).measurable (fun x => h.abs_cut_le hφ _)
    h.const_le (h.growth_shift (by linarith only [hz, hG])) (fun x hx => by
      have h1 := FlowSeries.norm_le_of_mem hx
      have h2 := norm_add_le x (latticePoint z)
      rw [hw, cutValue, hφ.one _ (by linarith only [h1, h2, hz, hside, hG]), one_mul]) (fun x => by
      rw [freeMean_shift, (h.mean _).2]
      refine ⟨?_, rfl⟩
      have h1 := (h.mean (latticePoint z + x)).1
      have h2 := FlowComparison.resolventLaw_shift 0
        (Real.sqrt_pos.2 (one_half_pos.trans_le h.sigma.1) : 0 < √σ) b (latticePoint z) x
      rw [law_zero_congr b 0, law_zero_congr (Drift.shift (latticePoint z) b) 0] at h2
      rw [h2, integrable_map_measure h.contDiff.continuous.aestronglyMeasurable
        (by fun_prop)] at h1
      simpa only [Function.comp_def, add_comm] using h1)
  refine ⟨f, hf1.trans ?_, hf2.trans ?_⟩
  · have hG0 : 0 ≤ G := by linarith only [hG]
    calc B * (ℓ : ℝ) ^ n₀ * Real.exp (-(c * ℓ)) * G ^ 8 ≤ G * G * g ^ 50 * G ^ 8 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hBg hℓn
            (pow_nonneg (Nat.cast_nonneg _) _) hG0) hexp (Real.exp_pos _).le (mul_nonneg hG0 hG0))
            (pow_nonneg hG0 _)
      _ = g ^ 40 * (g * G) ^ 10 := by ring
      _ = g ^ 40 := by rw [hgG, one_pow, mul_one]
  · have h1 := h.loc b' hcells' (T z + (1 - (K ^ 2)⁻¹) • W)
    obtain ⟨m, hm⟩ := h.datum z
    have hl : (0 : ℝ) < ℓ := three_pos.trans_le hℓ
    have hloc : IntegrableOn (fun x => N (x + latticePoint z) + (1 - (K ^ 2)⁻¹) *
        w (x + latticePoint z)) (openSquare 0 ℓ) := by
      have hfin := LocalSpace.isFiniteMeasure_restrict (0 : Plane) (ℓ : ℝ)
      have hc1 : ContDiff ℝ 1 fun x => N (x + latticePoint z) + (1 - (K ^ 2)⁻¹) *
          w (x + latticePoint z) := (h.contDiff.comp (by fun_prop)).add
        (contDiff_const.mul ((h.contDiff_cut hφ).comp (by fun_prop)))
      exact (LocalSpace.isH1_of_contDiff hc1 0 _).memLp.integrable (by norm_num)
    have h2 : (T z + (1 - (K ^ 2)⁻¹) • W).fn =ᵐ[volume.restrict (openSquare 0 ℓ)] fun x =>
        N (x + latticePoint z) + (1 - (K ^ 2)⁻¹) * w (x + latticePoint z) + -m := by
      filter_upwards [hm, hW, ae_restrict_of_ae (fn_add hl (T z) ((1 - (K ^ 2)⁻¹) • W)),
        ae_restrict_of_ae (fn_smul hl (1 - (K ^ 2)⁻¹) W)] with x k1 k2 k3 k4
      rw [k3, k4, k1, k2]; ring
    filter_upwards [h1] with x hx
    rw [freeMean_shift, correctionAt, hx, localDifference_congr (one_half_pos.trans_le h.sigma.1)
      (Drift.measurable_coe _) (Drift.norm_value_le _) h2, localDifference_add_const hl hloc]

end

end PlanarDrift.FlowClose
