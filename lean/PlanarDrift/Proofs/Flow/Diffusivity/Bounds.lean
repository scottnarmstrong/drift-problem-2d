module

public import PlanarDrift.Proofs.Flow.Diffusivity.Level
public import PlanarDrift.Proofs.Flow.Bonds.Weights

/-! The bounds `Levels` for the mean bonds, from `Flow.MeanBond.Stmt`, `Flow.MeanDot.Stmt` and
`Flow.MeanSum.Stmt` (§7.3, §7.5). -/

public section

open MeasureTheory Set
open scoped ENNReal
open PlanarDrift.FlowBonds (weight_le_one)
open PlanarDrift.FlowSeries (norm_coord_le norm_sq_le)

namespace PlanarDrift.FlowDiff

theorem weight_zero_le {κ M : ℝ} (hκ : 0 ≤ κ) (hM : 0 < M) (x : Fin 2 → ℤ) :
    (1 + ‖latticePoint x‖) * Bg.weight 0 κ M x ≤ 1 + ‖latticePoint x‖ :=
  mul_le_of_le_one_right (by positivity) (weight_le_one (a := 0) hκ hM x)

/-- `ε = g^{49/100}` is in `(0, 1]`. -/
theorem eps_mem {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) :
    0 < g ^ (49 / 100 : ℝ) ∧ g ^ (49 / 100 : ℝ) ≤ 1 :=
  ⟨Real.rpow_pos_of_pos hg.1 _, Real.rpow_le_one hg.1.le hg.2.le (by norm_num)⟩

theorem exists_levels (h1 : Flow.MeanBond.Stmt) (h2 : Flow.MeanDot.Stmt) (h3 : Flow.MeanSum.Stmt)
    (L : ℕ) : ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (T : LocalSpace ℓ →L[ℝ] SourceSpace),
    g ≤ g₀ → IsTwoLengths L g σ K K' ℓ A R R' → IsMeanCorrection ℓ A T →
      Levels (logs C g) (g ^ (49 / 100 : ℝ)) K K' ℓ (meanBond (1 - (K ^ 2)⁻¹) R T)
        (meanBond (1 - (K' ^ 2)⁻¹) R' T) T := by
  obtain ⟨C₁, g₁, hg₁, H1⟩ := h1 L
  obtain ⟨C₂, g₂, hg₂, H2⟩ := h2 L
  obtain ⟨C₃, g₃, hg₃, H3⟩ := h3 L
  obtain ⟨C, hC⟩ : LogBd fun g => (9 + 3 * logs L g ^ 2 + 3 * logs L g) +
      (logs C₁ g + logs C₂ g + logs C₃ g) :=
    (((LogBd.const (by norm_num : (0 : ℝ) ≤ 9)).add ((LogBd.const (by norm_num)).mul
      ((LogBd.logs L).pow 2))).add ((LogBd.const (by norm_num)).mul (LogBd.logs L))).add
      (((LogBd.logs C₁).add (LogBd.logs C₂)).add (LogBd.logs C₃))
  refine ⟨C, min g₁ (min g₂ g₃), by positivity, fun g σ K K' A ℓ R R' T hg h hT => ?_⟩
  have hgm := h.range.g_mem
  have hF := (hC g hgm).2
  obtain ⟨hε, hε1⟩ := eps_mem hgm
  set ε := g ^ (49 / 100 : ℝ)
  have p0 := logs_nonneg (C := L) hgm.1 hgm.2.le
  have p1 := logs_nonneg (C := C₁) hgm.1 hgm.2.le
  have p2 := logs_nonneg (C := C₂) hgm.1 hgm.2.le
  have p3 := logs_nonneg (C := C₃) hgm.1 hgm.2.le
  set G := logs C g with hG
  have hG0 : 0 ≤ G := (hC g hgm).1.trans hF
  have pL : 0 ≤ logs L g ^ 2 := by positivity
  have hℓ : (3 : ℝ) ≤ ℓ := by exact_mod_cast h.range.three_le
  have hK := h.range.length_mem.1
  have hg1 := hg.trans (min_le_left _ _)
  have hg2 := hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg3 := hg.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- one length
  have one (k k' : ℝ) (r r' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
      (hk : IsTwoLengths L g σ k k' ℓ A r r') :
      Level G k ℓ (meanBond (1 - (k ^ 2)⁻¹) r T) T := by
    obtain ⟨-, -, -, -, b1, -⟩ := H1 g σ k A ℓ r T hg1 hk.range hk.free hT
    obtain ⟨-, s2, -, s4⟩ := H3 g σ k k' A ℓ r r' T _ _ hg3 hk hT rfl rfl
    have hℓL := hk.range.side_le
    have e1 : logs C₃ g * ε ≤ logs C₃ g := mul_le_of_le_one_right p3 hε1
    refine ⟨by linarith, hk.range.length_mem.1, hk.range.three_le, by linarith,
      ⟨fun x => (b1.norm_le x).trans ?_, fun x u => (b1.osc_le x u).trans ?_⟩, fun u => ?_,
      fun i u => ?_, fun i => ?_, ?_⟩
    · gcongr
      · exact weight_nonneg' _ _ _ _
      · linarith
    · gcongr
      · exact weight_nonneg' _ _ _ _
      · linarith
    · have a1 := (s2 u).2.1
      have a2 := abs_integral_le u
      have a3 := abs_sub_abs_le_abs_sub (meanFunctional k (meanBond (1 - (k ^ 2)⁻¹) r T) u)
        u.integral
      nlinarith [norm_nonneg u, mul_le_mul_of_nonneg_right hF (norm_nonneg u),
        mul_le_mul_of_nonneg_right e1 (norm_nonneg u)]
    · have a1 := ((s2 u).2.2.2 i).1
      have a2 := abs_moment_le u i
      have a3 := abs_sub_abs_le_abs_sub (momentFunctional k (meanBond (1 - (k ^ 2)⁻¹) r T) i u)
        (u.moment i)
      nlinarith [norm_nonneg u, mul_le_mul_of_nonneg_right hF (norm_nonneg u),
        mul_le_mul_of_nonneg_right e1 (norm_nonneg u)]
    · have a1 := (FlowBonds.osc_le_norm _).trans (s4 i).1
      have a2 := (FlowBonds.osc_le_norm _).trans (norm_coord_le (l := ℓ) (by linarith) i)
      have a3 := FlowBonds.osc_add_le (LocalSpace.coord ℓ i)
        (linearHat k (meanBond (1 - (k ^ 2)⁻¹) r T) T i - LocalSpace.coord ℓ i)
      rw [add_sub_cancel] at a3
      linarith
    · have a1 := (s4 0).2.2.1
      have a2 := (FlowBonds.osc_le_norm _).trans (norm_sq_le (l := ℓ) (by linarith))
      have a3 := FlowBonds.osc_add_le (LocalSpace.sq ℓ)
        (squareHat k (meanBond (1 - (k ^ 2)⁻¹) r T) T - LocalSpace.sq ℓ)
      rw [add_sub_cancel] at a3
      have a4 : (ℓ : ℝ) ^ 2 ≤ logs L g ^ 2 := by gcongr
      linarith
  obtain ⟨-, s2, -, s4⟩ := H3 g σ K K' A ℓ R R' T _ _ hg3 h hT rfl rfl
  have e3 : logs C₃ g * ε * (K ^ 2)⁻¹ ≤ G * ε * (K ^ 2)⁻¹ := by
    gcongr
    linarith
  have hK' : 0 < K' + ℓ := by linarith [h.le]
  refine ⟨one K K' R R' h, one K' K' R' R' ⟨h.range', h.range', le_rfl, by linarith [h.le], h.free',
    h.free'⟩, fun x u => ?_, fun u => (s2 u).2.2.1.trans (by gcongr),
    fun i u => ((s2 u).2.2.2 i).2.trans (by gcongr),
    fun i => (FlowBonds.osc_le_norm _).trans ((s4 i).2.1.trans e3), (s4 0).2.2.2.trans e3⟩
  refine (H2 g σ K K' A ℓ R R' T hg2 h hT x u).1.trans ?_
  have := weight_zero_le (κ := 1 / 10) (by norm_num) hK' x
  have := mul_nonneg (by positivity : 0 ≤ 1 + ‖latticePoint x‖)
    (weight_nonneg' 0 (1 / 10) (K' + ℓ) x)
  gcongr
  linarith

end PlanarDrift.FlowDiff
