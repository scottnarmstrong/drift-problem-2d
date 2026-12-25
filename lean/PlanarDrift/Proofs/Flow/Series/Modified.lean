module

public import PlanarDrift.Proofs.Model.SetupIndep
public import PlanarDrift.Proofs.Flow.Series.Fields
public import PlanarDrift.Proofs.Flow.Series.SeriesMean
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! `Flow.Modified.Stmt` (`x.s7.modified` and the half of (7.31) for the modified fields;
§§7.4–7.5, §7.7), from `Flow.FreeBond.Stmt`. The bounds are those of
`Proofs/Flow/Series/Fields.lean`; the covariances decay by `Drift.CovDecay.proof`. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift.FlowSeries

/-- One number `X` of the class `Λ` above all constants of the series. -/
structure Bounds (X g K A B C₀ : ℝ) (ℓ : ℕ) : Prop where
  forty_le : 40 ≤ X
  bond : B ≤ X
  conv : C₀ ≤ X
  side : (ℓ : ℝ) ≤ X
  length : K + ℓ ≤ X * K
  size : A ≤ X * g ^ (49 / 100 : ℝ)

theorem exists_bounds (L N : ℕ) (C₀ : ℝ) : ∃ P : ℕ, ∀ (g σ K A : ℝ) (ℓ : ℕ),
    IsRange L g σ K ℓ A → Bounds (logs P g) g K A (logs N g) C₀ ℓ := by
  refine ⟨N + (1 + L) + 40 + ⌈C₀⌉₊, fun g σ K A ℓ hr => ?_⟩
  have hg := hr.g_mem
  have hK : 0 ≤ K := by linarith [hr.length_mem.1]
  refine ⟨?_, logs_mono hg (by omega), (le_logs_ceil hg C₀).trans (logs_mono hg (by omega)),
    hr.side_le.trans (logs_mono hg (by omega)), (length_add_le hr).trans
      (mul_le_mul_of_nonneg_right (logs_mono hg (by omega)) hK), hr.size_le.trans
      (mul_le_mul_of_nonneg_right (logs_mono hg (by omega)) (Real.rpow_nonneg hg.1.le _))⟩
  have h := (natCast_le_logs hg 40).trans (logs_mono hg
    (show 40 ≤ N + (1 + L) + 40 + ⌈C₀⌉₊ by omega))
  exact_mod_cast h

section arithmetic

variable {X g K A B C₀ : ℝ} {ℓ : ℕ} (h : Bounds X g K A B C₀ ℓ) (hg : 0 ≤ g) (hK : 1 ≤ K)
  (hA : 0 ≤ A) (hC : 0 ≤ C₀)
include h hg hK hA hC

theorem bound_linear :
    2 * B * (C₀ * (K + ℓ) ^ 2 * (A * (2 * ℓ))) ≤ X ^ 7 * g ^ (49 / 100 : ℝ) * K ^ 2 := by
  obtain ⟨h40, h1, h2, h3, h4, h5⟩ := h
  have hX : 0 ≤ X := by linarith
  have hε : 0 ≤ g ^ (49 / 100 : ℝ) := Real.rpow_nonneg hg _
  have hM : 0 ≤ K + ℓ := by positivity
  calc _ ≤ 2 * X * (X * (X * K) ^ 2 * (X * g ^ (49 / 100 : ℝ) * (2 * X))) := by gcongr
    _ = 4 * (X ^ 6 * g ^ (49 / 100 : ℝ) * K ^ 2) := by ring
    _ ≤ X * (X ^ 6 * g ^ (49 / 100 : ℝ) * K ^ 2) := by gcongr; linarith
    _ = _ := by ring

theorem bound_square {t : ℝ} (ht : 0 ≤ t) :
    2 * B * (A * (8 * ℓ ^ 2) * (C₀ * (K + ℓ) ^ 2 * (40 * (K + ℓ) + t))) ≤
      X ^ 10 * g ^ (49 / 100 : ℝ) * K ^ 2 * (K + t) := by
  obtain ⟨h40, h1, h2, h3, h4, h5⟩ := h
  have hX : 0 ≤ X := by linarith
  have hε : 0 ≤ g ^ (49 / 100 : ℝ) := Real.rpow_nonneg hg _
  have hM : 0 ≤ K + ℓ := by positivity
  have h6 : 40 * (K + ℓ) + t ≤ 40 * X * (K + t) := by nlinarith
  calc _ ≤ 2 * X * (X * g ^ (49 / 100 : ℝ) * (8 * X ^ 2) *
        (X * (X * K) ^ 2 * (40 * X * (K + t)))) := by gcongr
    _ = 16 * 40 * (X ^ 8 * g ^ (49 / 100 : ℝ) * K ^ 2 * (K + t)) := by ring
    _ ≤ X * X * (X ^ 8 * g ^ (49 / 100 : ℝ) * K ^ 2 * (K + t)) := by gcongr; linarith
    _ = _ := by ring

theorem bound_local (hg1 : g ≤ 1) {e : ℝ} (he : 0 ≤ e) :
    2 * B * (A * (8 * ℓ) * e * (C₀ * (K + ℓ) ^ 2)) ≤ X ^ 7 * K ^ 2 * e := by
  obtain ⟨h40, h1, h2, h3, h4, h5⟩ := h
  have hX : 0 ≤ X := by linarith
  have hε : g ^ (49 / 100 : ℝ) ≤ 1 := Real.rpow_le_one hg hg1 (by norm_num)
  have h6 : A ≤ X := h5.trans (mul_le_of_le_one_right hX hε)
  have hM : 0 ≤ K + ℓ := by positivity
  calc _ ≤ 2 * X * (X * (8 * X) * e * (X * (X * K) ^ 2)) := by gcongr
    _ = 16 * (X ^ 6 * K ^ 2 * e) := by ring
    _ ≤ X * (X ^ 6 * K ^ 2 * e) := by gcongr; linarith
    _ = _ := by ring

end arithmetic

theorem exp_le_two {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h := Real.log_two_gt_d9
  calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

/-- The values of the first field on a cell depend on the drift at a distance `m` through a term
which is exponentially small, and the covariances decay. -/
theorem abs_cov_linearField_le {ℓ : ℕ} {K B A C₀ X g Q : ℝ}
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace}
    (hS : ∀ b, Small (1 - (K ^ 2)⁻¹) B A (K + ℓ) C₀ R (correctionAt D b))
    (hD : IsCorrection ℓ A D) (hℓ : 0 < ℓ) (h : Bounds X g K A B C₀ ℓ) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hK : 1 ≤ K) (μ : Measure Drift) [IsProbabilityMeasure μ] (hμ : IsDriftLaw μ Q)
    (z : Fin 2 → ℤ) :
    |cov[fun b => (K ^ 2)⁻¹ * (linearField K R D 0 b 0).mean,
        fun b => (K ^ 2)⁻¹ * (linearField K R D 0 b z).mean; μ]| ≤
      X ^ 19 * Real.exp (-(‖latticePoint z‖ / (200 * (K + ℓ)))) := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨I, hI, hIb⟩ := exists_mean hℓ'
  have hA := (hS 0).A_nonneg
  have hB := (hS 0).B_nonneg
  have hC : 0 ≤ C₀ := by linarith [(hS 0).conv.one_le]
  have hX : 40 ≤ X := h.forty_le
  have hX0 : 0 ≤ X := by linarith
  have hM : 0 < K + ℓ := by linarith
  have hK2 : 0 < K ^ 2 := by positivity
  have hθ : 0 ≤ (K ^ 2)⁻¹ := by positivity
  set F : Drift → ℝ := fun b => (K ^ 2)⁻¹ * (linearField K R D 0 b 0).mean with hF
  have hFm : Measurable F := by
    simp only [hF, ← hI]
    exact ((I.continuous.comp_stronglyMeasurable
      (linearField_measurable hS hD hℓ 0 0)).measurable).const_mul _
  have key : ∀ w : LocalSpace (ℓ : ℝ), ∀ y : ℝ, ‖w‖ ≤ X ^ 7 * K ^ 2 * y → 0 ≤ y →
      (K ^ 2)⁻¹ * |I w| ≤ X ^ 9 * y := fun w y hw hy => by
    have h3 := h.side
    calc _ ≤ (K ^ 2)⁻¹ * (X ^ 2 * (X ^ 7 * K ^ 2 * y)) := by
          refine mul_le_mul_of_nonneg_left ((hIb w).trans ?_) hθ
          gcongr
      _ = _ := by field_simp
  have hε : g ^ (49 / 100 : ℝ) ≤ 1 := Real.rpow_le_one hg hg1 (by norm_num)
  have hF1 : ∀ b, |F b| ≤ X ^ 9 := fun b => by
    have h1 := (linearField_bounds hS hD hℓ 0 b 0).1.trans (bound_linear h hg hK hA hC)
    have h2 := key _ 1 (h1.trans (by
      rw [mul_one, mul_right_comm]
      exact mul_le_of_le_one_right (by positivity) hε)) zero_le_one
    rw [hF, abs_mul, abs_of_nonneg hθ, ← hI]
    linarith
  have hF2 : ∀ (b b' : Drift) (m : ℝ), (∀ᵐ y, y ∈ Metric.ball (0 : Plane) m → b y = b' y) →
      |F b - F b'| ≤ 2 * X ^ 9 * Real.exp (-(7 / (400 * (K + ℓ)) * m)) := fun b b' m hb => by
    have hsub : ∀ y ∈ openSquare 0 (2 * (7 / 10 * m - ℓ / 2) + ℓ),
        y ∈ Metric.ball (0 : Plane) m := by
      intro y hy
      have h0 := hy 0
      have h1 := hy 1
      simp only [PiLp.zero_apply, sub_zero] at h0 h1
      have hm : 0 < m := by linarith [abs_nonneg (y 0)]
      rw [mem_ball_zero_iff]
      refine (sq_lt_sq₀ (norm_nonneg _) hm.le).1 ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
    have h1 := linearField_sub_le hS hD hℓ 0 (b := b) (b' := b') (d := 7 / 10 * m - ℓ / 2)
      ((ae_restrict_iff' (LocalSpace.isOpen_square _ _).measurableSet).2
        (hb.mono fun y hy hy' => hy (hsub y hy')))
    have h2 := key _ _ (h1.trans (bound_local h hg hK hA hC hg1 (Real.exp_pos _).le))
      (Real.exp_pos _).le
    rw [hF]
    simp only
    rw [← mul_sub, abs_mul, abs_of_nonneg hθ, ← hI, ← hI, ← map_sub]
    refine h2.trans ?_
    have h3 : Real.exp (-((7 / 10 * m - ℓ / 2) / (40 * (K + ℓ)))) =
        Real.exp (ℓ / (80 * (K + ℓ))) * Real.exp (-(7 / (400 * (K + ℓ)) * m)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have h4 : Real.exp (ℓ / (80 * (K + ℓ))) ≤ 2 := by
      refine exp_le_two ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [h3]
    calc _ ≤ X ^ 9 * (2 * Real.exp (-(7 / (400 * (K + ℓ)) * m))) := by gcongr
      _ = _ := by ring
  have hG : (fun b => (K ^ 2)⁻¹ * (linearField K R D 0 b z).mean) =
      fun b => F (Drift.shift (latticePoint z) b) := by
    funext b
    rw [linearField_shift]
  rw [hG]
  have hball := fun (x : Plane) (m : ℝ) => (Metric.isOpen_ball (x := x) (ε := m)).measurableSet
  have hc := Drift.CovDecay.proof μ Q hμ F (fun b => F (Drift.shift (latticePoint z) b)) 0
    (latticePoint z) (X ^ 9) (2 * X ^ 9) (7 / (400 * (K + ℓ))) (by positivity) (by positivity)
    hFm (hFm.comp (Drift.continuous_shift _).measurable) (fun b => ⟨hF1 _, hF1 _⟩)
    fun m _ b => ⟨hF2 _ _ m ?_, hF2 _ _ m ?_⟩
  · refine hc.trans ?_
    rw [dist_zero_left]
    set t := ‖latticePoint z‖
    have ht : 0 ≤ t := norm_nonneg _
    have h1 : Real.exp (-(7 / (400 * (K + ℓ)) * (t - 1) / 2)) ≤
        2 * Real.exp (-(t / (200 * (K + ℓ)))) := by
      have h2 : -(7 / (400 * (K + ℓ)) * (t - 1) / 2) =
          (7 / (800 * (K + ℓ)) - 3 * t / (800 * (K + ℓ))) + -(t / (200 * (K + ℓ))) := by
        field_simp
        ring
      rw [h2, Real.exp_add]
      refine mul_le_mul_of_nonneg_right (exp_le_two ?_) (Real.exp_pos _).le
      have h3 : 0 ≤ 3 * t / (800 * (K + ℓ)) := by positivity
      have h4 : 7 / (800 * (K + ℓ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    calc _ ≤ 4 * X ^ 9 * (X ^ 9 + 2 * X ^ 9) * (2 * Real.exp (-(t / (200 * (K + ℓ))))) := by
          gcongr
      _ = 24 * (X ^ 18 * Real.exp (-(t / (200 * (K + ℓ))))) := by ring
      _ ≤ X * (X ^ 18 * Real.exp (-(t / (200 * (K + ℓ))))) := by gcongr; linarith
      _ = _ := by ring
  · filter_upwards [Drift.cut_ae_eq b (hball 0 m)] with y hy hy'
    rw [hy, indicator_of_mem hy']
  · filter_upwards [Drift.shift_ae_eq b (latticePoint z),
      Drift.shift_ae_eq (Drift.cut (Metric.ball (latticePoint z) m) b) (latticePoint z),
      (measurePreserving_add_right volume (latticePoint z)).quasiMeasurePreserving.ae
        (Drift.cut_ae_eq b (hball (latticePoint z) m))] with y h1 h2 h3 hy
    rw [h1, h2, h3, indicator_of_mem]
    rw [mem_ball_zero_iff] at hy
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]

end PlanarDrift.FlowSeries

namespace PlanarDrift

open FlowSeries in
theorem Flow.Modified.proof_of (hF : Flow.FreeBond.Stmt) : Flow.Modified.Stmt := by
  intro L
  obtain ⟨C₀, hC₀⟩ := exists_convConst
  obtain ⟨N, hN⟩ := exists_free hF L
  obtain ⟨g₀, hg₀, h⟩ := exists_small L N hC₀
  obtain ⟨P, hP⟩ := exists_bounds L N C₀
  obtain ⟨C, hC⟩ := exists_pow_le_logs P 19
  refine ⟨C, g₀, hg₀, fun g σ K A ℓ R D hg hr hR hD => ?_⟩
  have hM0 : 0 < K + ℓ := by linarith [one_le_length hr]
  have hb := hP g σ K A ℓ hr
  have hS : ∀ b, Small (1 - (K ^ 2)⁻¹) (logs N g) A (K + ℓ) C₀ R (correctionAt D b) := fun b =>
    (h g σ K A ℓ R (correctionAt D b) hg hr (isBond_mono (hN g σ K A ℓ R hr hR) le_rfl
      (logs_nn hr.g_mem N) (by norm_num) hM0) fun z => ⟨hD.norm_le _, hD.one _⟩).1
  have hℓ : 0 < ℓ := by have := hr.three_le; omega
  have hg0 := hr.g_mem.1.le
  have hg1 := hr.g_mem.2.le
  have hK := hr.length_mem.1
  have hA := hr.size_nonneg
  have hB := logs_nn hr.g_mem N
  have hC0 : 0 ≤ C₀ := by linarith [hC₀.one_le]
  have hX : 1 ≤ logs P g := by linarith [hb.forty_le]
  have hpow : ∀ n ≤ 19, logs P g ^ n ≤ logs C g := fun n hn =>
    (pow_le_pow_right₀ hX hn).trans (hC g hr.g_mem)
  have hε : 0 ≤ g ^ (49 / 100 : ℝ) := Real.rpow_nonneg hg0 _
  refine ⟨fun z i => ⟨linearField_measurable hS hD hℓ i z, (squareField_spec hS hD hℓ z).1,
    fun b => ⟨?_, ?_⟩⟩, fun b b' d i _ hbb => ?_, fun μ _ Q hμ z => ?_⟩
  · refine (linearField_bounds hS hD hℓ i b z).1.trans
      ((bound_linear hb hg0 hK hA hC0).trans ?_)
    have := hpow 7 (by norm_num)
    gcongr
  · refine ((squareField_spec hS hD hℓ z).2 b).trans
      ((bound_square hb hg0 hK hA hC0 (norm_nonneg _)).trans ?_)
    have := hpow 10 (by norm_num)
    gcongr
  · refine (linearField_sub_le hS hD hℓ i hbb).trans
      ((bound_local hb hg0 hK hA hC0 hg1 (Real.exp_pos _).le).trans ?_)
    have := hpow 7 (by norm_num)
    gcongr
  · refine (abs_cov_linearField_le hS hD hℓ hb hg0 hg1 hK μ hμ z).trans ?_
    have := hpow 19 le_rfl
    gcongr

end PlanarDrift
