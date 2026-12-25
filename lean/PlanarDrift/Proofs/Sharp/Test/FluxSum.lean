module

public import PlanarDrift.Statements.Sharp.TestFlux
import PlanarDrift.Proofs.Bg.Spaces.Test
import PlanarDrift.Proofs.Model.SetupMaps
import PlanarDrift.Proofs.Sharp.Basic

/-! Target `Sharp.Test.FluxSum`, Section 13, Lemma 13.1, (13.1), §13.1: the sum over the
tiles of the local flux defects, tested with the averages of `∇φ`, is `o(g^{1/2})`.

The terms `h² q_z·𝖬_z p` are determined by the drift in the halos and are at most `C h² δ`, so
`Sharp.LocalSums` applies; the sum of their expectations vanishes, since `𝔼[𝖬_z]` does not depend
on `z` and `∫∇φ = 0` over the square `□` of the tiles. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace FluxSum

variable {S : Scales} {φ : Plane → ℝ} {L₀ M C : ℝ}

/-- The average `q_z` of `∇φ` over the tile with index `z`. -/
private noncomputable def tileGrad (S : Scales) (φ : Plane → ℝ) (z : Fin 2 → ℤ) : Plane :=
  ⨍ x in openSquare (S.h • latticePoint z) S.h, ∇ φ x

/-- The term `X_z = h² q_z·𝖬_z p`. -/
private noncomputable def term (S : Scales) (φ : Plane → ℝ) (z : Fin 2 → ℤ) (b : Drift) : ℝ :=
  S.h ^ 2 * ⟪tileGrad S φ z, matVec (S.localFlux z b) unitX⟫

private lemma inner_matVec_unitX (q : Plane) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪q, matVec A unitX⟫ = q 0 * A 0 0 + q 1 * A 1 0 := by
  simp [matVec, unitX, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    mul_comm]

private lemma norm_tileGrad_le (hM0 : 0 ≤ M) (hM : ∀ x, ‖∇ φ x‖ ≤ M) (z : Fin 2 → ℤ) :
    ‖tileGrad S φ z‖ ≤ M := by
  unfold tileGrad
  rw [setAverage_eq, norm_smul, norm_inv, Real.norm_of_nonneg measureReal_nonneg]
  have h1 : ‖∫ x in openSquare (S.h • latticePoint z) S.h, ∇ φ x‖ ≤
      M * volume.real (openSquare (S.h • latticePoint z) S.h) :=
    norm_setIntegral_le_of_norm_le_const
      (Spaces.volume_openSquare_ne_top _ _).lt_top fun x _ => hM x
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 measureReal_nonneg)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right hM0 inv_mul_le_one

private lemma measurable_term {z : Fin 2 → ℤ}
    (h : ∀ i j : Fin 2, Measurable[Drift.sigma (S.haloAt z)] fun b => S.localFlux z b i j) :
    Measurable[Drift.sigma (S.haloAt z)] (term S φ z) := by
  unfold term
  simp only [inner_matVec_unitX]
  exact (((h 0 0).const_mul _).add ((h 1 0).const_mul _)).const_mul _

private lemma abs_term_le (hM0 : 0 ≤ M) (hM : ∀ x, ‖∇ φ x‖ ≤ M) {z : Fin 2 → ℤ} {b : Drift}
    (hF : ∀ i j : Fin 2, |S.localFlux z b i j| ≤ C * S.δ) :
    |term S φ z b| ≤ 2 * M * C * (S.h ^ 2 * S.δ) := by
  have hq (i : Fin 2) : |tileGrad S φ z i| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans (norm_tileGrad_le hM0 hM z)
  have h1 (i : Fin 2) : |tileGrad S φ z i * S.localFlux z b i 0| ≤ M * (C * S.δ) := by
    rw [abs_mul]
    exact mul_le_mul (hq i) (hF i 0) (abs_nonneg _) hM0
  rw [term, inner_matVec_unitX, abs_mul, abs_of_nonneg (sq_nonneg S.h)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (h1 0) (h1 1)))
    (sq_nonneg S.h)).trans_eq ?_
  ring

/-- The gradient of a test function has the integral zero. -/
private lemma integral_gradient_eq_zero {U : Set Plane} (hφ : IsTest U φ) :
    ∫ x, ∇ φ x = 0 := by
  have hi : Integrable (∇ φ) :=
    hφ.continuous_gradient.integrable_of_hasCompactSupport hφ.hasCompactSupport_gradient
  have h (v : Plane) : ⟪v, ∫ x, ∇ φ x⟫ = 0 := by
    rw [← integral_inner hi]
    simp only [inner_gradient_right]
    simpa using hφ.integral_fderiv_apply v
  exact inner_self_eq_zero.1 (h _)

/-- `∑_z h² q_z = ∫_□ ∇φ = 0`. -/
private lemma sum_tileGrad (hT : Bg.OddTiles.Stmt) (hφ : IsTest (openSquare 0 L₀) φ)
    {m : ℕ} {h : ℝ} (hh : 0 < h) (hm : L₀ ≤ (2 * m + 1) * h) :
    ∑ z ∈ tileBox m, h ^ 2 • ⨍ x in openSquare (h • latticePoint z) h, ∇ φ x = 0 := by
  have hi : Integrable (∇ φ) :=
    hφ.continuous_gradient.integrable_of_hasCompactSupport hφ.hasCompactSupport_gradient
  rw [← (hT m h hh).2.2.2 Plane (∇ φ) hi.integrableOn,
    setIntegral_eq_integral_of_forall_compl_eq_zero, integral_gradient_eq_zero hφ]
  intro x hx
  refine hφ.gradient_eq_zero_of_notMem fun hxL => hx fun i => ?_
  exact (hxL i).trans_le (by linarith)

private lemma le_side {h : ℝ} (hh : 0 < h) : L₀ ≤ (2 * (⌈L₀ / h⌉₊ : ℝ) + 1) * h := by
  have h1 : L₀ ≤ (⌈L₀ / h⌉₊ : ℝ) * h := (div_le_iff₀ hh).1 (Nat.le_ceil _)
  have h2 : 0 ≤ (⌈L₀ / h⌉₊ : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
  linarith

private lemma side_le (hL : 0 ≤ L₀) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    (2 * (⌈L₀ / h⌉₊ : ℝ) + 1) * h ≤ 2 * L₀ + 3 := by
  have h1 : (⌈L₀ / h⌉₊ : ℝ) * h ≤ L₀ + h := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hL hh.le)).le hh.le
    rwa [add_one_mul, div_mul_cancel₀ _ hh.ne'] at this
  linarith

private lemma h_pos (hS : Sharp.IsLarge S (1 / 100)) : 0 < S.h := by
  have := hS.g_pos
  exact (by positivity : 0 < S.g ^ (1 / 10 : ℝ) / 2).trans_le hS.le_h

private lemma h_le_one (hS : Sharp.IsLarge S (1 / 100)) : S.h ≤ 1 :=
  hS.h_le.trans (Real.rpow_le_one hS.g_pos.le (hS.g_le.trans (by norm_num)) (by norm_num))

private lemma δ_mem (hS : Sharp.IsLarge S (1 / 100)) : S.δ ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.sqrt_nonneg _).trans (hS.sqrt_le.trans hS.D_le),
    hS.δ_le.trans (Real.rpow_le_one hS.g_pos.le (hS.g_le.trans (by norm_num)) (by norm_num))⟩

/-- `(N+1)² ∑ B_z² ≤ K g^{11/10}`. -/
private lemma sum_sq_le (hS : Sharp.IsLarge S (1 / 100)) (hL : 0 ≤ L₀) (C₁ : ℝ) :
    (S.N + 1 : ℝ) ^ 2 * ∑ _z ∈ tileBox (S.halfTiles L₀), (C₁ * (S.h ^ 2 * S.δ)) ^ 2 ≤
      (2 * L₀ + 3) ^ 2 * C₁ ^ 2 * S.g ^ (1 + 1 / 10 : ℝ) := by
  have hg := hS.g_pos
  have hg1 : S.g ≤ 1 := hS.g_le.trans (by norm_num)
  have hh0 := h_pos hS
  have hδ0 := (δ_mem hS).1
  have hkey : (S.N + 1 : ℝ) * (S.h * S.δ) ≤ S.g ^ (58 / 100 : ℝ) := by
    have hδ : S.δ ≤ S.g ^ (49 / 100 : ℝ) := hS.δ_le.trans_eq (by norm_num)
    calc _ ≤ S.g ^ (-(1 / 100) : ℝ) * (S.g ^ (1 / 10 : ℝ) * S.g ^ (49 / 100 : ℝ)) :=
          mul_le_mul hS.N_le (mul_le_mul hS.h_le hδ hδ0 (by positivity))
            (mul_nonneg hh0.le hδ0) (by positivity)
      _ = _ := by rw [← Real.rpow_add hg, ← Real.rpow_add hg]; norm_num
  have hkey2 : ((S.N + 1 : ℝ) * (S.h * S.δ)) ^ 2 ≤ S.g ^ (1 + 1 / 10 : ℝ) := by
    refine (pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg hh0.le hδ0)) hkey 2).trans ?_
    rw [← Real.rpow_natCast (S.g ^ _), ← Real.rpow_mul hg.le]
    exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  have hside : ((2 * (S.halfTiles L₀ : ℝ) + 1) * S.h) ^ 2 ≤ (2 * L₀ + 3) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) hh0.le) (side_le hL hh0 (h_le_one hS)) 2
  rw [Finset.sum_const, nsmul_eq_mul, SharpBasic.card_tileBox]
  push_cast
  calc (S.N + 1 : ℝ) ^ 2 * ((2 * (S.halfTiles L₀ : ℝ) + 1) ^ 2 * (C₁ * (S.h ^ 2 * S.δ)) ^ 2)
      = ((2 * (S.halfTiles L₀ : ℝ) + 1) * S.h) ^ 2 * C₁ ^ 2 *
          ((S.N + 1 : ℝ) * (S.h * S.δ)) ^ 2 := by ring
    _ ≤ (2 * L₀ + 3) ^ 2 * C₁ ^ 2 * S.g ^ (1 + 1 / 10 : ℝ) := by
      gcongr

/-- The expectations of the terms have the sum zero. -/
private lemma sum_integral_term (hT : Bg.OddTiles.Stmt) (hφ : IsTest (openSquare 0 L₀) φ)
    [IsProbabilityMeasure S.μ] (hh : 0 < S.h)
    (hm : ∀ (z : Fin 2 → ℤ) (i j : Fin 2),
      Measurable[Drift.sigma (S.haloAt z)] fun b => S.localFlux z b i j)
    (hb : ∀ (z : Fin 2 → ℤ) (i j : Fin 2) (b : Drift), |S.localFlux z b i j| ≤ C * S.δ)
    (he : ∀ (z : Fin 2 → ℤ) (i j : Fin 2),
      ∫ b, S.localFlux z b i j ∂S.μ = ∫ b, S.localFlux 0 b i j ∂S.μ) :
    ∑ z ∈ tileBox (S.halfTiles L₀), ∫ b, term S φ z b ∂S.μ = 0 := by
  have hint (z : Fin 2 → ℤ) (i j : Fin 2) : Integrable (fun b => S.localFlux z b i j) S.μ := by
    have hU : MeasurableSet (S.haloAt z) := (Spaces.isOpen_openSquare _ _).measurableSet
    have h1 : Measurable fun b => S.localFlux z b i j :=
      (hm z i j).mono (Drift.sigma_le hU) le_rfl
    exact Integrable.of_bound h1.aestronglyMeasurable (C * S.δ) (.of_forall (hb z i j))
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => ∫ d, S.localFlux 0 d i j ∂S.μ
  set E : Plane := matVec A unitX
  have h1 (z : Fin 2 → ℤ) : ∫ b, term S φ z b ∂S.μ = ⟪S.h ^ 2 • tileGrad S φ z, E⟫ := by
    simp only [term, inner_matVec_unitX]
    rw [integral_const_mul, integral_add ((hint z 0 0).const_mul _) ((hint z 1 0).const_mul _),
      integral_const_mul, integral_const_mul, he z 0 0, he z 1 0, real_inner_smul_left,
      inner_matVec_unitX]
    rfl
  simp only [h1]
  rw [← sum_inner]
  unfold tileGrad Scales.halfTiles
  rw [sum_tileGrad hT hφ hh (le_side hh), inner_zero_left]

end FluxSum

open FluxSum in
/-- (13.1), §13.1: `Sharp.Test.FluxSum`, from `Sharp.Test.Numbers`, `Bg.OddTiles`,
`Sharp.Test.LocalFlux` and `Sharp.LocalSums`. -/
theorem Sharp.Test.FluxSum.proof_of (hN : Sharp.Test.Numbers.Stmt) (hT : Bg.OddTiles.Stmt)
    (hF : Sharp.Test.LocalFlux.Stmt) (hL : Sharp.LocalSums.Stmt) : Sharp.Test.FluxSum.Stmt := by
  intro μ _ Q hlaw A hA
  obtain ⟨C, hC, hF'⟩ := hF
  obtain ⟨P₀, hP⟩ := hN μ Q hlaw A hA
  refine ⟨P₀, fun Cst P hCst hPP => ?_⟩
  obtain ⟨η₀, hη₀, hη⟩ := hP Cst P hCst hPP
  refine ⟨η₀, hη₀, fun η hηm hind φ L₀ hL₀ hφ => ?_⟩
  have hlarge := hη η hηm hind (1 / 100) (by norm_num)
  obtain ⟨M, hM⟩ := hφ.continuous_gradient.bounded_above_of_compact_support
    hφ.hasCompactSupport_gradient
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set S := Scales.family μ Q A Cst P η with hS
  have hfacts : ∀ᶠ n : ℕ in atTop, Sharp.IsLarge (S (2 ^ n)) (1 / 100) ∧
      ∀ (z : Fin 2 → ℤ) (i j : Fin 2),
        Measurable[Drift.sigma ((S (2 ^ n)).haloAt z)]
            (fun b => (S (2 ^ n)).localFlux z b i j) ∧
          (∀ b, |(S (2 ^ n)).localFlux z b i j| ≤ C * (S (2 ^ n)).δ) ∧
          ∫ b, (S (2 ^ n)).localFlux z b i j ∂μ = ∫ b, (S (2 ^ n)).localFlux 0 b i j ∂μ := by
    refine hlarge.mono fun n hn => ⟨hn, fun z i j => ?_⟩
    have h := hF' (S (2 ^ n)) hlaw hηm.1 hn.one_le_r₀ hn.odd_N (le_trans (by norm_num) hn.le_N)
      (δ_mem hn) hn.σ_mem z i j
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hsum := hL μ Q A Cst P η hlaw hηm.1
    (fun n => tileBox ((S (2 ^ n)).halfTiles L₀))
    (fun n => term (S (2 ^ n)) φ)
    (fun n _ => 2 * M * C * ((S (2 ^ n)).h ^ 2 * (S (2 ^ n)).δ))
    ((2 * L₀ + 3) ^ 2 * (2 * M * C) ^ 2) (1 / 10) (by norm_num)
    (hfacts.mono fun n hn z _ => ⟨measurable_term fun i j => (hn.2 z i j).1,
      .of_forall fun _ => abs_term_le hM0 hM fun i j => (hn.2 z i j).2.1 _⟩)
    (hlarge.mono fun n hn => sum_sq_le hn hL₀.le _)
  filter_upwards [hsum] with b hb ε hε
  filter_upwards [hb ε hε, hfacts] with n hn hfn
  have : IsProbabilityMeasure (S (2 ^ n)).μ := ‹IsProbabilityMeasure μ›
  have h0 : ∑ z ∈ tileBox ((S (2 ^ n)).halfTiles L₀), ∫ d, term (S (2 ^ n)) φ z d ∂μ = 0 :=
    sum_integral_term hT hφ (h_pos hfn.1) (fun z i j => (hfn.2 z i j).1)
      (fun z i j => (hfn.2 z i j).2.1) (fun z i j => (hfn.2 z i j).2.2)
  rw [Finset.sum_sub_distrib, h0, sub_zero] at hn
  exact hn

end PlanarDrift
