module

public import PlanarDrift.Statements.Residual.Comparison
public import PlanarDrift.Proofs.Residual.LeadingA.Bad

/-! Lemma 11.7 for one set of data, §11.4: the bound of `∫ (ê_z - ẽ)·𝓑φ` in `L²(μ)` by the
powers of `g_{r₀}`. On `𝒢(□_z)` the average of (11.9) over the completions, off `𝒢(□_z)` the
fourth moment. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.LeadingLocal

variable {S : Scales}

/-- What Lemma 11.7 uses about the data `S`; `u` is the number `g_{r₀}`. -/
structure LocalData (S : Scales) (δ₁ C₁ B₀ u : ℝ) : Prop where
  eta_pos : 0 < S.η
  one_le : 1 ≤ S.r₀
  odd_N : Odd S.N
  four_le : 4 ≤ S.N
  delta_pos : 0 < S.δ
  delta_le : S.δ ≤ 1
  delta_small : S.δ ≤ δ₁
  sigma_mem : S.σ ∈ Icc (1 / 2 : ℝ) 2
  u_eq : coupling S.η S.Q S.r₀ = u
  u_pos : 0 < u
  u_le : u ≤ 1
  P_nonneg : 0 ≤ S.P
  B₀_nonneg : 0 ≤ B₀
  N_large : C₁ * (1 + S.P * Real.log u⁻¹) ≤ S.N
  bad : ∀ z, S.μ (S.good z)ᶜ ≤ ENNReal.ofReal (u ^ (9 * S.P / 10))
  moment : ∀ x : Plane, ∫⁻ b, residualNorm S.η S.r₀ x b ^ (4 : ℝ) ∂S.μ ≤
    ENNReal.ofReal (u ^ (-B₀))

/-- The integral of `ẽ·𝓑φ` with the origin at `w`. -/
lemma trueInt_eq_rescale (S : Scales) (w : Plane) (b : Drift) (φ : Plane → Plane) :
    S.trueInt φ b = ∫ y, ⟪rescale (S.r₀ • w) S.r₀ (S.r₀ • residual S.η b S.r₀) y,
      resolventOp S.σ (fun y => φ (y + w)) y⟫ := by
  rw [Scales.trueInt, ← integral_add_right_eq_self (μ := volume) _ w]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [op_translate, trueField_apply, rescale, Pi.smul_apply, smul_add]
  rw [add_comm (S.r₀ • y)]

/-- (11.9) for the integrals of `ẽ`: the origin is moved to the centre of `□_z`. -/
lemma trueInt_unique {δ₁ C₁ B₀ u : ℝ}
    (h : ∀ (μ : Measure Drift) (Q η P : ℝ) (N : ℕ) (δ s : ℝ) (X : Plane)
      (b d : Drift), QuotientSetting μ Q η P N δ s s X b d → IsGoodHalo μ Q η P N δ s X b →
      δ ≤ δ₁ → 0 < coupling η Q s → coupling η Q s ≤ 1 → 0 ≤ P →
      C₁ * (1 + P * Real.log (coupling η Q s)⁻¹) ≤ N →
      ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ (φ : Plane → Plane) (B : ℝ), IsCkTest 2 1 (openSquare 0 4) B φ →
        |(∫ y, ⟪rescale X s (s • residual η b s) y, resolventOp σ φ y⟫) -
            ∫ y, ⟪rescale X s (s • residual η d s) y, resolventOp σ φ y⟫| ≤
          coupling η Q s ^ (2 * P) * B)
    (hS : LocalData S δ₁ C₁ B₀ u) {z : Fin 2 → ℤ} {b d : Drift} (hb : b ∈ S.good z)
    (hd : d ∈ S.good z) (hbd : Drift.AgreeOn (S.haloAt z) b d) {φ : Plane → Plane} {B : ℝ}
    (hφ : IsCkTest 2 1 (openSquare (latticePoint z) 4) B φ) :
    |S.trueInt φ b - S.trueInt φ d| ≤ u ^ (2 * S.P) * B := by
  have hu := hS.u_eq
  have h1 := h S.μ S.Q S.η S.P S.N S.δ S.r₀ (S.r₀ • latticePoint z) b d
    { eta_pos := hS.eta_pos
      one_le := hS.one_le
      le := le_rfl
      odd := hS.odd_N
      three_le := by have := hS.four_le; lia
      delta_pos := hS.delta_pos
      delta_le := hS.delta_le
      diffusivity := hS.sigma_mem
      completion := ⟨hbd, hd⟩ } hb hS.delta_small (by rw [hu]; exact hS.u_pos)
    (by rw [hu]; exact hS.u_le) hS.P_nonneg (by rw [hu]; exact hS.N_large) S.σ hS.sigma_mem
    (fun y => φ (y + latticePoint z)) B (isCkTest_translate (by rwa [zero_add]))
  rwa [← trueInt_eq_rescale, ← trueInt_eq_rescale, hu] at h1

/-- Lemma 11.7 for one set of data, with a power of `u = g_{r₀}`. -/
theorem exists_local_le (hC : Model.Continuous.Stmt) (hG : Residual.GoodMeasurable.Stmt)
    (hL : Residual.LocalMean.Stmt) (hE : Residual.CompletionExists.Stmt)
    (hV : Residual.CompletionAverage.Stmt) (hU : Residual.Unique.Stmt) :
    ∃ δ₁ C₁ K : ℝ, 0 < δ₁ ∧ 0 < C₁ ∧ 1 ≤ K ∧ ∀ (S : Scales) (B₀ u : ℝ),
      LocalData S δ₁ C₁ B₀ u → ∀ (z : Fin 2 → ℤ) (φ : Plane → Plane) (B : ℝ),
        IsCkTest 2 1 (openSquare (latticePoint z) 4) B φ →
        eLpNorm (fun b => S.localInt z φ b - S.trueInt φ b) 2 S.μ ≤
          ENNReal.ofReal (K * u ^ (9 * S.P / 40 - B₀ / 4) * B) := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hU⟩ := hU
  obtain ⟨C, hC0, hCb⟩ := exists_abs_trueInt_le hC 1
  obtain ⟨K, hK0, hK⟩ := exists_eLpNorm_trueInt_le hC
  refine ⟨δ₁, C₁, 1 + 2 * C + K, hδ₁, hC₁, by linarith, fun S B₀ u hS z φ B hφ => ?_⟩
  have hη := hS.eta_pos
  have hr : 0 < S.r₀ := one_pos.trans_le hS.one_le
  have hσ : |S.σ - 1| ≤ 1 :=
    abs_le.2 ⟨by linarith [hS.sigma_mem.1], by linarith [hS.sigma_mem.2]⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (by simpa using hφ.bound 0 (by norm_num) 0)
  have hδ := hS.delta_pos.le
  have hu := hS.u_pos
  have hP := hS.P_nonneg
  have hB₀ := hS.B₀_nonneg
  have hGm : MeasurableSet (S.good z) := (hG S.μ S.Q S.η S.P S.δ S.r₀ S.N _ hη hr).1
  have hTm := measurable_trueInt hC hη hr hφ.contDiff
  have hUm := measurableSet_haloAt S z
  have hTb := hCb S z hη hr hS.four_le hδ hσ φ B hφ
  set T := S.trueInt φ
  set D := C * S.δ * B with hD
  have hD0 : 0 ≤ D := by positivity
  have hDC : D ≤ C * B := by
    rw [hD, mul_right_comm]
    exact mul_le_of_le_one_right (by positivity) hS.delta_le
  set F := (S.good z)ᶜ.indicator T
  set I := (S.good z)ᶜ.indicator fun _ : Drift => D
  have hlocal : ∀ b, |S.localInt z φ b| ≤ D := fun b => by
    rw [localInt_eq hC hη hr hS.four_le hδ hGm hφ]
    exact (hL ℝ S.μ (S.haloAt z) (S.good z) hUm hGm).2.2.1 T D hD0 hTb b
  have hLm : Measurable (S.localInt z φ) := by
    rw [funext (localInt_eq hC hη hr hS.four_le hδ hGm hφ)]
    exact ((hL ℝ S.μ (S.haloAt z) (S.good z) hUm hGm).1 T hTm).mono (Drift.sigma_le hUm) le_rfl
  -- the pointwise bound
  have hpt : ∀ᵐ b ∂S.μ, ‖S.localInt z φ b - T b‖ ≤
      (u ^ (2 * S.P) * B + D * badProb S z b) + (I b + ‖F b‖) := by
    filter_upwards [(hE S.μ).1 _ hUm] with b hb
    have hp0 : 0 ≤ badProb S z b := measureReal_nonneg
    by_cases hbG : b ∈ S.good z
    · have h1 := hV S.μ (S.haloAt z) b hb (S.good z) T (T b) (u ^ (2 * S.P) * B) hGm hTm
        fun d hd hbd => trueInt_unique hU hS hbG hd hbd hφ
      rw [← localInt_eq hC hη hr hS.four_le hδ hGm hφ] at h1
      set p := (Drift.condLaw S.μ (S.haloAt z) (Drift.cut (S.haloAt z) b)).real (S.good z)
      have h2 : badProb S z b = 1 - p := probReal_compl_eq_one_sub hGm
      have h3 : F b = 0 := indicator_of_notMem (notMem_compl_iff.2 hbG) _
      have h4 : I b = 0 := indicator_of_notMem (notMem_compl_iff.2 hbG) _
      have hp : p ≤ 1 := measureReal_le_one
      have hp' : 0 ≤ p := measureReal_nonneg
      rw [h3, h4, norm_zero, add_zero, add_zero, Real.norm_eq_abs]
      have h5 : S.localInt z φ b - T b = -(p * T b - S.localInt z φ b) - badProb S z b * T b := by
        rw [h2]; ring
      rw [h5]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_neg]
        exact h1.trans (mul_le_of_le_one_right (by positivity) hp)
      · rw [abs_mul, abs_of_nonneg hp0, mul_comm]
        exact mul_le_mul_of_nonneg_right (hTb b hbG) hp0
    · have h3 : F b = T b := indicator_of_mem hbG _
      have h4 : I b = D := indicator_of_mem hbG _
      rw [h3, h4]
      have h5 : ‖S.localInt z φ b - T b‖ ≤ D + ‖T b‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (hlocal b) _)
      have h6 : 0 ≤ u ^ (2 * S.P) * B + D * badProb S z b := by positivity
      linarith
  -- the four norms
  set e := 9 * S.P / 40 - B₀ / 4 with he
  have hpow : ∀ a : ℝ, e ≤ a → u ^ a ≤ u ^ e := fun a ha =>
    Real.rpow_le_rpow_of_exponent_ge hu hS.u_le ha
  have hbad : ∀ a : ℝ, 0 ≤ a → S.μ (S.good z)ᶜ ^ a ≤ ENNReal.ofReal (u ^ (9 * S.P / 10 * a)) :=
    fun a ha => by
      refine (ENNReal.rpow_le_rpow (hS.bad z) ha).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ha, Real.rpow_mul hu.le]
  have mb := measurable_badProb (S := S) hGm
  have mF : Measurable F := hTm.indicator hGm.compl
  have mI : Measurable I := measurable_const.indicator hGm.compl
  have n1 : eLpNorm (fun _ : Drift => u ^ (2 * S.P) * B) 2 S.μ ≤ ENNReal.ofReal (u ^ e * B) := by
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one,
      Real.enorm_of_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hpow (2 * S.P) (by linarith)) hB)
  have n2 : eLpNorm (fun b => D * badProb S z b) 2 S.μ ≤ ENNReal.ofReal (C * B * u ^ e) := by
    have : (fun b => D * badProb S z b) = D • badProb S z := rfl
    rw [this, eLpNorm_const_smul, Real.enorm_of_nonneg hD0,
      ENNReal.ofReal_mul (p := C * B) (by positivity)]
    gcongr
    exact (eLpNorm_badProb_le hL hGm).trans ((hbad (1 / 2) (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal (hpow _ (by linarith))))
  have n3 : eLpNorm I 2 S.μ ≤ ENNReal.ofReal (C * B * u ^ e) := by
    refine (eLpNorm_indicator_le hGm.compl measurable_const).trans ?_
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one,
      Real.enorm_of_nonneg hD0,
      ENNReal.ofReal_mul (p := C * B) (by positivity)]
    gcongr
    exact (hbad (1 / 4) (by norm_num)).trans (ENNReal.ofReal_le_ofReal (hpow _ (by linarith)))
  have n4 : eLpNorm (fun b => ‖F b‖) 2 S.μ ≤ ENNReal.ofReal (K * B * u ^ e) := by
    rw [eLpNorm_norm F mF.aestronglyMeasurable]
    refine (eLpNorm_indicator_le hGm.compl hTm).trans ?_
    have h1 := hK S z hη hr hS.sigma_mem _ hS.moment φ B hφ
    refine (mul_le_mul' h1 (hbad (1 / 4) (by norm_num))).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hu.le,
      mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hu,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 3
    rw [he]; ring
  refine (eLpNorm_mono_ae_real (hLm.sub hTm).aestronglyMeasurable hpt).trans ?_
  refine ((eLpNorm_add_le (by norm_num)).trans (add_le_add
    ((eLpNorm_add_le (by norm_num)).trans (add_le_add n1 n2))
    ((eLpNorm_add_le (by norm_num)).trans (add_le_add n3 n4)))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end PlanarDrift.LeadingLocal
