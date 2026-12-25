module

public import PlanarDrift.Statements.Bg.Eigenvalue
public import PlanarDrift.Proofs.Bg.Lipschitz.Charts
import PlanarDrift.Proofs.Bg.Basic.L2
import PlanarDrift.Proofs.Bg.Basic.Laplacian
import PlanarDrift.Proofs.Bg.LayerCutoff.Main
import PlanarDrift.Proofs.Bg.LipH10LayerLocal.Main
import PlanarDrift.Proofs.Bg.Lipschitz.Layer
import PlanarDrift.Proofs.Bg.Lipschitz.LayerNorm
import PlanarDrift.Proofs.Bg.MollifyLaplace.Main
import PlanarDrift.Proofs.Model.KilledB.Basic

/-! Target `Bg.TestLaplacian` (§13.3), from `Bg.LipH10LayerLocal`, `Bg.LayerCutoff` and
`Bg.MollifyLaplace`. The solution `ψ` of `-Δψ = F` is multiplied by the cutoff function `χ` of the
layer of width `t = q⁸` and mollified. The function `R = (1-χ) F + 2 ∇ψ·∇χ + ψ Δχ` vanishes outside
the layer of width `2t`, where its norm in `L²` is at most `C t^{-1/2}`, and that of `w` is at most
`(2t)^{5/8}` times `layerNorm`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

namespace TestLaplacian

variable {U : Set Plane} {F ψ χ : Plane → ℝ} {p : Plane → Plane}

/-- The equation of `χ ψ`: its Laplacian is `-χ F + 2 ∇ψ·∇χ + ψ Δχ`. -/
theorem integral_cutoff_laplacian (hF : MemLp F 2 (volume.restrict U)) (hψ : IsH1 U ψ p)
    (heq : ∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x)
    (hχ : IsTest U χ) {φ : Plane → ℝ} (hφ : IsTest univ φ) :
    ∫ x in U, χ x * ψ x * Δ φ x =
      ∫ x in U, (-(χ x * F x) + 2 * ⟪p x, ∇ χ x⟫ + ψ x * Δ χ x) * φ x := by
  have hη : IsTest U fun x => χ x * φ x := hχ.smooth_mul' hφ.contDiff
  have hΔ := KilledB.memLp_laplacian_test hχ 2 (volume.restrict U)
  have hχF : Integrable (fun x => F x * (χ x * φ x)) (volume.restrict U) :=
    hF.integrable_mul (hη.memLp 2 _)
  have m1 : MemLp (fun x => φ x * Δ χ x) 2 (volume.restrict U) :=
    Spaces.memLp_test_mul hφ hΔ
  have i1 : Integrable (fun x => ψ x * (φ x * Δ χ x)) (volume.restrict U) :=
    hψ.memLp.integrable_mul m1
  have i2 : Integrable (fun x => ψ x * Δ (fun y => χ y * φ y) x) (volume.restrict U) :=
    hψ.memLp.integrable_mul (KilledB.memLp_laplacian_test hη 2 _)
  have i4 : Integrable (fun x => χ x * ψ x * Δ φ x) (volume.restrict U) :=
    (Spaces.memLp_test_mul hχ hψ.memLp).integrable_mul (KilledB.memLp_laplacian_test hφ 2 _)
  have hmul := Basic.laplacian_mul hχ.contDiff hφ.contDiff
  have i3 : Integrable (fun x => ψ x * (⟪∇ φ x, ∇ χ x⟫ + φ x * Δ χ x)) (volume.restrict U) := by
    refine (((i2.sub i4).add i1).const_mul (1 / 2)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hmul, real_inner_comm (∇ χ x)]
    ring
  have i5 : Integrable (fun x => φ x * ⟪p x, ∇ χ x⟫) (volume.restrict U) := by
    refine ((hψ.gradMemLp.norm.integrable_mul
      ((Spaces.memLp_test_mul hφ (hχ.memLp_gradient 2 (volume.restrict U)).norm).norm))).mono'
      (hφ.continuous.aestronglyMeasurable.mul (hψ.gradMemLp.aestronglyMeasurable.inner
        (hχ.memLp_gradient 2 _).aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply, norm_mul, norm_norm]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  -- the equation for `ψ`, tested with `χ φ`
  have e1 := KilledB.integral_inner_gradient hψ hη (φ := fun _ => 1) contDiff_const
  have h1 : ∀ x : Plane, ∇ (fun _ : Plane => (1 : ℝ)) x = 0 := fun x => by simp [gradient]
  simp only [one_mul, h1, inner_zero_left, zero_add] at e1
  rw [heq _ hη] at e1
  -- the definition of `∇ψ`, tested with `φ ∇χ`
  have e2 := KilledB.integral_inner_gradient hψ hχ hφ.contDiff
  have e3 : ∫ x in U, χ x * ψ x * Δ φ x =
      (∫ x in U, ψ x * Δ (fun y => χ y * φ y) x) -
        2 * (∫ x in U, ψ x * (⟪∇ φ x, ∇ χ x⟫ + φ x * Δ χ x)) +
        ∫ x in U, ψ x * (φ x * Δ χ x) := by
    have j : Integrable (fun x => ψ x * Δ (fun y => χ y * φ y) x -
        2 * (ψ x * (⟪∇ φ x, ∇ χ x⟫ + φ x * Δ χ x))) (volume.restrict U) :=
      i2.sub (i3.const_mul 2)
    rw [← integral_const_mul, ← integral_sub i2 (i3.const_mul 2), ← integral_add j i1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hmul, real_inner_comm (∇ χ x)]
    ring
  have e4 : ∫ x in U, (-(χ x * F x) + 2 * ⟪p x, ∇ χ x⟫ + ψ x * Δ χ x) * φ x =
      -(∫ x in U, F x * (χ x * φ x)) + 2 * (∫ x in U, φ x * ⟪p x, ∇ χ x⟫) +
        ∫ x in U, ψ x * (φ x * Δ χ x) := by
    have j0 : Integrable (fun x => -(F x * (χ x * φ x))) (volume.restrict U) := hχF.neg
    have j : Integrable (fun x => -(F x * (χ x * φ x)) + 2 * (φ x * ⟪p x, ∇ χ x⟫))
        (volume.restrict U) := j0.add (i5.const_mul 2)
    rw [← integral_const_mul, ← integral_neg, ← integral_add j0 (i5.const_mul 2),
      ← integral_add j i1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    ring
  rw [e3, e4, e1, e2]
  ring

/-- The three bounds of §13.3 in the layer of width `2 q⁸`: one constant `B` for the norms of
`F`, `∇ψ` and `ψ`. -/
theorem exists_layer_bounds (hL : Bg.LipH10LayerLocal.Stmt) (hU : IsLipschitzDomain U)
    (hF : MemLp F 2 (volume.restrict U)) (hψ : IsH10 U ψ p)
    (heq : ∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x) :
    ∃ B : ℝ, 0 ≤ B ∧ eLpNorm F 2 (volume.restrict U) ≤ ENNReal.ofReal B ∧ ∀ q : ℝ, 0 < q →
      eLpNorm p 2 (volume.restrict (Lip.layer U (2 * q ^ 8))) ≤ ENNReal.ofReal (B * q ^ 4) ∧
      eLpNorm ψ 2 (volume.restrict (Lip.layer U (2 * q ^ 8))) ≤ ENNReal.ofReal (B * q ^ 12) := by
  obtain ⟨C₁, h1⟩ := Bg.LipLayer.proof U hU 0 le_rfl one_pos
  obtain ⟨C₂, K, hC₂, hK, h2⟩ := hL U hU
  have hs : ∀ t, Lip.layer U t ⊆ U := fun t => sep_subset _ _
  set A := ∫ x in U, F x ^ 2 with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hp : ∀ t, 0 < t → ∫ x in Lip.layer U t, ‖p x‖ ^ 2 ≤ |C₁| * t * A := fun t ht => by
    have := h1 F ψ p hF.aestronglyMeasurable (by simpa [IntegrableOn] using hF.integrable_sq) hψ
      (by simpa using heq) t ht
    simp only [neg_zero, Real.rpow_zero, mul_one, zero_div, sub_zero, Real.rpow_one] at this
    exact this.trans (by gcongr; exact le_abs_self _)
  set Q := A + 2 * |C₁| * A + 8 * C₂ * K * |C₁| * A with hQ
  have q0 : 0 ≤ 2 * |C₁| * A := by positivity
  have q1 : 0 ≤ 8 * C₂ * K * |C₁| * A := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨√Q, Real.sqrt_nonneg _, ?_, fun q hq => ⟨?_, ?_⟩⟩
  · rw [eLpNorm_two_eq_ofReal_sqrt hF]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  · rw [eLpNorm_two_eq_ofReal_sqrt
      (hψ.gradMemLp.mono_measure (Measure.restrict_mono (hs _) le_rfl))]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    rw [mul_pow, Real.sq_sqrt hQ0]
    calc _ ≤ |C₁| * (2 * q ^ 8) * A := hp _ (by positivity)
      _ = 2 * |C₁| * A * (q ^ 4) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · rw [eLpNorm_two_eq_ofReal_sqrt
      (hψ.memLp.mono_measure (Measure.restrict_mono (hs _) le_rfl))]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    rw [mul_pow, Real.sq_sqrt hQ0]
    simp only [Real.norm_eq_abs, sq_abs]
    calc _ ≤ C₂ * (2 * q ^ 8) ^ 2 * ∫ x in Lip.layer U (K * (2 * q ^ 8)), ‖p x‖ ^ 2 :=
          h2 ψ p hψ _ (by positivity)
      _ ≤ C₂ * (2 * q ^ 8) ^ 2 * (|C₁| * (K * (2 * q ^ 8)) * A) := by
          gcongr; exact hp _ (by positivity)
      _ = 8 * C₂ * K * |C₁| * A * (q ^ 12) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

/-- A cutoff function is flat outside the layer. -/
theorem flat_off_layer (hU : IsOpen U) {t : ℝ} (h1 : ∀ x ∈ U, t ≤ Metric.infDist x Uᶜ → χ x = 1)
    {x : Plane} (hx : x ∈ U) (hxt : t < Metric.infDist x Uᶜ) :
    χ x = 1 ∧ ∇ χ x = 0 ∧ Δ χ x = 0 := by
  have h : χ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hU.mem_nhds hx, (Metric.continuous_infDist_pt Uᶜ).continuousAt.eventually
      (lt_mem_nhds hxt)] with y hy hyt using h1 y hy hyt.le
  refine ⟨h.eq_of_nhds, ?_, ?_⟩
  · rw [gradient, h.fderiv_eq]; simp
  · rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds,
      KilledB.laplacian_eq_sum_test contDiff_const]
    simp

/-- The norm of `c ‖v‖`. -/
private lemma eLpNorm_const_mul_norm_le {E : Type*} [NormedAddCommGroup E] {ν : Measure Plane}
    {v : Plane → E} {c b : ℝ} (hc : 0 ≤ c) (hv : AEStronglyMeasurable v ν)
    (h : eLpNorm v 2 ν ≤ ENNReal.ofReal b) :
    eLpNorm (fun x => c * ‖v x‖) 2 ν ≤ ENNReal.ofReal (c * b) := by
  have h1 := eLpNorm_const_smul c (fun x => ‖v x‖) 2 ν
  rw [eLpNorm_norm _ hv, Real.enorm_of_nonneg hc] at h1
  rw [ENNReal.ofReal_mul hc]
  exact h1.trans_le (mul_le_mul_right h _)

end TestLaplacian

open TestLaplacian

theorem Bg.TestLaplacian.proof_of (hL : Bg.LipH10LayerLocal.Stmt) (hX : Bg.LayerCutoff.Stmt)
    (hM : Bg.MollifyLaplace.Stmt) : Bg.TestLaplacian.Stmt := by
  intro U hU F ψ p hF hψ heq M ε hε
  obtain ⟨C, hC, hX⟩ := hX
  obtain ⟨B, hB, hFB, hlay⟩ := exists_layer_bounds hL hU hF hψ heq
  obtain ⟨T, hT, hTU⟩ := Lip.exists_layer_eq hU.isBounded
  have hUm := hU.isOpen.measurableSet
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  -- the width of the layer and the precision of the mollification
  set D := B + 2 * M' * (B * (1 + 3 * C)) with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨q, hq, hq1, hqD⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ D * q ≤ ε / 2 := by
    refine ⟨min 1 (ε / (2 * (D + 1))), by positivity, min_le_left _ _, ?_⟩
    calc D * min 1 (ε / (2 * (D + 1))) ≤ (D + 1) * (ε / (2 * (D + 1))) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = ε / 2 := by field_simp
  have hq12 : B * q ^ 12 ≤ ε / 2 :=
    (mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_of_le_one hq.le hq1 (by norm_num)) (by positivity) hD0).trans hqD
  have hqp : 2 * M' * (B * (1 + 3 * C)) * q ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) hq.le).trans hqD
  obtain ⟨hpq, hψq⟩ := hlay q hq
  set L := Lip.layer U (2 * q ^ 8) with hLd
  have hLU : L ⊆ U := sep_subset _ _
  have hLm : MeasurableSet L := (Lip.isOpen_layer hU.isOpen _).measurableSet
  have hle : volume.restrict L ≤ volume.restrict U := Measure.restrict_mono hLU le_rfl
  obtain ⟨χ, hχ, hχ01, hχ1, hχb⟩ := hX U hU.isOpen hU.isBounded (q ^ 8) (by positivity)
  have hflat : ∀ x ∈ U \ L, χ x = 1 ∧ ∇ χ x = 0 ∧ Δ χ x = 0 := fun x hx => by
    refine flat_off_layer hU.isOpen hχ1 hx.1 ?_
    have : 2 * q ^ 8 ≤ Metric.infDist x Uᶜ := not_lt.1 fun h => hx.2 ⟨hx.1, h⟩
    linarith [pow_pos hq 8]
  have hoff : ∀ x ∉ tsupport χ, χ x = 0 ∧ ∇ χ x = 0 ∧ Δ χ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx,
      by rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx, map_zero],
      KilledB.laplacian_eq_zero_off hχ hx⟩
  -- the three terms of the residual
  have m1 : MemLp (fun x => ⟪p x, ∇ χ x⟫) 2 (volume.restrict U) := by
    refine (hψ.gradMemLp.norm.const_mul (C / q ^ 8)).of_le
      (hψ.gradMemLp.aestronglyMeasurable.inner (hχ.memLp_gradient 2 _).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (by positivity : 0 ≤ C / q ^ 8), mul_comm]
    exact (norm_inner_le_norm _ _).trans (by gcongr; exact (hχb x).1)
  have m2 : MemLp (fun x => ψ x * Δ χ x) 2 (volume.restrict U) := by
    refine (hψ.memLp.norm.const_mul (C / (q ^ 8) ^ 2)).of_le
      (hψ.memLp.aestronglyMeasurable.mul
        (KilledB.memLp_laplacian_test hχ 2 _).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_mul, norm_norm, Real.norm_of_nonneg (by positivity : 0 ≤ C / (q ^ 8) ^ 2),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hχb x).2 (norm_nonneg _)
  have m3 : MemLp (fun x => χ x * F x) 2 (volume.restrict U) := Spaces.memLp_test_mul hχ hF
  set G : Plane → ℝ := fun x => -(χ x * F x) + 2 * ⟪p x, ∇ χ x⟫ + ψ x * Δ χ x with hG
  have mG : MemLp G 2 (volume.restrict U) := (m3.neg.add (m1.const_mul 2)).add m2
  have hzero : ∀ x ∉ tsupport χ, χ x * ψ x = 0 ∧ G x = 0 := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hoff x hx
    simp only [hG, h1, h2, h3, inner_zero_right, zero_mul, mul_zero, neg_zero, add_zero, and_self]
  have hglob : ∀ f : Plane → ℝ, MemLp f 2 (volume.restrict U) → (∀ x ∉ tsupport χ, f x = 0) →
      MemLp f 2 volume := fun f hf h0 => by
    rw [← memLp_indicator_iff_restrict hUm] at hf
    rwa [indicator_eq_self.2 fun x hx => hχ.support (by_contra fun h => hx (h0 x h))] at hf
  have mv := hglob _ (Spaces.memLp_test_mul hχ hψ.memLp) fun x hx => (hzero x hx).1
  have mG' := hglob _ mG fun x hx => (hzero x hx).2
  obtain ⟨ε', hε', hε1, hε2⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε / 2 ∧
      T ^ (5 / 8 : ℝ) * M' * ε' ≤ ε / 2 := by
    set c := T ^ (5 / 8 : ℝ) * M' with hc
    have hc0 : 0 ≤ c := by positivity
    refine ⟨ε / 2 / (c + 1), by positivity, div_le_self (by positivity) (by linarith), ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith only [hε]
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := hM U (tsupport χ) (fun x => χ x * ψ x) G hU.isOpen hχ.compact
    hχ.support mv mG' hzero (fun φ hφ => by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
          rw [(hzero x fun h => hx (hχ.support h)).1, zero_mul],
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun x => G x * φ x)
          fun x hx => by rw [(hzero x fun h => hx (hχ.support h)).2, zero_mul]]
      exact integral_cutoff_laplacian hF hψ.toIsH1 heq hχ hφ) ε' hε'
  refine ⟨φ, hφ, ?_, fun w hw hwM => ?_⟩
  · -- the distance of `φ` from `ψ`
    have a2 : MemLp (fun x => χ x * ψ x - ψ x) 2 (volume.restrict U) :=
      (Spaces.memLp_test_mul hχ hψ.memLp).sub hψ.memLp
    have h1 : eLpNorm (fun x => χ x * ψ x - ψ x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (ε / 2) := by
      calc _ ≤ eLpNorm (L.indicator ψ) 2 (volume.restrict U) := by
            refine eLpNorm_mono_ae a2.aestronglyMeasurable
              ((ae_restrict_iff' hUm).2 (ae_of_all _ fun x hx => ?_))
            by_cases h : x ∈ L
            · rw [indicator_of_mem h, show χ x * ψ x - ψ x = (χ x - 1) * ψ x by ring, norm_mul]
              refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
                linarith [(hχ01 x).1, (hχ01 x).2]
            · simp [(hflat x ⟨hx, h⟩).1]
        _ = eLpNorm ψ 2 (volume.restrict L) := by
            rw [eLpNorm_indicator_eq_eLpNorm_restrict hLm, Measure.restrict_restrict hLm,
              inter_eq_left.2 hLU]
        _ ≤ _ := hψq.trans (ENNReal.ofReal_le_ofReal hq12)
    calc eLpNorm (fun x => φ x - ψ x) 2 (volume.restrict U)
        = eLpNorm ((fun x => φ x - χ x * ψ x) + fun x => χ x * ψ x - ψ x) 2
            (volume.restrict U) := by
          exact congrArg (eLpNorm · 2 _) (funext fun x => (sub_add_sub_cancel _ _ _).symm)
      _ ≤ ENNReal.ofReal ε' + ENNReal.ofReal (ε / 2) :=
          (eLpNorm_add_le (by norm_num)).trans
            (add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hφ1) h1)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_add hε'.le (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · -- the pairing with `w`
    have hwM' : layerNorm U w ≤ ENNReal.ofReal M' :=
      hwM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hwt : ∀ t, 0 < t → eLpNorm w 2 (volume.restrict (Lip.layer U t)) ≤
        ENNReal.ofReal (t ^ (5 / 8 : ℝ) * M') := fun t ht => by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact (eLpNorm_layer_le hU.isOpen hU.isBounded ht hw.aestronglyMeasurable).trans
        (mul_le_mul_right hwM' _)
    set R : Plane → ℝ := fun x => F x + G x with hR
    have mR : MemLp R 2 (volume.restrict U) := hF.add mG
    have mE : MemLp (fun x => Δ φ x - G x) 2 (volume.restrict U) :=
      (KilledB.memLp_laplacian_test hφ 2 _).sub mG
    have hR0 : ∀ x ∈ U \ L, w x * R x = 0 := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hflat x hx
      simp only [hR, hG, h1, h2, h3, inner_zero_right, one_mul, mul_zero, add_zero, add_neg_cancel]
    -- the residual in the layer
    have hRn : eLpNorm R 2 (volume.restrict L) ≤ ENNReal.ofReal (B * (1 + 3 * C) / q ^ 4) := by
      have b1 : MemLp (fun x => ‖F x‖) 2 (volume.restrict L) := (hF.mono_measure hle).norm
      have b2 : MemLp (fun x => 2 * C / q ^ 8 * ‖p x‖) 2 (volume.restrict L) :=
        (hψ.gradMemLp.mono_measure hle).norm.const_mul _
      have b3 : MemLp (fun x => C / (q ^ 8) ^ 2 * ‖ψ x‖) 2 (volume.restrict L) :=
        (hψ.memLp.mono_measure hle).norm.const_mul _
      have n2 : eLpNorm (fun x => 2 * C / q ^ 8 * ‖p x‖) 2 (volume.restrict L) ≤
          ENNReal.ofReal (2 * C / q ^ 8 * (B * q ^ 4)) :=
         eLpNorm_const_mul_norm_le (by positivity)
          (hψ.gradMemLp.mono_measure hle).aestronglyMeasurable hpq
      have n3 : eLpNorm (fun x => C / (q ^ 8) ^ 2 * ‖ψ x‖) 2 (volume.restrict L) ≤
          ENNReal.ofReal (C / (q ^ 8) ^ 2 * (B * q ^ 12)) :=
         eLpNorm_const_mul_norm_le (by positivity)
          (hψ.memLp.mono_measure hle).aestronglyMeasurable hψq
      have n1 : eLpNorm (fun x => ‖F x‖) 2 (volume.restrict L) ≤ ENNReal.ofReal B := by
        rw [eLpNorm_norm _ (hF.mono_measure hle).aestronglyMeasurable]
        exact (eLpNorm_mono_measure _ hle).trans hFB
      calc eLpNorm R 2 (volume.restrict L)
          ≤ eLpNorm ((fun x => ‖F x‖) + (fun x => 2 * C / q ^ 8 * ‖p x‖) +
              fun x => C / (q ^ 8) ^ 2 * ‖ψ x‖) 2 (volume.restrict L) := by
            refine eLpNorm_mono_real (mR.mono_measure hle).aestronglyMeasurable fun x => ?_
            have e : R x = (1 - χ x) * F x + 2 * ⟪p x, ∇ χ x⟫ + ψ x * Δ χ x := by
              simp only [hR, hG]; ring
            have c1 : ‖(1 - χ x) * F x‖ ≤ ‖F x‖ := by
              rw [norm_mul]
              refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
                linarith [(hχ01 x).1, (hχ01 x).2]
            have c2 : ‖2 * ⟪p x, ∇ χ x⟫‖ ≤ 2 * C / q ^ 8 * ‖p x‖ := by
              rw [norm_mul, Real.norm_ofNat]
              calc _ ≤ 2 * (‖p x‖ * (C / q ^ 8)) := by
                    gcongr
                    exact (norm_inner_le_norm _ _).trans (by gcongr; exact (hχb x).1)
                _ = _ := by ring
            have c3 : ‖ψ x * Δ χ x‖ ≤ C / (q ^ 8) ^ 2 * ‖ψ x‖ := by
              rw [norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hχb x).2 (norm_nonneg _)
            rw [e]
            exact (norm_add₃_le).trans (add_le_add (add_le_add c1 c2) c3)
        _ ≤ ENNReal.ofReal B + ENNReal.ofReal (2 * C / q ^ 8 * (B * q ^ 4)) +
              ENNReal.ofReal (C / (q ^ 8) ^ 2 * (B * q ^ 12)) :=
            (eLpNorm_add_le (by norm_num)).trans
              (add_le_add ((eLpNorm_add_le (by norm_num)).trans (add_le_add n1 n2)) n3)
        _ ≤ _ := by
            rw [← ENNReal.ofReal_add hB (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have e : 2 * C / q ^ 8 * (B * q ^ 4) + C / (q ^ 8) ^ 2 * (B * q ^ 12) =
                B * (3 * C) / q ^ 4 := by field_simp; ring
            have e' : B ≤ B / q ^ 4 := by
              rw [le_div_iff₀ (by positivity)]
              exact mul_le_of_le_one_right hB (pow_le_one₀ hq.le hq1)
            rw [add_assoc, e, mul_add, mul_one, add_div]
            linarith
    have hp1 : |∫ x in U, w x * R x| ≤ ε / 2 := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUm hLU hR0]
      have h58 : (2 * q ^ 8) ^ (5 / 8 : ℝ) ≤ 2 * q ^ 5 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
          ← Real.rpow_natCast q 5]
        norm_num
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_le (one_le_two (α := ℝ))
          (show (5 / 8 : ℝ) ≤ 1 by norm_num)
      refine (Basic.abs_integral_mul_le_of_le (by positivity) (by positivity)
        (hw.mono_measure hle).aestronglyMeasurable (mR.mono_measure hle).aestronglyMeasurable
        (hwt _ (by positivity)) hRn).trans (le_trans ?_ hqp)
      calc _ ≤ 2 * q ^ 5 * M' * (B * (1 + 3 * C) / q ^ 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h58 hM0) (by positivity)
        _ = _ := by field_simp
    have hp2 : |∫ x in U, w x * (Δ φ x - G x)| ≤ ε / 2 := by
      have h := hwt T hT
      rw [hTU] at h
      exact (Basic.abs_integral_mul_le_of_le (by positivity) hε'.le hw.aestronglyMeasurable
        mE.aestronglyMeasurable h
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hφ2)).trans hε2
    have hsum : ∫ x in U, w x * (F x + Δ φ x) =
        (∫ x in U, w x * R x) + ∫ x in U, w x * (Δ φ x - G x) := by
      have j1 : Integrable (fun x => w x * R x) (volume.restrict U) := hw.integrable_mul mR
      have j2 : Integrable (fun x => w x * (Δ φ x - G x)) (volume.restrict U) :=
        hw.integrable_mul mE
      rw [← integral_add j1 j2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hR]
      ring
    rw [hsum]
    exact (abs_add_le _ _).trans (by linarith)

theorem Bg.TestLaplacian.proof : Bg.TestLaplacian.Stmt :=
  Bg.TestLaplacian.proof_of Bg.LipH10LayerLocal.proof Bg.LayerCutoff.proof Bg.MollifyLaplace.proof

end PlanarDrift
