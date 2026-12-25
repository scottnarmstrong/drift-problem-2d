module

public import PlanarDrift.Proofs.Good.AssemblyWeighted
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Frac

/-! Section 8, the sum over the Whitney squares in the form in which the proof of Proposition 4.6
applies it, §8.2: from `Good.WhitneyPairing`, for a field `G` with the bound of
`Good.WhitneyLocal` and a field `Ψ` whose norm of order `1/10` is bounded by integrals over the
doubled square. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

theorem sqrt_sum_le {I J L ℓ : ℝ} (hI : 0 ≤ I) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hℓ1 : ℓ ≤ 1) :
    √I + √J + ℓ * √L ≤ 3 * √(I + J + L) := by
  have h1 : √I ≤ √(I + J + L) := Real.sqrt_le_sqrt (by linarith)
  have h2 : √J ≤ √(I + J + L) := Real.sqrt_le_sqrt (by linarith)
  have h3 : √L ≤ √(I + J + L) := Real.sqrt_le_sqrt (by linarith)
  have h4 := mul_le_of_le_one_left (Real.sqrt_nonneg L) hℓ1
  linarith

/-- A square of the Whitney family of a subset of the unit square has a side of at most one. -/
theorem side_le_one {U : Set Plane} (hU : U ⊆ openSquare 0 1) {y : Plane} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : openSquare y (4 * ℓ) ⊆ U) : ℓ ≤ 1 := by
  have h1 := measure_mono (μ := volume) (h.trans hU)
  rw [Norms.volume_openSquare y (by positivity), Norms.volume_openSquare 0 zero_le_one,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  nlinarith

/-- The hypothesis on `Ψ` in `Good.WhitneyPairing`, from two integrals over the doubled square. -/
theorem half_add_half_le {W : Set Plane} (hW : MeasurableSet W) {a b : Plane → ℝ≥0∞} {d : Plane → ℝ}
    {ℓ : ℝ} (hd : ∀ x ∈ W, ℓ ≤ d x) :
    (∫⁻ x in W, a x ^ 2) ^ (1 / 2 : ℝ) + ENNReal.ofReal ℓ * (∫⁻ x in W, b x ^ 2) ^ (1 / 2 : ℝ) ≤
      2 * (∫⁻ x in W, (a x + ENNReal.ofReal (d x) * b x) ^ 2) ^ (1 / 2 : ℝ) := by
  have h1 : (∫⁻ x in W, a x ^ 2) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x in W, (a x + ENNReal.ofReal (d x) * b x) ^ 2) ^ (1 / 2 : ℝ) := by
    gcongr with x
    exact le_self_add
  have h2 : ENNReal.ofReal ℓ * (∫⁻ x in W, b x ^ 2) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x in W, (a x + ENNReal.ofReal (d x) * b x) ^ 2) ^ (1 / 2 : ℝ) := by
    have e : ENNReal.ofReal ℓ = (ENNReal.ofReal ℓ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [e, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← lintegral_const_mul' _ _ (by simp)]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    filter_upwards [ae_restrict_mem hW] with x hx
    rw [← mul_pow]
    gcongr
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hd x hx)) _).trans le_add_self
  rw [two_mul]
  exact add_le_add h1 h2

theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem lintegral_mul_sq (s : Set Plane) {k : ℝ≥0∞} (F : Plane → ℝ≥0∞) (hk : k ≠ ∞) :
    (∫⁻ x in s, (k * F x) ^ 2) ^ (1 / 2 : ℝ) = k * (∫⁻ x in s, F x ^ 2) ^ (1 / 2 : ℝ) := by
  simp_rw [mul_pow]
  rw [lintegral_const_mul' _ _ (by simp [hk]), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    rpow_half_sq]

/-- The square root of an integral of a nonnegative function. -/
theorem ofReal_sqrt_integral {s : Set Plane} (hs : MeasurableSet s) {g : Plane → ℝ}
    (hg : IntegrableOn g s) (hg0 : ∀ x ∈ s, 0 ≤ g x) :
    ENNReal.ofReal √(∫ x in s, g x) =
      (∫⁻ x in s, (ENNReal.ofReal (g x) ^ (1 / 2 : ℝ)) ^ 2) ^ (1 / 2 : ℝ) := by
  simp_rw [NormsGrid.rpow_half_sq]
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg hs hg0) (by norm_num),
    ofReal_integral_eq_lintegral_ofReal hg ((ae_restrict_mem hs).mono hg0)]

/-- The weighted integral of the bound of `Ψ`: `dist² dist^{-1/24} ≤ 1`. -/
theorem lintegral_beta_le {U : Set Plane} (hUo : IsOpen U) (hU : U ⊆ openSquare 0 1)
    {a b : Plane → ℝ≥0∞} (hb : AEMeasurable b (volume.restrict U)) {Ka Kb : ℝ} (hKa : 0 ≤ Ka)
    (hKb : 0 ≤ Kb)
    (hKa' : ∫⁻ x in U, a x ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ≤
      ENNReal.ofReal Ka)
    (hKb' : ∫⁻ x in U, b x ^ 2 ≤ ENNReal.ofReal Kb) :
    ∫⁻ x in U, (a x + ENNReal.ofReal (Metric.infDist x Uᶜ) * b x) ^ 2 *
      ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ≤ ENNReal.ofReal (2 * (Ka + Kb)) := by
  calc _ ≤ ∫⁻ x in U, 2 * (a x ^ 2 *
        ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) + b x ^ 2) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
        have hd0 := infDist_compl_pos hUo hU hx
        have hd1 := infDist_lt_one hU hx
        set w := ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) with hw
        set D := ENNReal.ofReal (Metric.infDist x Uᶜ) with hD
        have hDw : D ^ 2 * w ≤ 1 := by
          rw [hD, hw, ← ENNReal.ofReal_pow hd0.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_one, ← Real.rpow_natCast, ← Real.rpow_add hd0]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hd0.le hd1.le (by norm_num))
        have hsq : (a x + D * b x) ^ 2 ≤ 2 * (a x ^ 2 + (D * b x) ^ 2) := by
          have := ENNReal.rpow_add_le_mul_rpow_add_rpow (a x) (D * b x) (p := 2) (by norm_num)
          norm_num at this
          exact_mod_cast this
        calc (a x + D * b x) ^ 2 * w ≤ 2 * (a x ^ 2 + (D * b x) ^ 2) * w := by gcongr
          _ = 2 * (a x ^ 2 * w + (D ^ 2 * w) * b x ^ 2) := by ring
          _ ≤ 2 * (a x ^ 2 * w + 1 * b x ^ 2) := by gcongr
          _ = _ := by rw [one_mul]
    _ = 2 * ((∫⁻ x in U, a x ^ 2 *
        ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ))) + ∫⁻ x in U, b x ^ 2) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right' _ (hb.pow_const 2)]
    _ ≤ 2 * (ENNReal.ofReal Ka + ENNReal.ofReal Kb) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add hKa hKb, ENNReal.ofReal_mul (p := 2) (by norm_num)]
        simp

/-- The sum over the Whitney squares. `g` is the density of the data in `Good.WhitneyLocal`; the
integrals `Ka`, `Kb` bound `Ψ`. -/
theorem whitney_pairing_le (hP : Good.WhitneyPairing.Stmt) : ∃ CP : ℝ, 0 < CP ∧
    ∀ U : Set Plane, IsOpen U → U ⊆ openSquare 0 1 → ∀ (G Ψ : Plane → Plane) (g : Plane → ℝ)
    (a b : Plane → ℝ≥0∞) (c c' Ig Ka Kb : ℝ), MemLp G 2 (volume.restrict U) →
    MemLp Ψ 2 (volume.restrict U) → IntegrableOn g U → (∀ x ∈ U, 0 ≤ g x) →
    AEMeasurable a (volume.restrict U) → AEMeasurable b (volume.restrict U) →
    0 ≤ c → 0 ≤ c' → 0 ≤ Ka → 0 ≤ Kb → ∫ x in U, g x ≤ Ig →
    ∫⁻ x in U, a x ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ≤
      ENNReal.ofReal Ka →
    ∫⁻ x in U, b x ^ 2 ≤ ENNReal.ofReal Kb →
    (∀ (y : Plane) (ℓ : ℝ), 0 < ℓ → openSquare y (4 * ℓ) ⊆ U →
      ENNReal.ofReal ℓ * negNorm (1 / 10) y ℓ G ≤
        ENNReal.ofReal (c * ℓ ^ (-(1 / 48) : ℝ) * (3 * √(∫ x in openSquare y ℓ, g x)))) →
    (∀ (y : Plane) (ℓ : ℝ), 0 < ℓ → openSquare y (4 * ℓ) ⊆ U →
      ENNReal.ofReal ℓ * posNorm (1 / 10) y ℓ Ψ ≤ ENNReal.ofReal c' *
        ((∫⁻ x in openSquare y (2 * ℓ), a x ^ 2) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal ℓ * (∫⁻ x in openSquare y (2 * ℓ), b x ^ 2) ^ (1 / 2 : ℝ))) →
    |∫ x in U, ⟪G x, Ψ x⟫| ≤ CP * (3 * c * √Ig) * (2 * c' * √(2 * (Ka + Kb))) := by
  obtain ⟨CP, hCP, hP⟩ := hP
  refine ⟨CP, hCP, ?_⟩
  intro U hUo hU G Ψ g a b c c' Ig Ka Kb hG hΨ hg hg0 ha hb hc hc' hKa hKb hIg hKa' hKb' h1 h2
  replace hP := hP U hUo ((Spaces.isBounded_openSquare 0 1).subset hU) G Ψ
    (fun x => ENNReal.ofReal (3 * c) * ENNReal.ofReal (g x) ^ (1 / 2 : ℝ))
    (fun x => ENNReal.ofReal (2 * c') * (a x + ENNReal.ofReal (Metric.infDist x Uᶜ) * b x)) hG hΨ
    (((hg.aemeasurable.ennreal_ofReal).pow_const _).const_mul _)
    ((ha.add (((Metric.continuous_infDist_pt _).measurable.ennreal_ofReal.aemeasurable).mul
      hb)).const_mul _) (by
      intro y ℓ hℓ hsub hdist
      have h1U : openSquare y ℓ ⊆ U := (openSquare_mono y (by linarith)).trans hsub
      have hm := (Spaces.isOpen_openSquare y ℓ).measurableSet
      refine ⟨(h1 y ℓ hℓ hsub).trans ?_, (h2 y ℓ hℓ hsub).trans ?_⟩
      · rw [show c * ℓ ^ (-(1 / 48) : ℝ) * (3 * √(∫ x in openSquare y ℓ, g x)) =
          ℓ ^ (-(1 / 48) : ℝ) * (3 * c * √(∫ x in openSquare y ℓ, g x)) by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          lintegral_mul_sq _ _ ENNReal.ofReal_ne_top,
          ofReal_sqrt_integral hm (hg.mono_set h1U) fun x hx => hg0 x (h1U hx)]
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        exact ENNReal.rpow_le_rpow (lintegral_mono_set (openSquare_mono y (by linarith)))
          (by norm_num)
      · rw [lintegral_mul_sq _ _ ENNReal.ofReal_ne_top, mul_comm 2 c', ENNReal.ofReal_mul hc',
          mul_assoc]
        refine mul_le_mul_right ?_ _
        simpa using half_add_half_le (Spaces.isOpen_openSquare y (2 * ℓ)).measurableSet
          (a := a) (b := b) fun x hx => (hdist x hx).1)
  have hB := lintegral_beta_le hUo hU hb hKa hKb hKa' hKb'
  have hA : (∫⁻ x in U, (ENNReal.ofReal (3 * c) * ENNReal.ofReal (g x) ^ (1 / 2 : ℝ)) ^ 2) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal (3 * c * √Ig) := by
    rw [lintegral_mul_sq _ _ ENNReal.ofReal_ne_top, ← ofReal_sqrt_integral hUo.measurableSet hg hg0,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have hB' : (∫⁻ x in U, (ENNReal.ofReal (2 * c') *
      (a x + ENNReal.ofReal (Metric.infDist x Uᶜ) * b x)) ^ 2 *
      ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 * c' * √(2 * (Ka + Kb))) := by
    simp_rw [mul_pow, mul_assoc]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_sq, ← mul_assoc,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * c'),
      Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hB (by norm_num)) _
  have hfin := hP.trans (mul_le_mul' (mul_le_mul' le_rfl hA) hB')
  rwa [← ENNReal.ofReal_mul hCP.le, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin

end PlanarDrift
