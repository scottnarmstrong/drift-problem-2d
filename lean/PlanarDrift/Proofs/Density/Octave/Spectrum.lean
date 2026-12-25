module

public import PlanarDrift.Proofs.Density.Octave.Decay

/-! Target `Density.Spectrum.Stmt`, from the moments (9.8), §9.1: the expansion of the cosine to the
second order, with the moments of `γ` of the orders zero, two and four. -/

public section

open MeasureTheory Set Metric ProbabilityTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensOctave

lemma abs_cos_sub_le (t : ℝ) : |Real.cos t - 1 + t ^ 2 / 2| ≤ 3 * t ^ 4 := by
  rcases le_total |t| 1 with h | h
  · have h1 := Real.cos_bound h
    have e : Real.cos t - 1 + t ^ 2 / 2 = Real.cos t - (1 - t ^ 2 / 2) := by ring
    rw [e]
    refine h1.trans ?_
    rw [pow_abs, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
    nlinarith [(by positivity : 0 ≤ t ^ 4)]
  · have h1 : 1 ≤ t ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h
    have h2 : t ^ 2 ≤ t ^ 4 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]

/-- The moments of `|γ|` under the induction statement, §9.1. -/
lemma exists_moments (hK : Density.Kill.Stmt) (hR : Density.Ring.Stmt) (hC : Model.Continuous.Stmt)
    (hG : Gauge.Residual.Stmt) (hP : Covariance.Pointwise.Stmt) (hV : Covariance.Stmt)
    (μ : Measure Drift) [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q) (k : ℕ) :
    ∃ D P₀ : ℝ, 0 ≤ D ∧ UnderInduction μ Q P₀ fun Cst _ η R => ∀ ℓ ∈ Icc 1 R, SmearFacts μ η ℓ ∧
      Integrable (fun z => ‖z‖ ^ k * |smearedCov μ η ℓ z|) ∧
      ℓ ^ 2 * ∫ z, ‖z‖ ^ k * |smearedCov μ η ℓ z| ≤
        D * Cst * coupling η Q ℓ * Real.log (coupling η Q ℓ)⁻¹ ^ (k + 2) * ℓ ^ k := by
  have hQ := hμ.nondegenerate
  obtain ⟨C, c, P₀, hC0, hc, h1⟩ := exists_decay hK hR hC μ hμ
  obtain ⟨D, hD, h2⟩ := exists_moment_bound hC0 hc k
  have h3 : UnderInduction μ Q P₀ fun _ _ η _ => ∀ r, 0 < coupling η Q r ∧
      (1 ≤ Real.log (coupling η Q r)⁻¹ ∧ 8 * c ≤ Real.log (coupling η Q r)⁻¹) :=
    .of_eventually hQ ((eventually_le_log_inv 1).and (eventually_le_log_inv _))
  refine ⟨D, max P₀ (max P₀ P₀), hD, (h1.and (underInduction_self.and h3)).mono le_rfl ?_⟩
  intro Cst P η R _ hη _ ⟨hX, ⟨hCst, _, _⟩, hg⟩ ℓ hℓ
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ.1
  obtain ⟨hg0, hl1, hl2⟩ := hg ℓ
  have hS := smearFacts hR hC hG hP hV hμ hη.le hℓ0
  have hm : Measurable (smearedCov μ η ℓ) := by
    rw [smearedCov_eq_avgCov]
    exact measurable_avgCov hS.measurable hS.measurable
  exact ⟨hS, h2 _ Cst _ ℓ hm hCst hg0 hℓ0 hl1 hl2 (hX ℓ hℓ).1 (hX ℓ hℓ).2⟩

/-- The Fourier transform of `γ`, from the moments (9.8), §9.1. -/
theorem _root_.PlanarDrift.Density.Spectrum.proof_of (hK : Density.Kill.Stmt)
    (hR : Density.Ring.Stmt) (hC : Model.Continuous.Stmt) (hG : Gauge.Residual.Stmt)
    (hP : Covariance.Pointwise.Stmt) (hV : Covariance.Stmt) : Density.Spectrum.Stmt := by
  intro μ _ Q hμ
  obtain ⟨D, P₀, hD, h⟩ := exists_moments hK hR hC hG hP hV μ hμ 4
  refine ⟨3 * D, P₀, h.mono le_rfl ?_⟩
  intro Cst P η R _ hη _ hX ℓ hℓ
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ.1
  obtain ⟨hS, hi, hb⟩ := hX ℓ hℓ
  set γ := smearedCov μ η ℓ
  have hγm := hS.integrable.aestronglyMeasurable
  have hi4 : Integrable fun z => ‖z‖ ^ 4 * γ z := by
    refine hi.mono' ((by fun_prop : Continuous fun z : Plane => ‖z‖ ^ 4).aestronglyMeasurable.mul
      hγm) (.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  refine ⟨hS.even, ?_, fun ξ => ?_⟩
  · refine (hS.integrable.add hi4).congr (.of_forall fun z => ?_)
    simp only [Pi.add_apply]
    ring
  have hcos : Integrable fun z : Plane => Real.cos ⟪ξ, z⟫ * γ z :=
    hS.integrable.bdd_mul (c := 1)
      (by fun_prop : Continuous fun z : Plane => Real.cos ⟪ξ, z⟫).aestronglyMeasurable
      (.of_forall fun z => Real.abs_cos_le_one _)
  have hsq := (hS.integrable_sq ξ).const_mul (1 / 2)
  have hcg : Integrable fun z : Plane => Real.cos ⟪ξ, z⟫ * γ z - γ z := hcos.sub hS.integrable
  have e : (∫ z, Real.cos ⟪ξ, z⟫ * γ z) - η ^ 2 * runningStrength μ η ℓ * ‖ξ‖ ^ 2 =
      ∫ z, (Real.cos ⟪ξ, z⟫ * γ z - γ z + 1 / 2 * (⟪ξ, z⟫ ^ 2 * γ z)) := by
    rw [integral_add hcg hsq, integral_sub hcos hS.integrable, integral_const_mul,
      hS.integral_eq_zero, hS.integral_sq]
    ring
  rw [e]
  have h1 : |∫ z, (Real.cos ⟪ξ, z⟫ * γ z - γ z + 1 / 2 * (⟪ξ, z⟫ ^ 2 * γ z))| ≤
      ∫ z, 3 * ‖ξ‖ ^ 4 * (‖z‖ ^ 4 * |γ z|) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun z => ?_)
    have e1 : Real.cos ⟪ξ, z⟫ * γ z - γ z + 1 / 2 * (⟪ξ, z⟫ ^ 2 * γ z) =
        (Real.cos ⟪ξ, z⟫ - 1 + ⟪ξ, z⟫ ^ 2 / 2) * γ z := by ring
    have h2 : ⟪ξ, z⟫ ^ 4 ≤ (‖ξ‖ * ‖z‖) ^ 4 := by
      rw [← (by decide : Even 4).pow_abs]
      gcongr
      exact abs_real_inner_le_norm _ _
    rw [e1, Real.norm_eq_abs, abs_mul]
    calc _ ≤ 3 * (‖ξ‖ * ‖z‖) ^ 4 * |γ z| := by
          gcongr
          exact (abs_cos_sub_le _).trans (by gcongr)
      _ = _ := by ring
  rw [integral_const_mul] at h1
  refine h1.trans ?_
  have h3 : ∫ z, ‖z‖ ^ 4 * |γ z| ≤
      D * Cst * coupling η Q ℓ * Real.log (coupling η Q ℓ)⁻¹ ^ 6 * ℓ ^ 2 := by
    refine le_of_mul_le_mul_left (hb.trans (le_of_eq ?_)) (by positivity : 0 < ℓ ^ 2)
    ring
  calc _ ≤ 3 * ‖ξ‖ ^ 4 *
        (D * Cst * coupling η Q ℓ * Real.log (coupling η Q ℓ)⁻¹ ^ 6 * ℓ ^ 2) := by gcongr
    _ = _ := by ring

end PlanarDrift.DensOctave
