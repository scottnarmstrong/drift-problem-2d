module

public import PlanarDrift.Statements.Elliptic.SecondOrder
public import PlanarDrift.Statements.Model.Resolvent
import PlanarDrift.Proofs.Elliptic.SecondOrder.Mean
import PlanarDrift.Proofs.Model.Covariance.Fields
import PlanarDrift.Proofs.Model.Drift.Mean
import PlanarDrift.Proofs.Model.Continuity.Measurable
import PlanarDrift.Proofs.Model.Resolvent.Poly
import PlanarDrift.Proofs.Model.Resolvent.Unique

/-! `BC.SecondOrder` (Section 7, Step 4 of the proof of Proposition 4.4, §7.9): for `ηr ≤ 1`,
`ā_r = 1 + (ηr)² dipole / 2` up to `C (ηr)³`. For each drift and each starting point
`𝐄|X_T - x|² = 4r² - 2r²η (V - r²η W + O(η²r³))`, where the mean of `V` is zero
(`SmallA.linPart_facts`) and the mean of `W` is `dipole μ r` (`SecondOrder.quadPart_facts`). -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace SecondOrder

/-- `SmallA.abs_toReal_sub_le` without a sign of the mean `m`. -/
theorem abs_toReal_sub_le {α : Type*} [MeasurableSpace α] {π : Measure α} [IsProbabilityMeasure π]
    {a : α → ℝ} {T : α → ℝ} {m D : ℝ} (ha : Integrable a π)
    (ham : ∫ p, a p ∂π = m) (hT : ∀ p, 0 ≤ T p) (h : ∀ p, |T p - a p| ≤ D) :
    |(∫⁻ p, ENNReal.ofReal (T p) ∂π).toReal - m| ≤ D := by
  have hc : Integrable (fun _ : α => D) π := integrable_const _
  have h0 (p : α) : 0 ≤ a p + D := by linarith [hT p, (abs_le.1 (h p)).2]
  have hi : Integrable (fun p => a p + D) π := ha.add hc
  have e1 : ∫ p, (a p + D) ∂π = m + D := by rw [integral_add ha hc, ham]; simp
  have e2 : ∫⁻ p, ENNReal.ofReal (a p + D) ∂π = ENNReal.ofReal (m + D) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0), e1]
  have hm : 0 ≤ m + D := e1 ▸ integral_nonneg h0
  have hL2 : ∫⁻ p, ENNReal.ofReal (T p) ∂π ≤ ENNReal.ofReal (m + D) := e2 ▸
    lintegral_mono fun p => ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (h p)).2])
  have hLt := (hL2.trans_lt ENNReal.ofReal_lt_top).ne
  have u := ENNReal.toReal_le_of_le_ofReal hm hL2
  have l : m - D ≤ (∫⁻ p, ENNReal.ofReal (T p) ∂π).toReal := by
    have e3 : m - D = ∫ p, (a p - D) ∂π := by rw [integral_sub ha hc, ham]; simp
    have hi : Integrable (fun p => a p - D) π := ha.sub hc
    rw [e3, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    exact (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hLt
      (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (h p)).1])))
  rw [abs_le]
  constructor <;> linarith

theorem measurable_moment (hL : Resolvent.Law.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) :
    Measurable fun p : Drift × Plane => ∫⁻ y, ‖y - p.2‖ₑ ^ 2 ∂(resolventLaw η p.1 r p.2) := by
  let κ : ProbabilityTheory.Kernel (Drift × Plane) Plane :=
    ⟨fun p => resolventLaw η p.1 r p.2, CovFields.measurable_law
      (Model.Measurable.proof_of Resolvent.Born.proof) hr⟩
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun p => CovFields.isProb hL hη hr p.1 p.2⟩
  have hm : Measurable fun a : (Drift × Plane) × Plane => ‖a.2 - a.1.2‖ₑ ^ 2 :=
    (measurable_snd.sub measurable_fst.snd).enorm.pow_const 2
  exact hm.lintegral_kernel_prod_right' (κ := κ)

end SecondOrder

open SmallA SecondOrder in
theorem BC.SecondOrder.proof : BC.SecondOrder.Stmt := by
  have hP := Resolvent.Poly.proof
  have hL := Resolvent.Law.proof
  obtain ⟨C, hC, hcmp⟩ := exists_second hL Resolvent.Solves.proof Resolvent.Unique.proof
  obtain ⟨_, _, hlaw⟩ := exists_law_moments hL
  refine ⟨C, 1, hC, one_pos, fun μ _ Q η r hμ hη hr hA => ?_⟩
  obtain ⟨hVi, hV0⟩ := linPart_facts (r := r) Drift.Mean.proof hμ hr
  obtain ⟨hWi, hW0⟩ := quadPart_facts (r := r) hμ hr
  set π := μ.prod (volume.restrict unitCell) with hπ
  have : IsProbabilityMeasure π := by rw [hπ]; infer_instance
  set T : Drift × Plane → ℝ := fun p => ∫ y, ‖y - p.2‖ ^ 2 ∂(resolventLaw η p.1 r p.2) with hT
  set a : Drift × Plane → ℝ := fun p => 4 * r ^ 2 - 2 * r ^ 2 * η * linPart r p +
    2 * r ^ 4 * η ^ 2 * quadPart r p with ha
  have hTa (p : Drift × Plane) : |T p - a p| ≤ 2 * r ^ 2 * η * (C * (η ^ 2 * r ^ 3)) := by
    have h1 := (hP η r p.1 hη.le hr p.1.measurable_coe p.1.norm_value_le).2.2.2 p.2 p.2
    have h2 := hcmp η r p.1 hη.le hr hA p.1.measurable_coe p.1.norm_value_le p.2
    rw [linPart_eq, ← quadPart_def r p] at h2
    simp only [hT, ha, h1, sub_self, norm_zero]
    rw [show ∀ u v w : ℝ, (0 : ℝ) ^ 2 + 4 * r ^ 2 - 2 * r ^ 2 * η * u -
      (4 * r ^ 2 - 2 * r ^ 2 * η * v + 2 * r ^ 4 * η ^ 2 * w) =
        -(2 * r ^ 2 * η * (u - v + r ^ 2 * η * w)) from fun u v w => by ring,
      abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * r ^ 2 * η)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hTe (b : Drift) (x : Plane) : ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x) =
      ENNReal.ofReal (T (b, x)) := by
    have h1 := (hlaw η r b hη.le hr hA b.measurable_coe b.norm_value_le x).2.2.1
    rw [hT, ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hi1 : Integrable (fun p => 4 * r ^ 2 - 2 * r ^ 2 * η * linPart r p) π :=
    (integrable_const _).sub (hVi.const_mul _)
  have hTe' (p : Drift × Plane) : ENNReal.ofReal (T p) =
      ∫⁻ y, ‖y - p.2‖ₑ ^ 2 ∂(resolventLaw η p.1 r p.2) := (hTe p.1 p.2).symm
  have hai : Integrable a π :=
    hi1.add (hWi.const_mul _)
  have ham : ∫ p, a p ∂π = 4 * r ^ 2 + 2 * r ^ 4 * η ^ 2 * dipole μ r := by
    rw [ha, integral_add hi1 (hWi.const_mul _),
      integral_sub (integrable_const _) (hVi.const_mul _),
      integral_const_mul (2 * r ^ 2 * η), integral_const_mul (2 * r ^ 4 * η ^ 2), hV0, hW0]
    simp
  have hTm : AEMeasurable (fun p => ENNReal.ofReal (T p)) π := by
    simp only [hTe']
    exact (measurable_moment hL hη.le hr).aemeasurable
  have key := SecondOrder.abs_toReal_sub_le hai ham
    (fun p => integral_nonneg fun y => by positivity) hTa
  rw [hπ, lintegral_prod _ hTm] at key
  simp only [← hTe] at key
  rw [runningDiffusivity]
  have h4 : 0 < 4 * r ^ 2 := by positivity
  set L := (∫⁻ b : Drift, (∫⁻ x in unitCell, ∫⁻ y, ‖y - x‖ₑ ^ 2 ∂(resolventLaw η b r x)) ∂μ).toReal
  have e : L / (4 * r ^ 2) - 1 - (η * r) ^ 2 / 2 * dipole μ r =
      (L - (4 * r ^ 2 + 2 * r ^ 4 * η ^ 2 * dipole μ r)) / (4 * r ^ 2) := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos h4, div_le_iff₀ h4]
  refine key.trans ?_
  have h5 : 0 ≤ C * (η ^ 3 * r ^ 5) := by positivity
  nlinarith [h5]

end PlanarDrift
