module

public import PlanarDrift.Proofs.Bg.Hoelder.H1Lp
public import PlanarDrift.Proofs.Bg.Hoelder.Square
public import PlanarDrift.Proofs.Density.Suprema.Affine
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Model.Gauge

/-! `x.s910.M`, the numbers `𝖬_r(z)` (§10.3): the least admissible number is attained, the
bound (10.11), the density as a member of the family, dependence on the field in the square,
and shifts. For `Density.AverageBound`. -/

public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensitySup

/-! ### Norms in the square -/

theorem avgNorm_four_ne_top {z : Plane} {l : ℝ} (hl : 0 < l) {u : Plane → ℝ} {p : Plane → Plane}
    (hu : IsH1 (openSquare z l) u p) : avgNorm 4 z l u ≠ ∞ :=
  ((Norms.memLp_squareMeasure_iff hl).2 (hu.memLp_four hl)).eLpNorm_ne_top

theorem integral_abs_le_avgNorm {z : Plane} {l : ℝ} (hl : 0 < l) {u : Plane → ℝ}
    {p : Plane → Plane} (hu : IsH1 (openSquare z l) u p) :
    ∫ x in openSquare z l, |u x| ≤ l ^ 2 * (avgNorm 4 z l u).toReal := by
  have hP := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have h4 := (Norms.memLp_squareMeasure_iff hl).2 (hu.memLp_four hl)
  have h1 : ∫ x, |u x| ∂squareMeasure z l ≤ (avgNorm 4 z l u).toReal := by
    have h2 : ∫ x, |u x| ∂squareMeasure z l = (eLpNorm u 1 (squareMeasure z l)).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm h4.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_enorm h4.aestronglyMeasurable]
      rfl
    rw [h2]
    exact ENNReal.toReal_mono h4.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have h3 : ∫ x in openSquare z l, |u x| = l ^ 2 * ∫ x, |u x| ∂squareMeasure z l := by
    have h5 := Hoelder.volume_real_openSquare z hl.le
    have h6 : 0 < l ^ 2 := by positivity
    rw [← Norms.setAverage_eq_integral, setAverage_eq, h5, smul_eq_mul,
      mul_inv_cancel_left₀ h6.ne']
  rw [h3]
  gcongr

/-! ### The functional -/

theorem psi_eq_zero {ψ : Plane → Plane} (hψ : IsAdmissible ψ) {r : ℝ} (hr : 0 < r) {y z : Plane}
    (hy : y ∉ openSquare z r) : ψ (r⁻¹ • (y - z)) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => hy fun i => ?_
  have h1 := hψ.support h i
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, sub_zero, smul_eq_mul, abs_mul,
    abs_inv, abs_of_pos hr] at h1
  rw [inv_mul_lt_iff₀ hr] at h1
  linarith

theorem norm_psi_le {ψ : Plane → Plane} (hψ : IsAdmissible ψ) (x : Plane) : ‖ψ x‖ ≤ 1 := by
  simpa using hψ.bound 0 (by norm_num) x

theorem square_three {r : ℝ} (hr : 0 < r) (z : Plane) : openSquare z r ⊆ openSquare z (3 * r) :=
  fun x hx i => (hx i).trans_le (by linarith)

theorem pairing_eq {ψ : Plane → Plane} (hψ : IsAdmissible ψ) {r : ℝ} (hr : 0 < r) (z : Plane)
    (F : Plane → Plane) : ∫ y, ⟪ψ (r⁻¹ • (y - z)), F y⟫ =
      ∫ y in openSquare z (3 * r), ⟪ψ (r⁻¹ • (y - z)), F y⟫ := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  rw [psi_eq_zero hψ hr fun h => hy (square_three hr z h), inner_zero_left]

/-! ### The set of admissible numbers -/

theorem isClosed_averageBounds (η : ℝ) (b : Plane → Plane) (r : ℝ) (z : Plane) :
    IsClosed (averageBounds η b r z) := by
  have e : averageBounds η b r z = Ici 0 ∩ ⋂ (ψ : Plane → Plane) (θ : ℝ) (lam : ℝ)
      (u : Plane → ℝ) (p : Plane → Plane) (_ : IsAdmissible ψ) (_ : θ ∈ Icc (0 : ℝ) 1)
      (_ : IsFamilySol η b r z θ lam u p), {M : ℝ | r⁻¹ * |∫ y, ⟪ψ (r⁻¹ • (y - z)),
        (η * u y) • b y⟫| ≤ M * ((avgNorm 4 z (3 * r) u).toReal + |lam|)} := by
    ext M
    simp only [averageBounds, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter]
  rw [e]
  refine isClosed_Ici.inter ?_
  iterate 8 refine isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (continuous_id.mul continuous_const)

theorem averageBounds_mono {η : ℝ} {b : Plane → Plane} {r : ℝ} {z : Plane} {M M' : ℝ}
    (h : M ∈ averageBounds η b r z) (hM : M ≤ M') : M' ∈ averageBounds η b r z :=
  ⟨h.1.trans hM, fun ψ θ lam u p hψ hθ hu => (h.2 ψ θ lam u p hψ hθ hu).trans
    (mul_le_mul_of_nonneg_right hM (by positivity))⟩

theorem mem_averageBounds_trivial {η r : ℝ} {b : Plane → Plane} (z : Plane) (hη : 0 ≤ η)
    (hr : 0 < r) (hb : ∀ x, ‖b x‖ ≤ 1) : 9 * (η * r) ∈ averageBounds η b r z := by
  refine ⟨by positivity, fun ψ θ lam u p hψ hθ hu => ?_⟩
  have h3 : 0 < 3 * r := by linarith
  have hi : Integrable u (volume.restrict (openSquare z (3 * r))) := by
    have hfin := Spaces.isFiniteMeasure_openSquare z (3 * r)
    exact hu.isH1.memLp.integrable one_le_two
  have h1 : |∫ y, ⟪ψ (r⁻¹ • (y - z)), (η * u y) • b y⟫| ≤
      η * ((3 * r) ^ 2 * (avgNorm 4 z (3 * r) u).toReal) := by
    rw [pairing_eq hψ hr z, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun y => η * |u y|) (hi.abs.const_mul η)
      (ae_of_all _ fun y => ?_)).trans ?_
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hη]
      calc ‖ψ (r⁻¹ • (y - z))‖ * (η * |u y| * ‖b y‖) ≤ 1 * (η * |u y| * 1) := by
            gcongr
            · exact norm_psi_le hψ _
            · exact hb y
        _ = _ := by ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_abs_le_avgNorm h3 hu.isH1) hη
  calc _ ≤ r⁻¹ * (η * ((3 * r) ^ 2 * (avgNorm 4 z (3 * r) u).toReal)) := by gcongr
    _ = 9 * (η * r) * (avgNorm 4 z (3 * r) u).toReal := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)

theorem averageBound_mem {η r : ℝ} {b : Plane → Plane} (z : Plane) (hη : 0 ≤ η)
    (hr : 0 < r) (hb : ∀ x, ‖b x‖ ≤ 1) : averageBound η b r z ∈ averageBounds η b r z :=
  (isClosed_averageBounds η b r z).csInf_mem ⟨_, mem_averageBounds_trivial z hη hr hb⟩
    ⟨0, fun _ h => h.1⟩

theorem averageBound_le_iff {η r : ℝ} {b : Plane → Plane} (z : Plane) (hη : 0 ≤ η)
    (hr : 0 < r) (hb : ∀ x, ‖b x‖ ≤ 1) {M : ℝ} :
    averageBound η b r z ≤ M ↔ M ∈ averageBounds η b r z :=
  ⟨averageBounds_mono (averageBound_mem z hη hr hb), fun h => csInf_le ⟨0, fun _ h => h.1⟩ h⟩

/-! ### The field in the square, shifts -/

theorem familySol_congr {η r θ lam : ℝ} {b b' : Plane → Plane} {z : Plane} {u : Plane → ℝ}
    {p : Plane → Plane} (h : b' =ᵐ[volume.restrict (openSquare z (3 * r))] b)
    (hu : IsFamilySol η b r z θ lam u p) : IsFamilySol η b' r z θ lam u p :=
  ⟨hu.isH1, fun φ hφ => by
    rw [← hu.eqn φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]⟩

theorem averageBounds_subset {η r : ℝ} (hr : 0 < r) {b b' : Plane → Plane} {z : Plane}
    (h : b' =ᵐ[volume.restrict (openSquare z (3 * r))] b) :
    averageBounds η b r z ⊆ averageBounds η b' r z := fun M hM =>
  ⟨hM.1, fun ψ θ lam u p hψ hθ hu => by
    refine le_trans (le_of_eq ?_) (hM.2 ψ θ lam u p hψ hθ (familySol_congr h.symm hu))
    rw [pairing_eq hψ hr z, pairing_eq hψ hr z]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]⟩

theorem averageBound_congr {η r : ℝ} (hr : 0 < r) {b b' : Plane → Plane} {z : Plane}
    (h : b' =ᵐ[volume.restrict (openSquare z (3 * r))] b) :
    averageBound η b' r z = averageBound η b r z := by
  rw [averageBound, averageBound,
    Subset.antisymm (averageBounds_subset hr h.symm) (averageBounds_subset hr h)]

end DensitySup

end PlanarDrift
