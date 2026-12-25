module

public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Statements.Model.Continuity
public import PlanarDrift.Statements.Model.Covariance
public import PlanarDrift.Proofs.Elliptic.SmallA.Conv

/-! Tools for `Covariance.Marginals`, `Covariance.Decay`, `Running` (§5.2): the resolvent law
as a density and as a kernel on the space of drifts, the smoothing with `G_r`, and `metDrift` as the
smoothing of the field `drained η b r x = (density of X_{T_r}) b`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Convolution
open PlanarDrift.SmallA (smoothing_nonneg measurable_smoothing integrable_smoothing
  integral_smoothing)

namespace PlanarDrift.CovFields

/-! ### The smoothing kernel -/

theorem lintegral_smoothing {r : ℝ} (hr : 0 < r) : ∫⁻ x, ‖smoothing r x‖ₑ = 1 := by
  simp only [Real.enorm_of_nonneg (smoothing_nonneg r _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_smoothing hr)
    (.of_forall (smoothing_nonneg r)), integral_smoothing hr, ENNReal.ofReal_one]

/-- `G_r * F` for a field `F`. -/
@[expose] noncomputable def smooth (r : ℝ) (F : Plane → Plane) (y : Plane) : Plane :=
  ∫ z, smoothing r (y - z) • F z

section smooth

variable {r : ℝ} {F F' : Plane → Plane}

theorem integrable_smooth_prod (hr : 0 < r) (hF : Integrable F) :
    Integrable (fun p : Plane × Plane => smoothing r (p.1 - p.2) • F p.2)
      (volume.prod volume) :=
  hF.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ).flip (integrable_smoothing hr)

theorem integral_smooth (hr : 0 < r) (hF : Integrable F) : ∫ y, smooth r F y = ∫ z, F z := by
  have h := integral_convolution (μ := volume) (ν := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ (E := Plane)).flip hF (integrable_smoothing hr)
  rw [integral_smoothing hr] at h
  exact h.trans (one_smul ℝ _)

theorem lintegral_smooth_le (hr : 0 < r) (hF : Measurable F) :
    ∫⁻ y, ‖smooth r F y‖ₑ ≤ ∫⁻ z, ‖F z‖ₑ := by
  have hm : Measurable fun p : Plane × Plane => ‖smoothing r (p.1 - p.2) • F p.2‖ₑ :=
    (((measurable_smoothing r).comp (measurable_fst.sub measurable_snd)).smul
      (hF.comp measurable_snd)).enorm
  calc _ ≤ ∫⁻ y, ∫⁻ z, ‖smoothing r (y - z) • F z‖ₑ := lintegral_mono fun y =>
        enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ z, ∫⁻ y, ‖smoothing r (y - z) • F z‖ₑ := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := lintegral_congr fun z => by
        simp only [enorm_smul]
        rw [lintegral_mul_const' _ _ enorm_ne_top,
          lintegral_sub_right_eq_self (fun y => ‖smoothing r y‖ₑ) z, lintegral_smoothing hr,
          one_mul]

theorem lintegral_smooth_sub_le (hr : 0 < r) (hF : Measurable F) (hF' : Measurable F')
    (hi : Integrable F) (hi' : Integrable F') :
    ∫⁻ y, ‖smooth r F y - smooth r F' y‖ₑ ≤ ∫⁻ z, ‖F z - F' z‖ₑ := by
  refine (lintegral_congr_ae ?_).trans_le (lintegral_smooth_le hr (hF.sub hF'))
  filter_upwards [(integrable_smooth_prod hr hi).prod_right_ae,
    (integrable_smooth_prod hr hi').prod_right_ae] with y h h'
  simp only [smooth, smul_sub]
  rw [integral_sub h h']

end smooth

/-! ### The law of `X_{T_r}` -/

/-- The density of `resolventLaw η b r x`. -/
@[expose] noncomputable def lawDensity (η : ℝ) (b : Plane → Plane) (r : ℝ) (x y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ 2)⁻¹ * greenDensity η b (r ^ 2)⁻¹ x y

variable {η r : ℝ}

theorem resolventLaw_eq (b : Plane → Plane) (x : Plane) :
    resolventLaw η b r x = volume.withDensity (lawDensity η b r x) := by
  rw [resolventLaw, green, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem ac_law (b : Plane → Plane) (x : Plane) : resolventLaw η b r x ≪ volume := by
  rw [resolventLaw_eq]
  exact withDensity_absolutelyContinuous _ _

theorem measurable_lawDensity (hM : Model.Measurable.Stmt.{0}) (hr : 0 < r) :
    Measurable fun q : Drift × Plane × Plane => lawDensity η q.1 r q.2.1 q.2.2 :=
  ((hM Drift (fun b => b) η (r ^ 2)⁻¹ Drift.measurable_value fun b x => b.norm_value_le x).1
    (by positivity)).const_mul _

theorem measurable_lawDensity_right (hM : Model.Measurable.Stmt.{0}) (hr : 0 < r)
    (b : Drift) (x : Plane) : Measurable (lawDensity η b r x) := by
  have h1 : Measurable fun z : Plane => (b, x, z) := by fun_prop
  have h2 := (measurable_lawDensity (η := η) hM hr).comp h1
  simp only [Function.comp_def] at h2
  exact h2

theorem measurable_law (hM : Model.Measurable.Stmt.{0}) (hr : 0 < r) :
    Measurable fun q : Drift × Plane => resolventLaw η q.1 r q.2 := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [resolventLaw_eq, withDensity_apply _ hs]
  have h1 : Measurable fun p : (Drift × Plane) × Plane => (p.1.1, p.1.2, p.2) := by fun_prop
  have h2 := (measurable_lawDensity (η := η) hM hr).comp h1
  simp only [Function.comp_def] at h2
  exact h2.lintegral_prod_right'

section prob

variable (hM : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
include hL hη hr

theorem isProb (b : Drift) (x : Plane) : IsProbabilityMeasure (resolventLaw η b r x) := by
  obtain ⟨C, c, -, h⟩ := hL (η * r)
  exact ((h η r b hη hr le_rfl b.measurable_coe b.norm_value_le).2 x).1

theorem lintegral_lawDensity (b : Drift) (x : Plane) : ∫⁻ z, lawDensity η b r x z = 1 := by
  have := isProb hL hη hr b x
  have h := measure_univ (μ := resolventLaw η b r x)
  rwa [resolventLaw_eq, withDensity_apply _ .univ, setLIntegral_univ] at h

include hM

theorem ae_lawDensity_lt_top (b : Drift) (x : Plane) : ∀ᵐ z, lawDensity η b r x z < ∞ :=
  ae_lt_top (measurable_lawDensity_right hM hr b x)
    (by rw [lintegral_lawDensity hL hη hr]; exact ENNReal.one_ne_top)

theorem integral_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Drift) (x : Plane)
    (f : Plane → E) :
    ∫ z, f z ∂(resolventLaw η b r x) = ∫ z, (lawDensity η b r x z).toReal • f z := by
  rw [resolventLaw_eq, integral_withDensity_eq_integral_toReal_smul
    (measurable_lawDensity_right hM hr b x) (ae_lawDensity_lt_top hM hL hη hr b x)]

/-- The laws of `X_{T_r}` as a kernel. -/
theorem exists_kernel : ∃ K : Kernel (Drift × Plane) Plane, IsMarkovKernel K ∧
    ∀ q, K q = resolventLaw η q.1 r q.2 :=
  ⟨⟨_, measurable_law hM hr⟩, ⟨fun q => isProb hL hη hr q.1 q.2⟩, fun _ => rfl⟩

end prob

/-! ### The drift where it is met -/

/-- The field `z ↦ p(x,z) b(z)` with the density `p(x,·)` of `X_{T_r}`; `metDrift` is its
smoothing. -/
@[expose] noncomputable def metField (η : ℝ) (b : Plane → Plane) (r : ℝ) (x z : Plane) : Plane :=
  (lawDensity η b r x z).toReal • b z

theorem measurable_metField (hM : Model.Measurable.Stmt.{0}) (hr : 0 < r) (b : Drift) (x : Plane) :
    Measurable (metField η b r x) :=
  (measurable_lawDensity_right hM hr b x).ennreal_toReal.smul b.measurable_coe

section met

variable (hM : Model.Measurable.Stmt.{0}) (hL : Resolvent.Law.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
include hM hL hη hr

theorem lintegral_toReal_lawDensity (b : Drift) (x : Plane) :
    ∫⁻ z, ‖(lawDensity η b r x z).toReal‖ₑ = 1 := by
  rw [← lintegral_lawDensity hL hη hr b x]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lawDensity_lt_top hM hL hη hr b x] with z hz
  rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne]

theorem lintegral_metField_le (b : Drift) (x : Plane) : ∫⁻ z, ‖metField η b r x z‖ₑ ≤ 1 := by
  rw [← lintegral_toReal_lawDensity hM hL hη hr b x]
  refine lintegral_mono fun z => ?_
  rw [metField, enorm_smul]
  refine mul_le_of_le_one_right' ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (b.norm_value_le z)

theorem integrable_metField (b : Drift) (x : Plane) : Integrable (metField η b r x) :=
  ⟨(measurable_metField hM hr b x).aestronglyMeasurable,
    (lintegral_metField_le hM hL hη hr b x).trans_lt ENNReal.one_lt_top⟩

theorem metDrift_eq_smooth (b : Drift) (x : Plane) :
    metDrift η b r x = smooth r (metField η b r x) := by
  funext y
  rw [metDrift, integral_law hM hL hη hr]
  simp only [smooth, metField]
  exact integral_congr_ae (.of_forall fun z => smul_comm _ _ _)

theorem lintegral_metDrift_le (b : Drift) (x : Plane) : ∫⁻ y, ‖metDrift η b r x y‖ₑ ≤ 1 := by
  rw [metDrift_eq_smooth hM hL hη hr]
  exact (lintegral_smooth_le hr (measurable_metField hM hr b x)).trans
    (lintegral_metField_le hM hL hη hr b x)

theorem integral_metDrift (b : Drift) (x : Plane) :
    ∫ y, metDrift η b r x y = resolventMean η b r b x := by
  rw [metDrift_eq_smooth hM hL hη hr, integral_smooth hr (integrable_metField hM hL hη hr b x),
    resolventMean, integral_law hM hL hη hr]
  rfl

theorem measurable_metDrift :
    Measurable fun q : Drift × Plane × Plane => metDrift η q.1 r q.2.1 q.2.2 := by
  obtain ⟨K, hK, hKe⟩ := exists_kernel hM hL hη hr
  let p : Drift × Plane × Plane → Drift × Plane := fun q => (q.1, q.2.1)
  have hp : Measurable p := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h1 : StronglyMeasurable fun s : (Drift × Plane × Plane) × Plane =>
      smoothing r (s.1.2.2 - s.2) • s.1.1 s.2 :=
    (((measurable_smoothing r).comp (by fun_prop :
      Measurable fun s : (Drift × Plane × Plane) × Plane => s.1.2.2 - s.2)).smul
      (Drift.measurable_value.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd))).stronglyMeasurable
  have h2 := (h1.integral_kernel_prod_right' (κ := K.comap p hp)).measurable
  simp only [Kernel.comap_apply, hKe, p] at h2
  simp only [metDrift]
  exact h2

end met

end PlanarDrift.CovFields
