module

public import PlanarDrift.Proofs.Residual.Comparison.Operator
public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Statements.Model.Gauge

/-! The gauge of a drift in units of any length `S` and with any origin `z`, §11.1: what
Section 11 uses about it, as one structure. By `Gauge.Affine` it is the gauge of the field
`b(z + S ·)` with the amplitude `S η` at the length `r / S`, so all facts are those of Sections 3
and 6 for this field. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.LeadingB (resolventOp_eq_zero)

namespace PlanarDrift.Comparison

open Spaces

/-- The gauge `(ρ, k, e)` at the length `r` for the field `b` with the amplitude `η`. -/
structure UnitGauge (r η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) :
    Prop where
  measurable : Measurable b
  norm_le : ∀ x, ‖b x‖ ≤ 1
  cont_rho : Continuous ρ
  cont_k : Continuous k
  contDiff : ContDiff ℝ 1 e
  bounds : ∃ M : ℝ, 0 < M ∧ ∀ y, M⁻¹ ≤ ρ y ∧ ρ y ≤ M ∧ |k y| ≤ M
  div_eq : ∀ y, r ^ 2 * divergence e y = ρ y - 1
  curl_eq : ∀ y, r ^ 2 * curl e y = k y
  current : ∃ Dρ Dk : Plane → Plane,
    (∀ (z : Plane) (l : ℝ), 0 < l →
      IsH1 (openSquare z l) ρ Dρ ∧ IsH1 (openSquare z l) k Dk) ∧
    ∀ᵐ x, (η * ρ x) • b x = e x - Dρ x - rot (Dk x)

/-- The gauge in units of `S`, `u.model.res.sym`. -/
lemma gauge_rescale (hA : Gauge.Affine.Stmt) {η r S : ℝ} (hη : 0 < η) (hr : 0 < r) (hS : 0 < S)
    {b : Plane → Plane} (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (z : Plane) :
    density (S * η) (rescale z S b) (r / S) = rescale z S (density η b r) ∧
      residual (S * η) (rescale z S b) (r / S) = rescale z S (S • residual η b r) ∧
      stream (S * η) (rescale z S b) (r / S) = rescale z S (stream η b r) := by
  have h := hA η r S 1 b (rescale z S b) (LinearIsometryEquiv.refl ℝ Plane) z hη.le hr hS hb hb1
    rfl (fun p => by simp)
  refine ⟨funext fun y => (h y).1, funext fun y => (h y).2.1, funext fun y => ?_⟩
  exact ((h y).2.2).trans (one_mul _)

lemma measurable_rescale {b : Plane → Plane} (hb : Measurable b) (z : Plane) (S : ℝ) :
    Measurable (rescale z S b) :=
  hb.comp (by fun_prop : Measurable fun x : Plane => z + S • x)

theorem unitGauge (hA : Gauge.Affine.Stmt) (hD : Gauge.Density.Stmt) (hR : Gauge.Residual.Stmt)
    (hV : Gauge.Divergence.Stmt) (hC : Gauge.Current.Stmt) {η r S : ℝ} (hη : 0 < η) (hr : 0 < r)
    (hS : 0 < S) {b : Plane → Plane} (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (z : Plane) :
    UnitGauge (r / S) (S * η) (rescale z S b) (rescale z S (density η b r))
      (rescale z S (stream η b r)) (rescale z S (S • residual η b r)) := by
  obtain ⟨e1, e2, e3⟩ := gauge_rescale hA hη hr hS hb hb1 z
  rw [← e1, ← e2, ← e3]
  have hη' : 0 ≤ S * η := by positivity
  have hr' : 0 < r / S := by positivity
  have hm := measurable_rescale hb z S
  have hm1 : ∀ x, ‖rescale z S b x‖ ≤ 1 := fun x => hb1 _
  obtain ⟨C, hC1, h1⟩ := hD (S * η * (r / S))
  obtain ⟨C', h2⟩ := hR (S * η * (r / S))
  obtain ⟨a1, a2, -⟩ := h1 (S * η) (r / S) _ hη' hr' le_rfl hm hm1
  obtain ⟨b1, -, b2, b3, -⟩ := h2 (S * η) (r / S) _ hη' hr' le_rfl hm hm1
  refine ⟨hm, hm1, a1, b2, b1, ⟨max C |C' * (S * η * (r / S))|, by positivity, fun y => ?_⟩,
    (hV _ _ _ hη' hr' hm hm1).2, fun y => rfl, hC _ _ _ hη' hr' hm hm1⟩
  refine ⟨(inv_anti₀ (by positivity) (le_max_left _ _)).trans (a2 y).1,
    (a2 y).2.trans (le_max_left _ _), (b3 y).trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- The equation of the density at the length `r` in units of `S`, `Gauge.Density`. -/
theorem adjoint_rescale (hA : Gauge.Affine.Stmt) (hD : Gauge.Density.Stmt) {η r S : ℝ}
    (hη : 0 < η) (hr : 0 < r) (hS : 0 < S) {b : Plane → Plane} (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (z : Plane) :
    ∃ p, IsH1Loc univ (rescale z S (density η b r)) p ∧
      IsWeakAdjointSol univ (S * η) (rescale z S b) ((S / r) ^ 2) (fun _ => (S / r) ^ 2)
        (rescale z S (density η b r)) p := by
  obtain ⟨e1, -, -⟩ := gauge_rescale hA hη hr hS hb hb1 z
  obtain ⟨C, hC1, h1⟩ := hD (S * η * (r / S))
  obtain ⟨-, -, p, h2, h3⟩ := h1 (S * η) (r / S) _ (by positivity) (by positivity) le_rfl
    (measurable_rescale hb z S) (fun x => hb1 _)
  have e : ((r / S) ^ 2)⁻¹ = (S / r) ^ 2 := by rw [← inv_pow, inv_div]
  rw [e1, e] at h3
  rw [e1] at h2
  exact ⟨p, h2, h3⟩

/-! ### Integrals which vanish -/

variable {V : Set Plane}

/-- `∫ (p·φ + u ∇·φ) = 0`. -/
lemma integral_div_zero (hV : IsOpen V) {u : Plane → ℝ} {p φ : Plane → Plane}
    (hb : Bornology.IsBounded V)
    (hu : IsH1 V u p) (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) :
    Integrable (fun x => ⟪p x, φ x⟫ + u x * divergence φ x) (volume.restrict V) ∧
      ∫ x in V, (⟪p x, φ x⟫ + u x * divergence φ x) = 0 := by
  have i1 := integrable_inner hu.gradMemLp (memLp_of_continuous hV hb h.continuous 2)
  have i2 := integrable_mul hu.memLp (memLp_of_continuous hV hb (continuous_divergence h) 2)
  exact ⟨i1.add i2, by rw [integral_add i1 i2, integral_grad_inner hV hu h hc hs, neg_add_cancel]⟩

/-- `∫ (Jp·φ + u curl φ) = 0`. -/
lemma integral_curl_zero (hV : IsOpen V) {u : Plane → ℝ} {p φ : Plane → Plane}
    (hb : Bornology.IsBounded V)
    (hu : IsH1 V u p) (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) :
    Integrable (fun x => ⟪rot (p x), φ x⟫ + u x * curl φ x) (volume.restrict V) ∧
      ∫ x in V, (⟪rot (p x), φ x⟫ + u x * curl φ x) = 0 := by
  have i1 := integrable_inner (memLp_rot hu.gradMemLp) (memLp_of_continuous hV hb h.continuous 2)
  have i2 := integrable_mul hu.memLp (memLp_of_continuous hV hb (continuous_curl h) 2)
  exact ⟨i1.add i2, by rw [integral_add i1 i2, integral_rot_inner hV hu h hc hs, neg_add_cancel]⟩

/-- Terms with integral zero do not count. -/
lemma integral_add_zeros {μ : Measure Plane} {f z₁ z₂ z₃ : Plane → ℝ} (hf : Integrable f μ)
    (h₁ : Integrable z₁ μ ∧ ∫ x, z₁ x ∂μ = 0) (h₂ : Integrable z₂ μ ∧ ∫ x, z₂ x ∂μ = 0)
    (h₃ : Integrable z₃ μ ∧ ∫ x, z₃ x ∂μ = 0) (a b c : ℝ) :
    ∫ x, (f x + (a * z₁ x + b * z₂ x + c * z₃ x)) ∂μ = ∫ x, f x ∂μ := by
  have h : Integrable (fun x => a * z₁ x + b * z₂ x + c * z₃ x) μ :=
    ((h₁.1.const_mul a).add (h₂.1.const_mul b)).add (h₃.1.const_mul c)
  rw [integral_add hf h, integral_lin (h₁.1.const_mul a) h₂.1 h₃.1, integral_const_mul, h₁.2,
    h₂.2, h₃.2]
  ring

/-! ### The right side -/

/-- The functional `rhsPair` in the units in which it is an integral of the gauge. -/
lemma rhsPair_eq (η : ℝ) (b : Plane → Plane) (r σ : ℝ) (z : Plane) (S : ℝ) (φ : Plane → Plane) :
    rhsPair η b r σ z S φ = ∫ y, (⟪((S * η) * rescale z S (density η b r) y) • rescale z S b y,
      φ y⟫ + (σ - 1) * rescale z S (density η b r) y * divergence φ y) := rfl

lemma integral_eq_restrict {f : Plane → ℝ} (h : ∀ x ∉ V, f x = 0) :
    ∫ x, f x = ∫ x in V, f x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

lemma exists_square {φ : Plane → Plane} (hc : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ openSquare 0 R := exists_subset_openSquare hc.isBounded

lemma div_zero_off {φ : Plane → Plane} {x : Plane} (hx : x ∉ tsupport φ) : divergence φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_divergence φ h)

lemma curl_zero_off {φ : Plane → Plane} {x : Plane} (hx : x ∉ tsupport φ) : curl φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_curl φ h)

variable {r η : ℝ} {b : Plane → Plane} {ρ k : Plane → ℝ} {e : Plane → Plane}

/-- The second form of `𝐟_r` in (11.1). -/
lemma UnitGauge.flux_form (G : UnitGauge r η b ρ k e) (σ : ℝ) {φ : Plane → Plane}
    (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ y, (⟪(η * ρ y) • b y, φ y⟫ + (σ - 1) * ρ y * divergence φ y) =
      ∫ y, (⟪e y, φ y⟫ + σ * (ρ y - 1) * divergence φ y + k y * curl φ y) := by
  obtain ⟨R, hR, hs⟩ := exists_square hc
  have hV := isOpen_openSquare 0 R
  have hbd := isBounded_openSquare 0 R
  have := finite_of_bounded hbd
  obtain ⟨Dρ, Dk, hH, hcur⟩ := G.current
  obtain ⟨h1, h2⟩ := hH 0 R hR
  have off : ∀ x ∉ openSquare 0 R, x ∉ tsupport φ := fun x hx h => hx (hs h)
  rw [integral_eq_restrict fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (off x hx), div_zero_off (off x hx)]; simp,
    integral_eq_restrict (f := fun y => ⟪e y, φ y⟫ + _ + _) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (off x hx), div_zero_off (off x hx),
        curl_zero_off (off x hx)]; simp]
  have mφ := memLp_of_continuous hV hbd h.continuous 2
  have md := memLp_of_continuous hV hbd (continuous_divergence h) 2
  have mc := memLp_of_continuous hV hbd (continuous_curl h) 2
  have j : Integrable (fun y => ⟪e y, φ y⟫ + σ * (ρ y - 1) * divergence φ y + k y * curl φ y)
      (volume.restrict (openSquare 0 R)) := by
    have a1 := integrable_inner (memLp_of_continuous hV hbd G.contDiff.continuous 2) mφ
    have a2 := integrable_mul (memLp_of_continuous hV hbd
      ((G.cont_rho.sub continuous_const).const_mul σ) 2 (f := fun y => σ * (ρ y - 1))) md
    exact (a1.add a2).add (integrable_mul (memLp_of_continuous hV hbd G.cont_k 2) mc)
  rw [← integral_add_zeros j (integral_div_zero hV hbd h1 h hc hs)
    (integral_curl_zero hV hbd h2 h hc hs)
    (integral_div_zero hV hbd (IsH1.const (1 : ℝ)) h hc hs) (-1) (-1) σ]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hcur] with x hx
  rw [hx]
  simp only [inner_sub_left, Pi.zero_apply, inner_zero_left]
  ring

/-- The first form of `𝐟_r` in (11.1), at the length one. -/
lemma UnitGauge.operator_form (G : UnitGauge 1 η b ρ k e) (σ : ℝ) {φ : Plane → Plane}
    (h : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ y, ⟪e y, resolventOp σ φ y⟫ =
      ∫ y, (⟪e y, φ y⟫ + σ * (ρ y - 1) * divergence φ y + k y * curl φ y) := by
  obtain ⟨R, hR, hs⟩ := exists_square hc
  have hV := isOpen_openSquare 0 R
  have off : ∀ x ∉ openSquare 0 R, x ∉ tsupport φ := fun x hx h => hx (hs h)
  rw [integral_eq_restrict fun x hx => by
      rw [resolventOp_eq_zero h σ (off x hx), inner_zero_right],
    integral_eq_restrict (f := fun y => ⟪e y, φ y⟫ + _ + _) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (off x hx), div_zero_off (off x hx),
        curl_zero_off (off x hx)]; simp,
    integral_resolventOp hV (isBounded_openSquare 0 R) G.contDiff h hc hs]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h1 := G.div_eq x
  have h2 := G.curl_eq x
  simp only [one_pow, one_mul] at h1 h2
  simp only [h1, h2]

end PlanarDrift.Comparison
