module

public import PlanarDrift.Proofs.Density.Lower.Barrier
public import PlanarDrift.Proofs.Density.Lower.Occupation
public import PlanarDrift.Statements.Model.Gauge
import PlanarDrift.Proofs.Bg.Harnack.Main

/-! The comparison (10.5), §10.1: `r² ρ_r ≥ f - r⁻² 𝖦*f` in a disk, for the function
`f = 𝖦* 1_S`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensLower

variable {η : ℝ} {b : Plane → Plane}

/-- The field `p + η u b` is in `L²`. -/
theorem memLp_field {μ : Measure Plane} {u : Plane → ℝ} {p : Plane → Plane} (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (hu : MemLp u 2 μ) (hp : MemLp p 2 μ) (η : ℝ) :
    MemLp (fun x => p x + (η * u x) • b x) 2 μ := by
  refine hp.add ((hu.const_mul η).norm.mono
    ((hu.const_mul η).aestronglyMeasurable.smul hb.aestronglyMeasurable) ?_)
  refine Filter.Eventually.of_forall fun x => ?_
  rw [norm_smul, norm_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb1 x)

/-- The integral of a combination of five functions. -/
theorem integral_comb {μ : Measure Plane} {F₁ F₂ F₃ F₄ F₅ : Plane → ℝ} (h₁ : Integrable F₁ μ)
    (h₂ : Integrable F₂ μ) (h₃ : Integrable F₃ μ) (h₄ : Integrable F₄ μ) (h₅ : Integrable F₅ μ)
    (a s : ℝ) : ∫ y, (a * F₁ y - F₂ y + s * F₃ y - s * F₄ y + s * (s * F₅ y)) ∂μ =
      a * ∫ y, F₁ y ∂μ - ∫ y, F₂ y ∂μ + s * ∫ y, F₃ y ∂μ - s * ∫ y, F₄ y ∂μ +
        s * (s * ∫ y, F₅ y ∂μ) := by
  have k₁ := h₁.const_mul a
  have k₃ := h₃.const_mul s
  have k₄ := h₄.const_mul s
  have k₅ := (h₅.const_mul s).const_mul s
  have e := integral_add (((k₁.sub h₂).add k₃).sub k₄) k₅
  have e' := integral_sub ((k₁.sub h₂).add k₃) k₄
  have e'' := integral_add (k₁.sub h₂) k₃
  have e''' := integral_sub k₁ h₂
  simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul] at e e' e'' e'''
  rw [e, e', e'', e''']

/-- (10.5), §10.1. -/
theorem compare (hC : Good.Comparison.Stmt) (hA : Killed.Adjoint.Stmt) (hG : Gauge.Density.Stmt)
    {r D : ℝ} {x : Plane} (hη : 0 < η) (hr : 0 < r) (hD : 0 < D) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {S : Set Plane} (hS : MeasurableSet S) (hSb : Bornology.IsBounded S)
    {f g : Plane → ℝ} (hf : f = killedAdjoint (ball x D) η b 0 (S.indicator 1))
    (hg : g = killedAdjoint (ball x D) η b 0 f) :
    f x - (r ^ 2)⁻¹ * g x ≤ r ^ 2 * density η b r x := by
  set Ω := ball x D with hΩ
  have hΩo : IsOpen Ω := isOpen_ball
  have hf0 : ∀ y, 0 ≤ f y := fun y => by
    rw [hf]; exact killedAdjoint_nonneg _ (indicator_nonneg fun _ _ => zero_le_one) y
  have hg0 : ∀ y, 0 ≤ g y := fun y => by rw [hg]; exact killedAdjoint_nonneg _ hf0 y
  obtain ⟨-, -, hfc, pf, hpf, hfe, -⟩ := hA Ω η 0 b hΩo (Or.inr ⟨le_rfl, isBounded_ball⟩) hb hb1 _
    (memLp_indicator hS hSb _)
  rw [← hf] at hfc hpf hfe
  obtain ⟨-, -, hgc, pg, hpg, hge, -⟩ := hA Ω η 0 b hΩo (Or.inr ⟨le_rfl, isBounded_ball⟩) hb hb1 f
    hpf.memLp
  rw [← hg] at hgc hpg hge
  obtain ⟨C, -, H⟩ := hG (η * r)
  obtain ⟨hρc, -, pρ, hpρ, hρe⟩ := H η r b hη.le hr le_rfl hb hb1
  have hρ0 : ∀ y, 0 ≤ density η b r y := fun y => ENNReal.toReal_nonneg
  set ρ := density η b r with hρdef
  have hρ1 : IsH1 Ω ρ pρ := HarnackProof.isH1_of_isH1Loc isOpen_univ hΩo isBounded_ball
    (subset_univ _) hpρ
  set s := (r ^ 2)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hrs : r ^ 2 * s = 1 := mul_inv_cancel₀ (by positivity)
  have hw := ((hρ1.const_smul (r ^ 2)).sub hpf.toIsH1).add (hpg.toIsH1.const_smul s)
  set w := r ^ 2 • ρ - f + s • g with hwdef
  set p := r ^ 2 • pρ - pf + s • pg with hpdef
  have hwx : ∀ y, w y = r ^ 2 * ρ y - f y + s * g y := fun y => rfl
  have hpx : ∀ y, p y = r ^ 2 • pρ y - pf y + s • pg y := fun y => rfl
  have key := hC Ω η b s hΩo isBounded_ball hη hb hb1 hs0.le w p hw ?_ ?_
  · have h := forall_le_of_ae hΩo continuousOn_const
      (((hρc.continuousOn.const_smul (r ^ 2)).sub hfc).add (hgc.const_smul s)) key x
      (mem_ball_self hD)
    have h' : 0 ≤ r ^ 2 * ρ x - f x + s * g x := h
    linarith
  · intro φ hφ hφ0
    have hφ2 : MemLp φ 2 (volume.restrict Ω) := hφ.memLp 2 _
    have hφg : MemLp (∇ φ) 2 (volume.restrict Ω) := hφ.memLp_gradient 2 _
    have iρ := DirichletAux.integrable_inner (memLp_field hb hb1 hρ1.memLp hρ1.gradMemLp η) hφg
    have if' := DirichletAux.integrable_inner (memLp_field hb hb1 hpf.memLp hpf.gradMemLp η) hφg
    have ig := DirichletAux.integrable_inner (memLp_field hb hb1 hpg.memLp hpg.gradMemLp η) hφg
    have jρ : Integrable (fun y => ρ y * φ y) (volume.restrict Ω) := hρ1.memLp.integrable_mul hφ2
    have jf : Integrable (fun y => f y * φ y) (volume.restrict Ω) := hpf.memLp.integrable_mul hφ2
    have jg : Integrable (fun y => g y * φ y) (volume.restrict Ω) := hpg.memLp.integrable_mul hφ2
    have jS : Integrable (fun y => S.indicator (1 : Plane → ℝ) y * φ y) (volume.restrict Ω) :=
      (memLp_indicator (q := 2) hS hSb _).integrable_mul hφ2
    have jφ : Integrable φ (volume.restrict Ω) :=
      (hφ.continuous.integrable_of_hasCompactSupport hφ.compact).integrableOn
    have eρ : ∫ y in Ω, (⟪pρ y + (η * ρ y) • b y, ∇ φ y⟫ + s * ρ y * φ y) = ∫ y in Ω, s * φ y := by
      have h := hρe φ (hφ.mono (subset_univ _))
      rw [setIntegral_univ, setIntegral_univ] at h
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_]
      · exact h
      · rw [hφ.eq_zero_of_notMem hy, mul_zero]
      · rw [hφ.eq_zero_of_notMem hy, hφ.gradient_eq_zero_of_notMem hy]; simp
    have ef := hfe φ hφ
    have eg := hge φ hφ
    simp only [zero_mul, add_zero] at ef eg
    have e : ∀ y, ⟪p y + (η * w y) • b y, ∇ φ y⟫ + s * w y * φ y =
        r ^ 2 * (⟪pρ y + (η * ρ y) • b y, ∇ φ y⟫ + s * ρ y * φ y) -
          ⟪pf y + (η * f y) • b y, ∇ φ y⟫ + s * ⟪pg y + (η * g y) • b y, ∇ φ y⟫ -
          s * (f y * φ y) + s * (s * (g y * φ y)) := fun y => by
      rw [hpx, hwx]
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
      ring
    have jρ' : Integrable (fun y => s * ρ y * φ y) (volume.restrict Ω) := by
      simpa only [mul_assoc] using jρ.const_mul s
    have kρ : Integrable (fun y => ⟪pρ y + (η * ρ y) • b y, ∇ φ y⟫ + s * ρ y * φ y)
      (volume.restrict Ω) := iρ.add jρ'
    simp only [e]
    rw [integral_comb kρ if' ig jf jg]
    have eρ' := eρ
    rw [integral_const_mul] at eρ'
    have e1 : r ^ 2 * ∫ y in Ω, (⟪pρ y + (η * ρ y) • b y, ∇ φ y⟫ + s * ρ y * φ y) =
        ∫ y in Ω, φ y := by rw [eρ', ← mul_assoc, hrs, one_mul]
    have e2 : ∫ y in Ω, S.indicator (1 : Plane → ℝ) y * φ y ≤ ∫ y in Ω, φ y :=
      integral_mono jS jφ fun y => mul_le_of_le_one_left (hφ0 y)
        (indicator_le_self' (fun _ _ => zero_le_one) y)
    have e3 : 0 ≤ ∫ y in Ω, g y * φ y := integral_nonneg fun y => mul_nonneg (hg0 y) (hφ0 y)
    have e4 : 0 ≤ s * (s * ∫ y in Ω, g y * φ y) := by positivity
    rw [e1, ef, eg]
    linarith
  · refine ⟨_, Bg.H10Sandwich.proof Ω hΩo _ f _ pf (hw.neg.posPart hΩo) hpf
      (Filter.Eventually.of_forall fun y => ⟨le_max_right _ _, max_le ?_ (hf0 y)⟩)⟩
    have h1 : 0 ≤ r ^ 2 * ρ y := mul_nonneg (by positivity) (hρ0 y)
    have h2 : 0 ≤ s * g y := mul_nonneg hs0.le (hg0 y)
    rw [hwx]
    linarith

end PlanarDrift.DensLower
