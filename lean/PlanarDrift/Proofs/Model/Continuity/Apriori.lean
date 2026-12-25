module

public import PlanarDrift.Statements.Model.Killed
import PlanarDrift.Proofs.Bg.Dirichlet.Basic
import PlanarDrift.Proofs.Model.Continuity.Schur
import PlanarDrift.Proofs.Model.KilledB.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Bounds in `H¹₀(U)` which are uniform in the drift, for the equation
`-∇·(∇v + α v b) + β b·∇v + θ v = f + ∇·G` with `(α, β) = (0, η)` or `(η, 0)`; for
`Killed.Continuous`
(`u.model.cont`). The set `U` may be unbounded if `θ > 0`. The bound of `v` in `L²` is
`exists_killedSol_bound` for `𝓛`, and for `𝓛*` it follows by duality; then the energy. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.ModelCont

variable {U : Set Plane} {α β θ H : ℝ} {b b' : Plane → Plane} {f v u : Plane → ℝ}
  {G p q : Plane → Plane}

/-- The equation `-∇·(∇v + α v b) + β b·∇v + θ v = f + ∇·G`. -/
@[expose] def LinEq (U : Set Plane) (α β θ : ℝ) (b : Plane → Plane) (f : Plane → ℝ)
    (G : Plane → Plane) (v : Plane → ℝ) (q : Plane → Plane) : Prop :=
  ∀ φ, IsTest U φ →
    ∫ x in U, (⟪q x + (α * v x) • b x, ∇ φ x⟫ + (β * ⟪b x, q x⟫ + θ * v x) * φ x) =
      ∫ x in U, (f x * φ x - ⟪G x, ∇ φ x⟫)

theorem linEq_drift {η : ℝ} (h : IsWeakDriftSol U η b θ f v q) : LinEq U 0 η θ b f 0 v q :=
  fun φ hφ => by simpa only [zero_mul, zero_smul, add_zero, Pi.zero_apply, inner_zero_left,
    sub_zero] using h φ hφ

theorem linEq_adjoint {η : ℝ} (h : IsWeakAdjointSol U η b θ f v q) : LinEq U η 0 θ b f 0 v q :=
  fun φ hφ => by
    have h1 := h φ hφ
    simpa only [zero_mul, zero_add, Pi.zero_apply, inner_zero_left, sub_zero] using h1

theorem memLp_flux' (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {κ : Measure Plane}
    (hv : MemLp v 2 κ) (hq : MemLp q 2 κ) (α : ℝ) :
    MemLp (fun x => q x + (α * v x) • b x) 2 κ := by
  refine hq.add ((hv.const_mul α).of_le ((hv.const_mul α).aestronglyMeasurable.smul
    hb.aestronglyMeasurable) (.of_forall fun x => ?_))
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb1 x)

theorem LinEq.test (h : LinEq U α β θ b f G v q) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hv : MemLp v 2 (volume.restrict U)) (hq : MemLp q 2 (volume.restrict U))
    (hf : MemLp f 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U)) (hu : IsH10 U u p) :
    ∫ x in U, (⟪q x + (α * v x) • b x, p x⟫ + (β * ⟪b x, q x⟫ + θ * v x) * u x) =
      ∫ x in U, (f x * u x - ⟪G x, p x⟫) :=
  DirichletAux.eq_of_isTest (F := fun x => q x + (α * v x) • b x)
    (h := fun x => β * ⟪b x, q x⟫ + θ * v x) (memLp_flux' hb hb1 hv hq α) hG
    ((KilledB.memLp_drift hb hb1 hq β).add (hv.const_mul θ)) hf h hu

/-- The difference of two solutions, for different drifts. -/
theorem LinEq.diff (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hb' : Measurable b')
    (hb1' : ∀ x, ‖b' x‖ ≤ 1) (hv : IsH1 U v q)
    (hu : IsH1 U u p) (h1 : LinEq U α β θ b f 0 v q) (h2 : LinEq U α β θ b' f 0 u p) :
    LinEq U α β θ b (fun x => -(β * ⟪b x - b' x, p x⟫)) (fun x => (α * u x) • (b x - b' x))
      (fun x => v x - u x) (fun x => q x - p x) := by
  intro φ hφ
  have i0 (c : Plane → Plane) (hc : Measurable c) (hc1 : ∀ x, ‖c x‖ ≤ 1) (w : Plane → ℝ)
      (s : Plane → Plane) (hw : IsH1 U w s) : Integrable (fun x =>
        ⟪s x + (α * w x) • c x, ∇ φ x⟫ + (β * ⟪c x, s x⟫ + θ * w x) * φ x) (volume.restrict U) :=
    (DirichletAux.integrable_inner (memLp_flux' hc hc1 hw.memLp hw.gradMemLp α)
      (hφ.memLp_gradient 2 _)).add
      (((KilledB.memLp_drift hc hc1 hw.gradMemLp β).add (hw.memLp.const_mul θ)).integrable_mul
        (hφ.memLp 2 _))
  have i1 := i0 b hb hb1 v q hv
  have i2 := i0 b' hb' hb1' u p hu
  have i3 := i0 b hb hb1 u p hu
  have e1 := (integral_sub i1 i3)
  have e2 := (integral_sub i2 i3)
  have e3 := (h1 φ hφ).trans (h2 φ hφ).symm
  have e4 : ∫ x in U, (-(β * ⟪b x - b' x, p x⟫) * φ x - ⟪(α * u x) • (b x - b' x), ∇ φ x⟫) =
      ∫ x in U, ((⟪p x + (α * u x) • b' x, ∇ φ x⟫ + (β * ⟪b' x, p x⟫ + θ * u x) * φ x) -
        (⟪p x + (α * u x) • b x, ∇ φ x⟫ + (β * ⟪b x, p x⟫ + θ * u x) * φ x)) :=
    integral_congr_ae (.of_forall fun x => by
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left]; ring)
  rw [e4, e2, ← e3, ← e1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left]
  ring

theorem integrable_sq {κ : Measure Plane} (hv : MemLp v 2 κ) : Integrable (fun x => v x ^ 2) κ :=
  hv.integrable_sq

theorem integrable_norm_sq {κ : Measure Plane} (hq : MemLp q 2 κ) :
    Integrable (fun x => ‖q x‖ ^ 2) κ := hq.norm.integrable_sq

/-- The energy estimate. -/
theorem LinEq.energy (h : LinEq U α β θ b f G v q) (hθ : 0 ≤ θ) (hα : |α| ≤ H) (hβ : |β| ≤ H)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hv : IsH10 U v q)
    (hf : MemLp f 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U)) :
    ∫ x in U, ‖q x‖ ^ 2 ≤ (∫ x in U, f x ^ 2) + 2 * (∫ x in U, ‖G x‖ ^ 2) +
      (1 + 8 * H ^ 2) * ∫ x in U, v x ^ 2 := by
  have h1 := h.test hb hb1 hv.memLp hv.gradMemLp hf hG hv
  have i1 := (DirichletAux.integrable_inner (memLp_flux' hb hb1 hv.memLp hv.gradMemLp α)
      hv.gradMemLp).add (((KilledB.memLp_drift hb hb1 hv.gradMemLp β).add
        (hv.memLp.const_mul θ)).integrable_mul hv.memLp)
  have i2 := (hf.integrable_mul hv.memLp).sub (DirichletAux.integrable_inner hG hv.gradMemLp)
  have j1 := integrable_sq hf
  have j2 := integrable_norm_sq hG
  have j3 := integrable_sq hv.memLp
  have j4 := integrable_norm_sq hv.gradMemLp
  have hH : 0 ≤ H := (abs_nonneg α).trans hα
  have h2 : 0 ≤ ∫ x in U, ((f x ^ 2 + 2 * ‖G x‖ ^ 2 + (1 + 8 * H ^ 2) * v x ^ 2 - ‖q x‖ ^ 2) +
      2 * ((⟪q x + (α * v x) • b x, q x⟫ + (β * ⟪b x, q x⟫ + θ * v x) * v x) -
        (f x * v x - ⟪G x, q x⟫))) := by
    refine integral_nonneg fun x => ?_
    have k1 : |⟪b x, q x⟫| ≤ ‖q x‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hb1 x))
    have k2 : |⟪G x, q x⟫| ≤ ‖G x‖ * ‖q x‖ := abs_real_inner_le_norm _ _
    have k3 (γ : ℝ) (hγ : |γ| ≤ H) : -(H * |v x| * ‖q x‖) ≤ γ * v x * ⟪b x, q x⟫ := by
      refine (neg_le_neg ?_).trans (neg_abs_le _)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hγ (abs_nonneg _)) k1 (abs_nonneg _)
        (mul_nonneg hH (abs_nonneg _))
    have k4 := k3 α hα
    have k5 := k3 β hβ
    have k6 := (neg_le_neg k2).trans (neg_abs_le _)
    have k7 : (H * |v x|) ^ 2 = H ^ 2 * v x ^ 2 := by rw [mul_pow, sq_abs]
    have k8 : 0 ≤ θ * v x ^ 2 := mul_nonneg hθ (sq_nonneg _)
    simp only [Pi.zero_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linear_combination sq_nonneg (f x - v x) + (1 / 2 : ℝ) * sq_nonneg (‖q x‖ - 2 * ‖G x‖)
      + (1 / 2 : ℝ) * sq_nonneg (‖q x‖ - 4 * (H * |v x|)) + 2 * k4 + 2 * k5 + 2 * k6
      + 2 * k8 + 8 * k7
  have e0 : ∫ x in U, ((⟪q x + (α * v x) • b x, q x⟫ + (β * ⟪b x, q x⟫ + θ * v x) * v x) -
        (f x * v x - ⟪G x, q x⟫)) = 0 := by
    rw [← sub_eq_zero.2 h1]
    exact integral_sub i1 i2
  have j5 : Integrable (fun x => f x ^ 2 + 2 * ‖G x‖ ^ 2) (volume.restrict U) :=
    j1.add (j2.const_mul 2)
  have j6 : Integrable (fun x => f x ^ 2 + 2 * ‖G x‖ ^ 2 + (1 + 8 * H ^ 2) * v x ^ 2)
    (volume.restrict U) := j5.add (j3.const_mul _)
  have e1 := integral_add (j6.sub j4) ((i1.sub i2).const_mul 2)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at e1
  rw [e1, integral_const_mul, e0, integral_sub j6 j4, integral_add j5 (j3.const_mul _),
    integral_add j1 (j2.const_mul 2), integral_const_mul, integral_const_mul] at h2
  linarith only [h2]

theorem integral_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : Measure Plane} {g : Plane → E} (hg : MemLp g 2 κ) :
    ∫ x, ‖g x‖ ^ 2 ∂κ = (eLpNorm g 2 κ).toReal ^ 2 := by
  rw [← Spaces.norm_toLp_sq hg, Lp.norm_toLp]

theorem tendsto_eLpNorm_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : Measure Plane} {g : ℕ → Plane → E} (hg : ∀ n, MemLp (g n) 2 κ) :
    Tendsto (fun n => eLpNorm (g n) 2 κ) atTop (𝓝 0) ↔
      Tendsto (fun n => ∫ x, ‖g n x‖ ^ 2 ∂κ) atTop (𝓝 0) := by
  have e (n : ℕ) := integral_sq_eq (hg n)
  simp only [e]
  rw [← ENNReal.tendsto_toReal_iff (fun n => (hg n).eLpNorm_ne_top) ENNReal.zero_ne_top,
    ENNReal.toReal_zero]
  constructor
  · intro h; simpa using h.pow 2
  · intro h
    have h1 := h.sqrt
    simpa [Real.sqrt_sq] using h1

private theorem mul_le_young {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    s * t ≤ a * s ^ 2 + (4 * a)⁻¹ * t ^ 2 := by
  have h := two_mul_le_add_mul_sq (a := s) (b := t) (mul_pos two_pos ha)
  rw [mul_inv] at h ⊢
  linear_combination (1 / 2 : ℝ) * h

/-- The bound for the solutions of `LinEq`, uniform in the drift. -/
theorem exists_apriori (hS : Killed.Solves.Stmt) (hK : Killed.Kernel.Stmt)
    (hR : Resolvent.Kernel.Stmt) (hU : IsOpen U) (η : ℝ)
    (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ (α β : ℝ) (b : Plane → Plane) (f : Plane → ℝ) (G : Plane → Plane) (v : Plane → ℝ)
        (q : Plane → Plane), (α = 0 ∧ β = η ∧ G = 0) ∨ (α = η ∧ β = 0) → Measurable b →
        (∀ x, ‖b x‖ ≤ 1) → MemLp f 2 (volume.restrict U) → MemLp G 2 (volume.restrict U) →
        IsH10 U v q → LinEq U α β θ b f G v q →
        (∫ x in U, v x ^ 2) + ∫ x in U, ‖q x‖ ^ 2 ≤
          M * ((∫ x in U, f x ^ 2) + ∫ x in U, ‖G x‖ ^ 2) := by
  have hθ0 : 0 ≤ θ := hθ.elim le_of_lt And.left
  obtain ⟨C, hC, H⟩ := exists_killedSol_bound hS hK hR hU η hθ
  set c := C.toReal ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set d := 1 + 8 * |η| ^ 2 with hd
  have hd0 : 1 ≤ d := by rw [hd]; linarith only [sq_nonneg |η|]
  -- the bound for `𝓛`
  have h1 (b : Plane → Plane) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (f : Plane → ℝ)
      (hf : MemLp f 2 (volume.restrict U)) :
      ∫ x in U, killedSol U η b θ f x ^ 2 ≤ c * ∫ x in U, f x ^ 2 := by
    obtain ⟨-, -, -, p, hp, -⟩ := hS U η θ b hU hθ hb hb1 f hf
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hf.eLpNorm_ne_top) (H b hb hb1 f hf)
    rw [ENNReal.toReal_mul] at h2
    have h3 := integral_sq_eq hp.memLp
    have h4 := integral_sq_eq hf
    simp only [Real.norm_eq_abs, sq_abs] at h3 h4
    rw [h3, h4, hc, ← mul_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
  -- an a priori bound in `L²` gives the claim
  have h2 (α β : ℝ) (hα : |α| ≤ |η|) (hβ : |β| ≤ |η|) (b : Plane → Plane) (f : Plane → ℝ)
      (G : Plane → Plane) (v : Plane → ℝ) (q : Plane → Plane) (hb : Measurable b)
      (hb1 : ∀ x, ‖b x‖ ≤ 1) (hf : MemLp f 2 (volume.restrict U))
      (hG : MemLp G 2 (volume.restrict U)) (hv : IsH10 U v q) (h : LinEq U α β θ b f G v q) (m : ℝ)
      (hm : 0 ≤ m)
      (hvm : ∫ x in U, v x ^ 2 ≤ m * ((∫ x in U, f x ^ 2) + ∫ x in U, ‖G x‖ ^ 2)) :
      (∫ x in U, v x ^ 2) + ∫ x in U, ‖q x‖ ^ 2 ≤
        (2 + (1 + d) * m) * ((∫ x in U, f x ^ 2) + ∫ x in U, ‖G x‖ ^ 2) := by
    have h3 := h.energy hθ0 hα hβ hb hb1 hv hf hG
    have h4 : 0 ≤ ∫ x in U, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h5 := mul_le_mul_of_nonneg_left hvm (by linarith only [hd0] : 0 ≤ 1 + d)
    rw [← hd] at h3
    linarith only [h3, h4, h5]
  set M := 1 + d * c with hM
  have hM0 : 0 < M := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (zero_le_one.trans hd0) hc0)
  have hcM : 0 < c + M := add_pos_of_nonneg_of_pos hc0 hM0
  have hm0 : 0 ≤ c + 2 * (c + M) := add_nonneg hc0 (mul_nonneg zero_le_two hcM.le)
  refine ⟨2 + (1 + d) * (c + 2 * (c + M)), add_nonneg zero_le_two
    (mul_nonneg (add_nonneg zero_le_one (zero_le_one.trans hd0)) hm0),
    fun α β b f G v q hαβ hb hb1 hf hG hv h => ?_⟩
  have hf0 : 0 ≤ ∫ x in U, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hG0 : 0 ≤ ∫ x in U, ‖G x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rcases hαβ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine h2 0 β (by simp) le_rfl b f 0 v q hb hb1 hf hG hv h _ hm0 ?_
    obtain ⟨-, -, -, p, hp, -, huniq⟩ := hS U β θ b hU hθ hb hb1 f hf
    have h3 := huniq v q hv fun φ hφ => by
      simpa only [zero_mul, zero_smul, add_zero, Pi.zero_apply, inner_zero_left, sub_zero]
        using h φ hφ
    have h4 : ∫ x in U, v x ^ 2 = ∫ x in U, killedSol U β b θ f x ^ 2 :=
      integral_congr_ae (h3.mono fun x hx => by simp only [hx])
    rw [h4]
    refine (h1 b hb hb1 f hf).trans ?_
    linarith only [mul_nonneg hc0 hG0, mul_nonneg hcM.le (add_nonneg hf0 hG0)]
  · refine h2 α 0 le_rfl (by simp) b f G v q hb hb1 hf hG hv h _ hm0 ?_
    obtain ⟨-, -, -, ps, hs, hsw, -⟩ := hS U α θ b hU hθ hb hb1 v hv.memLp
    set s := killedSol U α b θ v
    have hsE := linEq_drift hsw
    have k1 := hsE.test hb hb1 hs.memLp hs.gradMemLp hv.memLp MemLp.zero hv
    have k2 := h.test hb hb1 hv.memLp hv.gradMemLp hf hG hs
    have k3 : ∫ x in U, v x ^ 2 = ∫ x in U, (f x * s x - ⟪G x, ps x⟫) := by
      rw [← k2]
      refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
        (k1.symm.trans (integral_congr_ae (.of_forall fun x => ?_)))
      · simp only [Pi.zero_apply, inner_zero_left, sub_zero, sq]
      · simp only [zero_mul, zero_smul, add_zero, zero_add, inner_add_left, real_inner_smul_left,
          real_inner_comm (q x) (ps x)]
        ring
    have k4 := h1 b hb hb1 v hv.memLp
    have k5 := hsE.energy hθ0 (H := |α|) (by simp) le_rfl hb hb1 hs hv.memLp MemLp.zero
    rw [← hd] at k5
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, mul_zero, add_zero] at k5
    set V := ∫ x in U, v x ^ 2 with hV
    have hV0 : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
    have k6 : ∫ x in U, ‖ps x‖ ^ 2 ≤ M * V := by
      have := mul_le_mul_of_nonneg_left k4 (zero_le_one.trans hd0)
      rw [hM]; linarith only [k5, this]
    have k7 : ∫ x in U, (f x * s x - ⟪G x, ps x⟫) ≤
        ∫ x in U, (((c + M) * f x ^ 2 + M * ‖G x‖ ^ 2) +
          (4 * (c + M))⁻¹ * s x ^ 2 + (4 * M)⁻¹ * ‖ps x‖ ^ 2) := by
      refine integral_mono ((hf.integrable_mul hs.memLp).sub
        (DirichletAux.integrable_inner hG hs.gradMemLp))
        (((((integrable_sq hf).const_mul _).add ((integrable_norm_sq hG).const_mul _)).add
          ((integrable_sq hs.memLp).const_mul _)).add
            ((integrable_norm_sq hs.gradMemLp).const_mul _)) fun x => ?_
      have y2 := mul_le_young hcM (f x) (s x)
      have y3 := mul_le_young hM0 ‖G x‖ ‖ps x‖
      have y4 := (neg_le_abs ⟪G x, ps x⟫).trans (abs_real_inner_le_norm (G x) (ps x))
      beta_reduce
      linear_combination y2 + y3 + y4
    have k8 : ∫ x in U, (((c + M) * f x ^ 2 + M * ‖G x‖ ^ 2) +
          (4 * (c + M))⁻¹ * s x ^ 2 + (4 * M)⁻¹ * ‖ps x‖ ^ 2) =
        (c + M) * (∫ x in U, f x ^ 2) + M * (∫ x in U, ‖G x‖ ^ 2) +
          (4 * (c + M))⁻¹ * (∫ x in U, s x ^ 2) + (4 * M)⁻¹ * ∫ x in U, ‖ps x‖ ^ 2 := by
      have l1 := (integrable_sq hf).const_mul (c + M)
      have l2 := (integrable_norm_sq hG).const_mul M
      have l3 := (integrable_sq hs.memLp).const_mul (4 * (c + M))⁻¹
      have l4 := (integrable_norm_sq hs.gradMemLp).const_mul (4 * M)⁻¹
      have l5 : Integrable (fun x => (c + M) * f x ^ 2 + M * ‖G x‖ ^ 2) (volume.restrict U) :=
        l1.add l2
      have l6 : Integrable (fun x => (c + M) * f x ^ 2 + M * ‖G x‖ ^ 2 +
        (4 * (c + M))⁻¹ * s x ^ 2) (volume.restrict U) := l5.add l3
      rw [integral_add l6 l4, integral_add l5 l3, integral_add l1 l2]
      simp only [integral_const_mul]
    have k9 : (4 * (c + M))⁻¹ * (∫ x in U, s x ^ 2) ≤ 1 / 4 * V := by
      calc _ ≤ (4 * (c + M))⁻¹ * ((c + M) * V) :=
            mul_le_mul_of_nonneg_left
              (k4.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM0.le) hV0))
              (inv_nonneg.2 (mul_nonneg zero_le_four hcM.le))
        _ = _ := by rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ hcM.ne', one_div]
    have k10 : (4 * M)⁻¹ * (∫ x in U, ‖ps x‖ ^ 2) ≤ 1 / 4 * V := by
      calc _ ≤ (4 * M)⁻¹ * (M * V) :=
            mul_le_mul_of_nonneg_left k6 (inv_nonneg.2 (mul_nonneg zero_le_four hM0.le))
        _ = _ := by rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ hM0.ne', one_div]
    rw [k8, ← k3] at k7
    linear_combination 2 * k7 + 2 * k9 + 2 * k10 + mul_nonneg hc0 hf0 + 3 * mul_nonneg hc0 hG0

end PlanarDrift.ModelCont
