module

public import PlanarDrift.Defs.Gauged
public import PlanarDrift.Proofs.Bg.Dirichlet.LaxMilgram

/-! Weak solutions of `-∇·(∇u + α u b) + β b·∇u + μ u = f + ∇·g` in `H¹₀(V)`, for any open set `V`,
also unbounded, with a mass `μ` which may depend on the point: the energy inequality, existence and
uniqueness for a large constant mass. Tools for the targets `Killed.Solves`, `Killed.Adjoint` and
`Killed.Data` (§7.1, §8.3). The cases `(α, β) = (0, η)` and `(η, 0)` are `𝓛` and `𝓛*`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.KilledAux

open DirichletAux Spaces

variable {V : Set Plane} {α β H Λ : ℝ} {b g p : Plane → Plane} {μ f u : Plane → ℝ}

/-- `-∇·(∇u + α u b) + β b·∇u + μ u = f + ∇·g` in `V`, where `p` is the gradient of `u`. -/
@[expose] def Eqn (V : Set Plane) (α β : ℝ) (b : Plane → Plane) (μ f : Plane → ℝ)
    (g : Plane → Plane)
    (u : Plane → ℝ) (p : Plane → Plane) : Prop :=
  ∀ φ, IsTest V φ → ∫ x in V, (⟪p x + (α * u x) • b x, ∇ φ x⟫ +
      (β * ⟪b x, p x⟫ + μ x * u x) * φ x) =
    ∫ x in V, (f x * φ x - ⟪g x, ∇ φ x⟫)

theorem memLp_smul_drift (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (α : ℝ)
    {κ : Measure Plane} (hu : MemLp u 2 κ) : MemLp (fun x => (α * u x) • b x) 2 κ := by
  refine (hu.const_mul α).mono ((hu.const_mul α).aestronglyMeasurable.smul
    hb.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb1 x)

theorem memLp_inner_drift (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (β : ℝ)
    {κ : Measure Plane} (hp : MemLp p 2 κ) : MemLp (fun x => β * ⟪b x, p x⟫) 2 κ := by
  have h : MemLp (fun x => ⟪b x, p x⟫) 2 κ := by
    refine hp.mono (hb.aestronglyMeasurable.inner hp.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb1 x))
  exact h.const_mul β

theorem memLp_mass {κ : Measure Plane} (hμ : Measurable μ) {M : ℝ} (hM : ∀ x, |μ x| ≤ M)
    (hu : MemLp u 2 κ) : MemLp (fun x => μ x * u x) 2 κ := by
  refine (hu.const_mul M).mono (hμ.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM x).trans (le_abs_self M)) (norm_nonneg _)

/-- The equation holds for test functions in `H¹₀`. -/
theorem Eqn.isH10 (h : Eqn V α β b μ f g u p) (hu : MemLp u 2 (volume.restrict V))
    (hp : MemLp p 2 (volume.restrict V)) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hμ : Measurable μ) {M : ℝ} (hM : ∀ x, |μ x| ≤ M) (hf : MemLp f 2 (volume.restrict V))
    (hg : MemLp g 2 (volume.restrict V)) {w : Plane → ℝ} {r : Plane → Plane} (hw : IsH10 V w r) :
    ∫ x in V, (⟪p x + (α * u x) • b x, r x⟫ + (β * ⟪b x, p x⟫ + μ x * u x) * w x) =
      ∫ x in V, (f x * w x - ⟪g x, r x⟫) :=
  eq_of_isTest (hp.add (memLp_smul_drift hb hb1 α hu)) hg
    ((memLp_inner_drift hb hb1 β hp).add (memLp_mass hμ hM hu)) hf h hw

/-- The drift terms, for one of `α`, `β` equal to zero and `|⟪b, p⟫| ≤ n`. -/
private theorem neg_le_drift_term {α β H s t n : ℝ} (hαβ : α = 0 ∨ β = 0) (hα : |α| ≤ H)
    (hβ : |β| ≤ H) (ht : |t| ≤ n) : -(n ^ 2 / 4 + H ^ 2 * s ^ 2) ≤ (α + β) * s * t := by
  have h : |α + β| ≤ H := by rcases hαβ with rfl | rfl <;> simpa
  have h1 : |(α + β) * s * t| ≤ H * |s| * n := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h (abs_nonneg s)) ht (abs_nonneg t)
      (mul_nonneg ((abs_nonneg _).trans hα) (abs_nonneg s))
  have h2 : (H * |s|) ^ 2 = H ^ 2 * s ^ 2 := by rw [mul_pow, sq_abs]
  linarith only [neg_le_of_abs_le h1, h2, sq_nonneg (n / 2 - H * |s|)]

/-- The energy inequality. -/
theorem Eqn.energy (h : Eqn V α β b μ f g u p) (hu : IsH10 V u p) (hαβ : α = 0 ∨ β = 0)
    (hα : |α| ≤ H) (hβ : |β| ≤ H) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hμ : Measurable μ) {M : ℝ} (hM : ∀ x, |μ x| ≤ M) (hf : MemLp f 2 (volume.restrict V))
    (hg : MemLp g 2 (volume.restrict V)) :
    (∫ x in V, ‖p x‖ ^ 2) / 2 + ∫ x in V, μ x * u x ^ 2 ≤
      (∫ x in V, f x * u x) + H ^ 2 * (∫ x in V, u x ^ 2) + ∫ x in V, ‖g x‖ ^ 2 := by
  have key := h.isH10 hu.memLp hu.gradMemLp hb hb1 hμ hM hf hg hu
  have i1 : Integrable (fun x => ‖p x‖ ^ 2) (volume.restrict V) :=
    hu.gradMemLp.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun x => u x ^ 2) (volume.restrict V) := hu.memLp.integrable_sq
  have i3 : Integrable (fun x => ‖g x‖ ^ 2) (volume.restrict V) :=
    hg.integrable_norm_pow two_ne_zero
  have i4 : Integrable (fun x => f x * u x) (volume.restrict V) := hf.integrable_mul hu.memLp
  have i5 : Integrable (fun x => μ x * u x ^ 2) (volume.restrict V) :=
    ((memLp_mass hμ hM hu.memLp).integrable_mul hu.memLp).congr
      (.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i6 : Integrable (fun x => f x * u x - ⟪g x, p x⟫) (volume.restrict V) :=
    i4.sub (integrable_inner hg hu.gradMemLp)
  have i7 : Integrable (fun x => ⟪p x + (α * u x) • b x, p x⟫ +
      (β * ⟪b x, p x⟫ + μ x * u x) * u x) (volume.restrict V) :=
    (integrable_inner (hu.gradMemLp.add (memLp_smul_drift hb hb1 α hu.memLp)) hu.gradMemLp).add
      (((memLp_inner_drift hb hb1 β hu.gradMemLp).add
        (memLp_mass hμ hM hu.memLp)).integrable_mul hu.memLp)
  have i8 : Integrable (fun x => ‖p x‖ ^ 2 / 2 + μ x * u x ^ 2 - (f x * u x + H ^ 2 * u x ^ 2 +
      ‖g x‖ ^ 2)) (volume.restrict V) :=
    ((i1.div_const 2).add i5).sub ((i4.add (i2.const_mul _)).add i3)
  have hle : ∫ x in V, (‖p x‖ ^ 2 / 2 + μ x * u x ^ 2 - (f x * u x + H ^ 2 * u x ^ 2 +
      ‖g x‖ ^ 2)) ≤ ∫ x in V, ((⟪p x + (α * u x) • b x, p x⟫ +
        (β * ⟪b x, p x⟫ + μ x * u x) * u x) - (f x * u x - ⟪g x, p x⟫)) := by
    refine integral_mono i8 (i7.sub i6) fun x => ?_
    have h1 : |⟪b x, p x⟫| ≤ ‖p x‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb1 x))
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (g x) (p x))
    have h3 := neg_le_drift_term (s := u x) hαβ hα hβ h1
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith only [h2, h3, sq_nonneg (‖p x‖ / 2 - ‖g x‖)]
  have e1 := integral_add (i1.div_const 2) i5
  have e2 := integral_add (i4.add (i2.const_mul (H ^ 2))) i3
  have e3 := integral_add i4 (i2.const_mul (H ^ 2))
  have e4 := integral_sub ((i1.div_const 2).add i5) ((i4.add (i2.const_mul (H ^ 2))).add i3)
  simp only [Pi.add_apply] at e1 e2 e3 e4
  rw [integral_sub i7 i6, key, sub_self, e4, e1, e2, e3, integral_const_mul, integral_div] at hle
  linarith only [hle]

theorem Eqn.sub {f' u' : Plane → ℝ} {g' p' : Plane → Plane} (h : Eqn V α β b μ f g u p)
    (h' : Eqn V α β b μ f' g' u' p') (hu : IsH1 V u p) (hu' : IsH1 V u' p')
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hμ : Measurable μ) {M : ℝ} (hM : ∀ x, |μ x| ≤ M)
    (hf : MemLp f 2 (volume.restrict V)) (hf' : MemLp f' 2 (volume.restrict V))
    (hg : MemLp g 2 (volume.restrict V)) (hg' : MemLp g' 2 (volume.restrict V)) :
    Eqn V α β b μ (f - f') (g - g') (u - u') (p - p') := by
  intro φ hφ
  have hm := hφ.memLp 2 (volume.restrict V)
  have hdm := hφ.memLp_gradient 2 (volume.restrict V)
  have I : ∀ {u : Plane → ℝ} {p : Plane → Plane}, IsH1 V u p →
      Integrable (fun x => ⟪p x + (α * u x) • b x, ∇ φ x⟫ +
        (β * ⟪b x, p x⟫ + μ x * u x) * φ x) (volume.restrict V) := fun hu =>
    (integrable_inner (hu.gradMemLp.add (memLp_smul_drift hb hb1 α hu.memLp)) hdm).add
      (((memLp_inner_drift hb hb1 β hu.gradMemLp).add
        (memLp_mass hμ hM hu.memLp)).integrable_mul hm)
  have J : ∀ {f : Plane → ℝ} {g : Plane → Plane}, MemLp f 2 (volume.restrict V) →
      MemLp g 2 (volume.restrict V) →
      Integrable (fun x => f x * φ x - ⟪g x, ∇ φ x⟫) (volume.restrict V) := fun hf hg =>
    (hf.integrable_mul hm).sub (integrable_inner hg hdm)
  have e := congrArg₂ (· - ·) (h φ hφ) (h' φ hφ)
  rw [← integral_sub (I hu) (I hu'), ← integral_sub (J hf hg) (J hf' hg')] at e
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
    (e.trans (integral_congr_ae (.of_forall fun x => ?_)))
  · simp only [Pi.sub_apply, inner_add_left, inner_sub_left, inner_sub_right,
      real_inner_smul_left]
    ring
  · simp only [Pi.sub_apply, inner_sub_left]
    ring

/-- A large mass: the energy bounds the function and the gradient. -/
theorem Eqn.bound (h : Eqn V α β b (fun _ => Λ) f g u p) (hu : IsH10 V u p)
    (hαβ : α = 0 ∨ β = 0)
    (hα : |α| ≤ H) (hβ : |β| ≤ H) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hΛ : 0 < Λ) (hH : 16 * H ^ 2 ≤ Λ) (hf : MemLp f 2 (volume.restrict V))
    (hg : MemLp g 2 (volume.restrict V)) :
    (∫ x in V, ‖p x‖ ^ 2) + Λ * ∫ x in V, u x ^ 2 ≤
      2 * Λ⁻¹ * (∫ x in V, f x ^ 2) + 4 * ∫ x in V, ‖g x‖ ^ 2 := by
  have e := h.energy hu hαβ hα hβ hb hb1 measurable_const (M := |Λ|) (fun _ => le_rfl) hf hg
  have i2 : Integrable (fun x => u x ^ 2) (volume.restrict V) := hu.memLp.integrable_sq
  have i4 : Integrable (fun x => f x * u x) (volume.restrict V) := hf.integrable_mul hu.memLp
  have i5 : Integrable (fun x => f x ^ 2) (volume.restrict V) := hf.integrable_sq
  have h1 : ∫ x in V, f x * u x ≤ ∫ x in V, (Λ⁻¹ * f x ^ 2 + Λ / 4 * u x ^ 2) := by
    refine integral_mono i4 ((i5.const_mul _).add (i2.const_mul _)) fun x => ?_
    have h2 : Λ⁻¹ * f x ^ 2 + Λ / 4 * u x ^ 2 - f x * u x = Λ⁻¹ * (f x - Λ / 2 * u x) ^ 2 := by
      linear_combination (f x * u x - Λ / 4 * u x ^ 2) * inv_mul_cancel₀ hΛ.ne'
    have h3 : 0 ≤ Λ⁻¹ * (f x - Λ / 2 * u x) ^ 2 :=
      mul_nonneg (inv_nonneg.2 hΛ.le) (sq_nonneg _)
    linarith only [h2, h3]
  rw [integral_add (i5.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at h1
  rw [integral_const_mul] at e
  have h4 : 0 ≤ ∫ x in V, u x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h5 := mul_le_mul_of_nonneg_right hH h4
  have h6 : 0 ≤ ∫ x in V, ‖p x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h7 : 0 ≤ ∫ x in V, ‖g x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h8 : 0 ≤ Λ⁻¹ * ∫ x in V, f x ^ 2 :=
    mul_nonneg (inv_pos.2 hΛ).le (integral_nonneg fun x => sq_nonneg _)
  linarith only [e, h1, h5, h6, h7, h8, mul_nonneg hΛ.le h4]

theorem ae_eq_zero_of_integral_sq (hu : MemLp u 2 (volume.restrict V))
    (h : ∫ x in V, u x ^ 2 ≤ 0) : u =ᵐ[volume.restrict V] 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u x)) hu.integrable_sq).1
    (le_antisymm h (integral_nonneg fun x => sq_nonneg _))
  exact h1.mono fun x hx => by simpa using hx

/-- Uniqueness for a large mass. -/
theorem Eqn.unique {u' : Plane → ℝ} {p' : Plane → Plane}
    (h : Eqn V α β b (fun _ => Λ) f g u p) (h' : Eqn V α β b (fun _ => Λ) f g u' p')
    (hu : IsH10 V u p) (hu' : IsH10 V u' p') (hαβ : α = 0 ∨ β = 0)
    (hα : |α| ≤ H) (hβ : |β| ≤ H) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hΛ : 0 < Λ) (hH : 16 * H ^ 2 ≤ Λ) (hf : MemLp f 2 (volume.restrict V))
    (hg : MemLp g 2 (volume.restrict V)) : u =ᵐ[volume.restrict V] u' := by
  have e := (h.sub h' hu.toIsH1 hu'.toIsH1 hb hb1 measurable_const (M := |Λ|) (fun _ => le_rfl)
    hf hf hg hg).bound (hu.sub hu') hαβ hα hβ hb hb1 hΛ hH (hf.sub hf) (hg.sub hg)
  simp only [sub_self, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, integral_zero, mul_zero, add_zero] at e
  have h1 : 0 ≤ ∫ x in V, ‖(p - p') x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h2 := ae_eq_zero_of_integral_sq (hu.sub hu').memLp
    (nonpos_of_mul_nonpos_right (by linarith) hΛ)
  exact h2.mono fun x hx => sub_eq_zero.1 hx

private theorem exists_form {κ : Measure Plane} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P₁ : E →L[ℝ] Lp ℝ 2 κ) (P₂ : E →L[ℝ] Lp Plane 2 κ)
    (hb : MemLp b ∞ κ) (α β Λ : ℝ) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, ∀ x y,
      B x y = ∫ z, (⟪P₂ x z + (α * P₁ x z) • b z, P₂ y z⟫ +
        (β * ⟪b z, P₂ x z⟫ + Λ * P₁ x z) * P₁ y z) ∂κ := by
  let S : ℝ →L[ℝ] Plane →L[ℝ] Plane := ContinuousLinearMap.lsmul ℝ ℝ
  let I : Plane →L[ℝ] Plane →L[ℝ] ℝ := innerSL ℝ
  let A₃ : Lp ℝ 2 κ →L[ℝ] Lp Plane 2 κ := S.flip.holderL κ ∞ 2 2 (hb.toLp b)
  let A₄ : Lp Plane 2 κ →L[ℝ] Lp ℝ 2 κ := I.holderL κ ∞ 2 2 (hb.toLp b)
  let F : E →L[ℝ] Lp Plane 2 κ := P₂ + α • A₃.comp P₁
  let G : E →L[ℝ] Lp ℝ 2 κ := β • A₄.comp P₂ + Λ • P₁
  have hA₃ : ∀ u : Lp ℝ 2 κ, A₃ u =ᵐ[κ] fun z => u z • b z := by
    intro u
    filter_upwards [S.flip.coeFn_holder (r := 2) (hb.toLp b) u, hb.coeFn_toLp] with z h1 h2
    exact h1.trans (congrArg (fun t => S.flip t (u z)) h2)
  have hA₄ : ∀ p : Lp Plane 2 κ, A₄ p =ᵐ[κ] fun z => ⟪b z, p z⟫ := by
    intro p
    filter_upwards [I.coeFn_holder (r := 2) (hb.toLp b) p, hb.coeFn_toLp] with z h1 h2
    exact h1.trans (congrArg (fun t => I t (p z)) h2)
  have hF : ∀ x, F x =ᵐ[κ] fun z => P₂ x z + (α * P₁ x z) • b z := by
    intro x
    change ⇑(P₂ x + α • A₃ (P₁ x)) =ᵐ[κ] _
    filter_upwards [Lp.coeFn_add (P₂ x) (α • A₃ (P₁ x)), Lp.coeFn_smul α (A₃ (P₁ x)),
      hA₃ (P₁ x)] with z h1 h2 h3
    simp only [h1, h2, h3, Pi.add_apply, Pi.smul_apply, smul_smul]
  have hG : ∀ x, G x =ᵐ[κ] fun z => β * ⟪b z, P₂ x z⟫ + Λ * P₁ x z := by
    intro x
    change ⇑(β • A₄ (P₂ x) + Λ • P₁ x) =ᵐ[κ] _
    filter_upwards [Lp.coeFn_add (β • A₄ (P₂ x)) (Λ • P₁ x), Lp.coeFn_smul β (A₄ (P₂ x)),
      Lp.coeFn_smul Λ (P₁ x), hA₄ (P₂ x)] with z h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨(innerSL ℝ).bilinearComp F P₂ + (innerSL ℝ).bilinearComp G P₁, fun x y => ?_⟩
  change ⟪F x, P₂ y⟫ + ⟪G x, P₁ y⟫ = _
  refine (congrArg₂ (· + ·) (L2.inner_def _ _) (L2.inner_def _ _)).trans
    ((integral_add (L2.integrable_inner (𝕜 := ℝ) _ _)
      (L2.integrable_inner (𝕜 := ℝ) _ _)).symm.trans (integral_congr_ae ?_))
  filter_upwards [hF x, hG x] with z h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm (P₁ y z)]

private theorem solve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P₁ : E →L[ℝ] Lp ℝ 2 (volume.restrict V))
    (P₂ : E →L[ℝ] Lp Plane 2 (volume.restrict V))
    (hP : ∀ x, IsH10 V (P₁ x) (P₂ x))
    (hrep : ∀ (u : Plane → ℝ) (p : Plane → Plane), IsH10 V u p →
      ∃ x, P₁ x =ᵐ[volume.restrict V] u ∧ P₂ x =ᵐ[volume.restrict V] p)
    (hnorm : ∀ x, ‖x‖ ^ 2 = ‖P₁ x‖ ^ 2 + ‖P₂ x‖ ^ 2)
    (hαβ : α = 0 ∨ β = 0) (hα : |α| ≤ H) (hβ : |β| ≤ H) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (hΛ : 0 < Λ) (hH : 16 * H ^ 2 ≤ Λ)
    (hf : MemLp f 2 (volume.restrict V)) (hg : MemLp g 2 (volume.restrict V)) :
    ∃ u p, IsH10 V u p ∧ Eqn V α β b (fun _ => Λ) f g u p := by
  have hbi : MemLp b ∞ (volume.restrict V) :=
    memLp_top_of_bound hb.aestronglyMeasurable 1 (.of_forall hb1)
  obtain ⟨B, hB⟩ := exists_form P₁ P₂ hbi α β Λ
  have co : IsCoercive B := by
    refine ⟨min (1 / 2) (Λ / 2), lt_min one_half_pos (half_pos hΛ), fun x => ?_⟩
    let u := P₁ x
    let p := P₂ x
    have hu : MemLp u 2 (volume.restrict V) := Lp.memLp u
    have hp : MemLp p 2 (volume.restrict V) := Lp.memLp p
    have e1 : ‖u‖ ^ 2 = ∫ z in V, u z ^ 2 := by
      have h := norm_toLp_sq (Lp.memLp u)
      rw [Lp.toLp_coeFn] at h
      simpa using h
    have e2 : ‖p‖ ^ 2 = ∫ z in V, ‖p z‖ ^ 2 := by
      have h := norm_toLp_sq (Lp.memLp p)
      rwa [Lp.toLp_coeFn] at h
    have i1 : Integrable (fun x => ‖p x‖ ^ 2) (volume.restrict V) :=
      hp.integrable_norm_pow two_ne_zero
    have i2 : Integrable (fun x => u x ^ 2) (volume.restrict V) := hu.integrable_sq
    have hle : ∫ z in V, (1 / 2 * ‖p z‖ ^ 2 + Λ / 2 * u z ^ 2) ≤ B x x := by
      rw [hB]
      refine integral_mono ((i1.const_mul _).add (i2.const_mul _))
        ((integrable_inner (hp.add (memLp_smul_drift hb hb1 α hu))
          hp).add (((memLp_inner_drift hb hb1 β hp).add
          (hu.const_mul Λ)).integrable_mul hu)) fun z => ?_
      have h1 : |⟪b z, p z⟫| ≤ ‖p z‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb1 z))
      have h3 := neg_le_drift_term (s := u z) hαβ hα hβ h1
      change _ ≤ ⟪p z + (α * u z) • b z, p z⟫ + (β * ⟪b z, p z⟫ + Λ * u z) * u z
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith only [h3, mul_le_mul_of_nonneg_right hH (sq_nonneg (u z)), sq_nonneg ‖p z‖,
        mul_nonneg hΛ.le (sq_nonneg (u z))]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      ← e1, ← e2] at hle
    rw [mul_assoc, ← sq, hnorm]
    change min (1 / 2) (Λ / 2) * (‖u‖ ^ 2 + ‖p‖ ^ 2) ≤ B x x
    linarith only [hle, mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (Λ / 2)) (sq_nonneg ‖u‖),
      mul_le_mul_of_nonneg_right (min_le_left (1 / 2) (Λ / 2)) (sq_nonneg ‖p‖)]
  let T : E →L[ℝ] ℝ := (innerSL ℝ (hf.toLp f)).comp P₁ - (innerSL ℝ (hg.toLp g)).comp P₂
  obtain ⟨v, hv⟩ : ∃ v, co.continuousLinearEquivOfBilin v =
      (InnerProductSpace.toDual ℝ E).symm T :=
    ⟨_, co.continuousLinearEquivOfBilin.apply_symm_apply _⟩
  have hsol : ∀ y, B v y = T y := fun y => by
    rw [← co.continuousLinearEquivOfBilin_apply, hv, InnerProductSpace.toDual_symm_apply]
  refine ⟨P₁ v, P₂ v, hP v, fun φ hφ => ?_⟩
  obtain ⟨y, h1, h2⟩ := hrep _ _ hφ.isH10
  have h3 := hsol y
  rw [hB] at h3
  refine Eq.trans (integral_congr_ae ?_) (h3.trans ?_)
  · filter_upwards [h1, h2] with z a1 a2
    simp only [a1, a2]
  · change ⟪hf.toLp f, P₁ y⟫ - ⟪hg.toLp g, P₂ y⟫ = _
    have i : Integrable (fun x => f x * φ x) (volume.restrict V) :=
      hf.integrable_mul (hφ.memLp 2 _)
    refine Eq.trans ?_ (integral_sub i (integrable_inner hg (hφ.memLp_gradient 2 _))).symm
    refine congrArg₂ (· - ·) ?_ ?_
    · refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
      filter_upwards [hf.coeFn_toLp, h1] with z h1 h2
      simp only [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    · refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
      filter_upwards [hg.coeFn_toLp, h2] with z h1 h2
      simp only [h1, h2]

/-- Existence for a large mass, in any open set. -/
theorem exists_eqn (hαβ : α = 0 ∨ β = 0) (hα : |α| ≤ H) (hβ : |β| ≤ H) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (hΛ : 0 < Λ) (hH : 16 * H ^ 2 ≤ Λ)
    (hf : MemLp f 2 (volume.restrict V)) (hg : MemLp g 2 (volume.restrict V)) :
    ∃ u p, IsH10 V u p ∧ Eqn V α β b (fun _ => Λ) f g u p :=
  solve (H10Space.fst V) (H10Space.snd V) H10Space.isH10
    (fun _ _ h => ⟨H10Space.mk h, H10Space.coeFn_fst_mk h, H10Space.coeFn_snd_mk h⟩)
    H10Space.norm_sq hαβ hα hβ hb hb1 hΛ hH hf hg

end PlanarDrift.KilledAux
