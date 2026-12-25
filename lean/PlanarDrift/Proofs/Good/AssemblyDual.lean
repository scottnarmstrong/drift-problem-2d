module

public import PlanarDrift.Proofs.Bg.Basic.L2
public import PlanarDrift.Proofs.Bg.Dirichlet.Dirichlet
public import PlanarDrift.Proofs.Bg.Lipschitz.Hardy
public import PlanarDrift.Proofs.Good.AssemblyWeighted

/-! Section 8, two ingredients of the proof of Proposition 4.6: the solution of the dual problem
`-Δψ = φ` with its bounds near the boundary, §8.2, and the term with `ρ - 1`, §8.2. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

theorem lintegral_enorm_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm
    hf.aestronglyMeasurable).1 hf) (ae_of_all _ fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The dual solution and its bounds; `K` depends on `U` only. -/
theorem exists_dual_solution (hL : Bg.LipLayer.Stmt) (hH : Bg.LipH10Layer.Stmt) {U : Set Plane}
    (hU : IsLipschitzDomain U) (hU1 : U ⊆ openSquare 0 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ g₀ : Plane → ℝ, MemLp g₀ 2 (volume.restrict U) →
      ∃ (ψ : Plane → ℝ) (r : Plane → Plane), IsH10 U ψ r ∧
        (∀ φ, IsTest U φ → ∫ x in U, ⟪r x, ∇ φ x⟫ = ∫ x in U, g₀ x * φ x) ∧
        (∀ w s, IsH10 U w s → ∫ x in U, ⟪r x, s x⟫ = ∫ x in U, g₀ x * w x) ∧
        ∫ x in U, ‖r x‖ ^ 2 ≤ K * ∫ x in U, g₀ x ^ 2 ∧
        ∫ x in U, ψ x ^ 2 ≤ K * ∫ x in U, g₀ x ^ 2 ∧
        ∫⁻ x in U, ‖r x‖ₑ ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ≤
          ENNReal.ofReal (K * ∫ x in U, g₀ x ^ 2) ∧
        ∫⁻ x in U, ‖ψ x‖ₑ ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ≤
          ENNReal.ofReal (K * ∫ x in U, g₀ x ^ 2) := by
  have hUo := hU.isOpen
  obtain ⟨C₁, hL⟩ := hL U hU 0 le_rfl zero_lt_one
  obtain ⟨C₂, hH⟩ := hH U hU
  simp only [neg_zero, Real.rpow_zero, mul_one, zero_div, sub_zero, Real.rpow_one] at hL
  set A₁ := |C₁| + 1 with hA₁
  set A₂ := |C₂| + 1 with hA₂
  have hC₁ : C₁ ≤ A₁ := (le_abs_self _).trans (by linarith)
  have hC₂ : C₂ ≤ A₂ := (le_abs_self _).trans (by linarith)
  have h1 : 1 ≤ A₁ := by linarith [abs_nonneg C₁]
  have h2 : 1 ≤ A₂ := by linarith [abs_nonneg C₂]
  have h10 : 0 ≤ A₁ := zero_le_one.trans h1
  have h20 : 0 ≤ A₂ := zero_le_one.trans h2
  have h12 : 0 ≤ A₂ * A₁ := mul_nonneg h20 h10
  have hpos : 0 < 12 * (A₂ * A₁) :=
    mul_pos (by norm_num) (mul_pos (zero_lt_one.trans_le h2) (zero_lt_one.trans_le h1))
  refine ⟨12 * (A₂ * A₁), hpos, fun g₀ hg₀ => ?_⟩
  have hc : IsCoeff U (fun _ => 1) 0 := ⟨aestronglyMeasurable_const, aestronglyMeasurable_const,
    1, one_pos, ae_of_all _ fun x => by simp⟩
  obtain ⟨ψ, r, -, hψ, hs, -⟩ := Bg.Dirichlet.proof U (fun _ => 1) 0 0 hUo hU.isBounded hc le_rfl 0
    0 IsH1.zero 0 g₀ MemLp.zero hg₀
  have hf : ∀ s : Plane → Plane, flux (fun _ => 1) 0 s = s := fun s => by
    funext x
    simp [flux]
  replace hψ : IsH10 U ψ r := by simpa using hψ
  have hs1 : ∀ φ, IsTest U φ → ∫ x in U, ⟪r x, ∇ φ x⟫ = ∫ x in U, g₀ x * φ x := fun φ hφ => by
    simpa [hf] using hs φ hφ
  have hs2 : ∀ w s, IsH10 U w s → ∫ x in U, ⟪r x, s x⟫ = ∫ x in U, g₀ x * w x := fun w s hw => by
    simpa [hf] using Bg.WeakSolH10.proof U (fun _ => 1) 0 0 r _ hUo hc MemLp.zero
      (by simpa using hg₀) hψ.gradMemLp hs w s hw
  set A := ∫ x in U, g₀ x ^ 2 with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => by positivity
  have layer : ∀ t : ℝ, 0 < t → ∫ x in {x ∈ U | Metric.infDist x Uᶜ < t}, ‖r x‖ ^ 2 ≤
      A₁ * t * A := fun t ht =>
    (hL g₀ ψ r hg₀.aestronglyMeasurable
      ((memLp_two_iff_integrable_sq hg₀.aestronglyMeasurable).1 hg₀) hψ hs1 t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ ht.le) hA0)
  have hU' : ∀ t : ℝ, 1 ≤ t → {x ∈ U | Metric.infDist x Uᶜ < t} = U := fun t ht =>
    Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, (infDist_lt_one hU1 hx).trans_le ht⟩
  have hr2 : ∫ x in U, ‖r x‖ ^ 2 ≤ A₁ * A := by
    have := layer 1 one_pos
    rwa [hU' 1 le_rfl, mul_one] at this
  have layer' : ∀ t : ℝ, 0 < t → ∫ x in {x ∈ U | Metric.infDist x Uᶜ < t}, ψ x ^ 2 ≤
      A₂ * A₁ * t * A := by
    have key : ∀ t : ℝ, 0 < t → t ≤ 1 → ∫ x in {x ∈ U | Metric.infDist x Uᶜ < t}, ψ x ^ 2 ≤
        A₂ * A₁ * t * A := fun t ht ht1 => by
      have h3 : 0 ≤ ∫ x in U, ‖r x‖ ^ 2 := integral_nonneg fun x => by positivity
      calc _ ≤ C₂ * t ^ 2 * ∫ x in U, ‖r x‖ ^ 2 := hH ψ r hψ t ht
        _ ≤ A₂ * t * (A₁ * A) :=
            mul_le_mul (mul_le_mul hC₂ (pow_le_of_le_one ht.le ht1 two_ne_zero) (sq_nonneg t) h20)
              hr2 h3 (mul_nonneg h20 ht.le)
        _ = _ := by ring
    intro t ht
    rcases le_total t 1 with h | h
    · exact key t ht h
    · rw [hU' t h, ← hU' 1 le_rfl]
      exact (key 1 one_pos le_rfl).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h h12) hA0)
  have hψ2 : ∫ x in U, ψ x ^ 2 ≤ A₂ * A₁ * A := by
    have := layer' 1 one_pos
    rwa [hU' 1 le_rfl, mul_one] at this
  have hA12 : A₁ ≤ A₂ * A₁ := le_mul_of_one_le_left h10 h2
  -- the weighted integrals
  have weight : ∀ {E : Type} [NormedAddCommGroup E] (F : Plane → E) (B : ℝ), 0 ≤ B → B ≤ A₂ * A₁ →
      MemLp F 2 (volume.restrict U) → (∀ t : ℝ, 0 < t →
        ∫ x in {x ∈ U | Metric.infDist x Uᶜ < t}, ‖F x‖ ^ 2 ≤ B * t * A) →
      ∫⁻ x in U, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ≤
        ENNReal.ofReal (12 * (A₂ * A₁) * A) := by
    intro E _ F B hB hB' hF h
    refine (lintegral_weight_le hUo hU1 (hF.aestronglyMeasurable.enorm.pow_const 2)
      (K := ENNReal.ofReal (B * A)) fun t ht => ?_).trans ?_
    · rw [lintegral_enorm_sq (hF.mono_measure (Measure.restrict_mono (fun x hx => hx.1) le_rfl)),
        ← ENNReal.ofReal_mul ht.le]
      exact ENNReal.ofReal_le_ofReal ((h t ht).trans (le_of_eq (by ring)))
    · rw [show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (((mul_assoc _ _ _).symm).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB' (by norm_num)) hA0))
  have k1 : A₁ ≤ 12 * (A₂ * A₁) := by linarith only [hA12, h12]
  have k2 : A₂ * A₁ ≤ 12 * (A₂ * A₁) := by linarith only [h12]
  refine ⟨ψ, r, hψ, hs1, hs2, hr2.trans (mul_le_mul_of_nonneg_right k1 hA0),
    hψ2.trans (mul_le_mul_of_nonneg_right k2 hA0), weight r A₁ h10 hA12 hψ.gradMemLp layer,
    weight ψ (A₂ * A₁) h12 le_rfl hψ.memLp fun t ht => ?_⟩
  simpa using layer' t ht

/-- The term with `ρ - 1`, §8.2: it is at most `δ (‖f‖ ‖∇ψ‖ + ‖∇f‖ ‖ψ‖)` if `r²|𝐞| ≤ δ`. -/
theorem density_term_le {U : Set Plane} (hU : IsOpen U) {r δ : ℝ} {β e : Plane → Plane}
    {ρ k : Plane → ℝ} (h : IsLocalGauge U r β ρ k e) (he : ∀ x ∈ U, r ^ 2 * ‖e x‖ ≤ δ) (hr : 0 < r)
    {f ψ : Plane → ℝ} {q s : Plane → Plane} (hf : IsH1 U f q) (hψ : IsH10 U ψ s) :
    |∫ x in U, (ρ x - 1) * f x * ψ x| ≤
      δ * (√(∫ x in U, f x ^ 2) * √(∫ x in U, ‖s x‖ ^ 2) +
        √(∫ x in U, ‖q x‖ ^ 2) * √(∫ x in U, ψ x ^ 2)) := by
  have hm := hU.measurableSet
  have hem : AEStronglyMeasurable e (volume.restrict U) :=
    h.contDiffOn.continuousOn.aestronglyMeasurable hm
  have key : ∀ g : Plane → ℝ, MemLp g 2 (volume.restrict U) →
      MemLp (fun x => (r ^ 2 * g x) • e x) 2 (volume.restrict U) ∧
        √(∫ x in U, ‖(r ^ 2 * g x) • e x‖ ^ 2) ≤ δ * √(∫ x in U, g x ^ 2) := by
    intro g hg
    have hb : ∀ᵐ x ∂volume.restrict U, ‖(r ^ 2 * g x) • e x‖ ≤ δ * ‖g x‖ := by
      filter_upwards [ae_restrict_mem hm] with x hx
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (sq_nonneg r)]
      nlinarith [mul_le_mul_of_nonneg_right (he x hx) (norm_nonneg (g x))]
    have h1 : MemLp (fun x => (r ^ 2 * g x) • e x) 2 (volume.restrict U) :=
      hg.of_le_mul ((hg.aestronglyMeasurable.const_mul _).smul hem) hb
    refine ⟨h1, ?_⟩
    rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    have hδ : 0 ≤ δ := le_trans (by positivity) (he x₀ hx₀)
    rw [← Real.sqrt_sq hδ, ← Real.sqrt_mul (sq_nonneg δ), ← integral_const_mul]
    refine Real.sqrt_le_sqrt (integral_mono_ae ((memLp_two_iff_integrable_sq_norm
      h1.aestronglyMeasurable).1 h1) (((memLp_two_iff_integrable_sq
      hg.aestronglyMeasurable).1 hg).const_mul _) (hb.mono fun x hx => ?_))
    simp only
    rw [← sq_abs (g x), ← Real.norm_eq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  obtain ⟨k1, k2⟩ := key f hf.memLp
  obtain ⟨k3, k4⟩ := key ψ hψ.memLp
  have heb : ∀ᵐ x ∂volume.restrict U, ‖e x‖ ≤ δ / r ^ 2 := by
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact he x hx
  have m0 : MemLp (fun x => ⟪e x, q x⟫) 2 (volume.restrict U) :=
    hf.gradMemLp.of_le_mul (c := δ / r ^ 2)
      (hem.inner (𝕜 := ℝ) hf.gradMemLp.aestronglyMeasurable)
      (heb.mono fun x hx => (norm_inner_le_norm (e x) (q x)).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg (q x))))
  have m1 : MemLp (fun x => r ^ 2 * ⟪e x, q x⟫) 2 (volume.restrict U) := m0.const_mul (r ^ 2)
  obtain ⟨M, hM, hMb⟩ := h.isCoeff.bounds
  have m2 : MemLp (fun x => (ρ x - 1) * f x) 2 (volume.restrict U) := by
    refine ((h.isCoeff.memLp_mul hf.memLp).sub hf.memLp).ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have m3 : MemLp (fun x => (ρ x - 1) * f x + r ^ 2 * ⟪e x, q x⟫) 2 (volume.restrict U) := by
    have := m2.add m1
    rwa [Pi.add_def] at this
  have eqn := DirichletAux.eq_of_isTest (F := fun x => (r ^ 2 * f x) • e x) (g := 0) (q := 0)
    (h := fun x => (ρ x - 1) * f x + r ^ 2 * ⟪e x, q x⟫) k1 MemLp.zero m3 MemLp.zero (by
      intro φ hφ
      have h1 := h.integral_density_sub_one hU hf hφ
      have i1 := (integrable_mul_test m2 hφ)
      have i2 : Integrable (fun x => r ^ 2 * (φ x * ⟪e x, q x⟫ + f x * ⟪e x, ∇ φ x⟫))
          (volume.restrict U) := by
        refine ((integrable_inner_test k1 hφ).add (integrable_mul_test m1 hφ)).congr
          (ae_of_all _ fun x => ?_)
        simp only [Pi.add_apply, real_inner_smul_left]
        ring
      rw [← integral_const_mul] at h1
      have h2 : ∫ x in U, (⟪(r ^ 2 * f x) • e x, ∇ φ x⟫ +
          ((ρ x - 1) * f x + r ^ 2 * ⟪e x, q x⟫) * φ x) =
          (∫ x in U, (ρ x - 1) * f x * φ x) +
            ∫ x in U, r ^ 2 * (φ x * ⟪e x, q x⟫ + f x * ⟪e x, ∇ φ x⟫) := by
        rw [← integral_add i1 i2]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [real_inner_smul_left]
        ring
      rw [h2, h1]
      simp) hψ
  have i1 : Integrable (fun x => (ρ x - 1) * f x * ψ x) (volume.restrict U) :=
    m2.integrable_mul hψ.memLp
  have i2 := DirichletAux.integrable_inner k1 hψ.gradMemLp
  have i3 := DirichletAux.integrable_inner hf.gradMemLp k3
  have e1 : ∫ x in U, (ρ x - 1) * f x * ψ x = -((∫ x in U, ⟪(r ^ 2 * f x) • e x, s x⟫) +
      ∫ x in U, ⟪q x, (r ^ 2 * ψ x) • e x⟫) := by
    have i4 := i2.add i3
    simp only [Pi.add_def] at i4
    have e2 : ∫ x in U, (⟪(r ^ 2 * f x) • e x, s x⟫ +
        ((ρ x - 1) * f x + r ^ 2 * ⟪e x, q x⟫) * ψ x) =
        (∫ x in U, (ρ x - 1) * f x * ψ x) + ((∫ x in U, ⟪(r ^ 2 * f x) • e x, s x⟫) +
          ∫ x in U, ⟪q x, (r ^ 2 * ψ x) • e x⟫) := by
      rw [← integral_add i2 i3, ← integral_add i1 i4]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [real_inner_smul_right, real_inner_comm (e x) (q x)]
      ring
    rw [e2] at eqn
    simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero, integral_zero] at eqn
    linarith
  have b1 := Lip.abs_integral_inner_le k1 hψ.gradMemLp
  have b2 := Lip.abs_integral_inner_le hf.gradMemLp k3
  rw [e1, abs_neg]
  refine (abs_add_le _ _).trans ?_
  have c1 := mul_le_mul_of_nonneg_right k2 (Real.sqrt_nonneg (∫ x in U, ‖s x‖ ^ 2))
  have c2 := mul_le_mul_of_nonneg_left k4 (Real.sqrt_nonneg (∫ x in U, ‖q x‖ ^ 2))
  linarith only [b1, b2, c1, c2]

end PlanarDrift
