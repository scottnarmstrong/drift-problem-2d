module

public import PlanarDrift.Proofs.Bg.FracNorms.Interior
public import PlanarDrift.Proofs.Bg.Lipschitz.Layer
public import PlanarDrift.Proofs.Good.AssemblyDual
public import PlanarDrift.Proofs.Good.AssemblyPairing
public import PlanarDrift.Statements.Elliptic.Norms

/-! Section 8, assembly of Proposition 4.6 in a gauged square, §8.2, in the norm of
`L²` (difference V5): `σ ∫ φ² = -∫ (𝐚∇u - σ∇u)·∇ψ - ∫ (𝐞·∇u) ψ + ∫ (ρ-1) f ψ` for `φ = u - ū` and
the dual solution `ψ`; the first two terms are sums over Whitney squares. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### The norms in one Whitney square -/

/-- The residual of a gauged square of side one is at most `δ/(1+r²)`. -/
theorem IsGaugedSquare.residual_unit {η : ℝ} {b e : Plane → Plane} {ρ k : Plane → ℝ} {σ r δ : ℝ}
    (h : IsGaugedSquare η b ρ k e σ r δ 0 1) :
    holderNorm (1 / 8) 0 1 e ≤ ENNReal.ofReal δ ∧ ∀ x ∈ openSquare 0 1, r ^ 2 * ‖e x‖ ≤ δ := by
  have h1 := h.residual
  simp only [div_one, mul_one] at h1
  have h2 : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have hδ := h.delta_pos
  constructor
  · refine le_trans ?_ h1
    refine le_mul_of_one_le_left' ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [sq_nonneg r])
  · intro x hx
    have h3 : ENNReal.ofReal ((1 + r ^ 2) * ‖e x‖) ≤ ENNReal.ofReal δ := by
      refine le_trans ?_ h1
      rw [ENNReal.ofReal_mul h2.le, ofReal_norm]
      gcongr
      exact (le_biSup (fun x => ‖e x‖ₑ) hx).trans le_self_add
    rw [ENNReal.ofReal_le_ofReal_iff hδ.le] at h3
    linarith only [h3, norm_nonneg (e x)]

/-- The product of a function with the residual, in the norm of order `1/10`. -/
theorem posNorm_smul_residual_le (hT : TK.Product.Stmt) (hF : TK.FunToPos.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Plane → Plane) (δ : ℝ) (y : Plane) (ℓ : ℝ) (ψ : Plane → ℝ)
      (s : Plane → Plane), 0 < ℓ → 0 < δ → holderNorm (1 / 8) y ℓ e ≤ ENNReal.ofReal δ →
      IsH1 (openSquare y ℓ) ψ s →
      ENNReal.ofReal ℓ * posNorm (1 / 10) y ℓ (fun x => ψ x • e x) ≤ ENNReal.ofReal (C * δ) *
        ((∫⁻ x in openSquare y ℓ, ‖ψ x‖ₑ ^ 2) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal ℓ * (∫⁻ x in openSquare y ℓ, ‖s x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hT⟩ := hT (1 / 10) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨C₂, hC₂, hF⟩ := hF (1 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨C₁ * C₂, by positivity, fun e δ y ℓ ψ s hℓ hδ he hψ => ?_⟩
  set A : Plane → ℝ →L[ℝ] Plane := fun x => ContinuousLinearMap.toSpanSingleton ℝ (e x) with hA
  have hA1 : holderNorm (1 / 8) y ℓ A = holderNorm (1 / 8) y ℓ e := by
    have h1 : ∀ x, ‖A x‖ₑ = ‖e x‖ₑ := fun x => by
      rw [← ofReal_norm, ← ofReal_norm, hA, ContinuousLinearMap.norm_toSpanSingleton]
    have h2 : ∀ x x', ‖A x - A x'‖ₑ = ‖e x - e x'‖ₑ := fun x x' => by
      have : A x - A x' = ContinuousLinearMap.toSpanSingleton ℝ (e x - e x') := by
        ext
        simp [hA]
      rw [this, ← ofReal_norm, ← ofReal_norm, ContinuousLinearMap.norm_toSpanSingleton]
    simp only [holderNorm, h1, h2]
  have h1 := (hT ℝ Plane y ℓ δ hℓ A (hA1.le.trans he) ψ).1
  have h2 := (hF y ℓ hℓ ψ s hψ).2.2
  simp only [hA, ContinuousLinearMap.toSpanSingleton_apply] at h1
  calc ENNReal.ofReal ℓ * posNorm (1 / 10) y ℓ (fun x => ψ x • e x)
      ≤ ENNReal.ofReal ℓ * (ENNReal.ofReal (C₁ * δ) *
        (ENNReal.ofReal C₂ * (avgNorm 2 y ℓ ψ + ENNReal.ofReal ℓ * avgNorm 2 y ℓ s))) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = ENNReal.ofReal (C₁ * C₂ * δ) * (ENNReal.ofReal ℓ * avgNorm 2 y ℓ ψ +
        ENNReal.ofReal ℓ * (ENNReal.ofReal ℓ * avgNorm 2 y ℓ s)) := by
        rw [show C₁ * C₂ * δ = C₁ * δ * C₂ by ring, ENNReal.ofReal_mul (by positivity : 0 ≤ C₁ * δ)]
        ring
    _ ≤ _ := by
        gcongr
        · exact side_mul_avgNorm_le hℓ le_rfl hψ.memLp.aestronglyMeasurable
        · exact side_mul_avgNorm_le hℓ le_rfl hψ.gradMemLp.aestronglyMeasurable

/-! ### The unit square -/

/-- The data of Proposition 4.6: `∫ f²` and `∫ |∇f|²` are at most `D²`. -/
theorem data_le {U : Set Plane} {f h : Plane → ℝ} {p ph : Plane → Plane} {H : Fin 2 → Plane → Plane}
    (hf : IsH1 U f p) (hh : IsH2 U h ph H) : ∃ D : ℝ, 0 ≤ D ∧
      ENNReal.ofReal D = h1Norm U f p + h2Norm U h ph H ∧ ∫ x in U, f x ^ 2 ≤ D ^ 2 ∧
      ∫ x in U, ‖p x‖ ^ 2 ≤ D ^ 2 := by
  have hfin : h1Norm U f p + h2Norm U h ph H ≠ ∞ := by
    simp only [h1Norm, h2Norm, Fin.sum_univ_two, ne_eq, ENNReal.add_eq_top, not_or]
    exact ⟨⟨hf.memLp.ne, hf.gradMemLp.ne⟩, ⟨hh.isH1.memLp.ne, hh.isH1.gradMemLp.ne⟩,
      (hh.grad 0).gradMemLp.ne, (hh.grad 1).gradMemLp.ne⟩
  refine ⟨(h1Norm U f p + h2Norm U h ph H).toReal, ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hfin, ?_, ?_⟩
  · have h1 : eLpNorm f 2 (volume.restrict U) ≤ h1Norm U f p + h2Norm U h ph H :=
      le_self_add.trans le_self_add
    rw [← ENNReal.ofReal_toReal hfin, eLpNorm_two_eq_ofReal_sqrt hf.memLp,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
    simpa using (Real.sqrt_le_left ENNReal.toReal_nonneg).1 h1
  · have h1 : eLpNorm p 2 (volume.restrict U) ≤ h1Norm U f p + h2Norm U h ph H :=
      le_add_self.trans le_self_add
    rw [← ENNReal.ofReal_toReal hfin, eLpNorm_two_eq_ofReal_sqrt hf.gradMemLp,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
    exact (Real.sqrt_le_left ENNReal.toReal_nonneg).1 h1

/-- The identity for `σ ∫ φ²`, `φ = u - v`, with the dual solution `ψ`. -/
theorem dirichlet_identity {U : Set Plane} (hU : IsOpen U) {ρ k f ψ g₀ : Plane → ℝ}
    {e pu pv s : Plane → Plane} {σ : ℝ} (hσ : 0 < σ) (hc : IsCoeff U ρ k)
    (he : MemLp e ∞ (volume.restrict U)) (hf : MemLp f 2 (volume.restrict U))
    (hpu : MemLp pu 2 (volume.restrict U)) (hpv : MemLp pv 2 (volume.restrict U))
    (hu : IsGaugedSol U ρ k e 0 (fun x => ρ x * f x) pu)
    (hv : IsWeakSol U (fun _ => σ) 0 0 f pv) (hψ : IsH10 U ψ s)
    (hd : ∫ x in U, ⟪s x, pu x - pv x⟫ = ∫ x in U, g₀ x * g₀ x) :
    σ * ∫ x in U, g₀ x ^ 2 = -(∫ x in U, ⟪flux ρ k pu x - σ • pu x, s x⟫) -
      (∫ x in U, ⟪pu x, ψ x • e x⟫) + ∫ x in U, (ρ x - 1) * f x * ψ x := by
  have hσc : IsCoeff U (fun _ => σ) 0 := ⟨aestronglyMeasurable_const, aestronglyMeasurable_const,
    max σ σ⁻¹, lt_max_of_lt_left hσ, ae_of_all _ fun x =>
      ⟨inv_le_of_inv_le₀ hσ (le_max_right _ _), le_max_left _ _, by simp [hσ.le]⟩⟩
  have m1 : MemLp (fun x => ⟪e x, pu x⟫) 2 (volume.restrict U) := by
    have h1 : MemLp (fun x => ‖e x‖) ∞ (volume.restrict U) := he.norm
    exact (MemLp.fun_mul (r := 2) h1 hpu.norm).mono' (he.aestronglyMeasurable.inner
      hpu.aestronglyMeasurable) (ae_of_all _ fun x => norm_inner_le_norm _ _)
  have m2 := hc.memLp_mul hf
  have e1 := Bg.WeakSolH10.proof U ρ k 0 pu _ hU hc MemLp.zero (m2.sub m1) hpu hu ψ s hψ
  have e2 := Bg.WeakSolH10.proof U (fun _ => σ) 0 0 pv f hU hσc MemLp.zero hf hpv hv ψ s hψ
  simp only [Pi.zero_apply, Pi.sub_apply, inner_zero_left, sub_zero] at e1 e2
  have i1 := DirichletAux.integrable_inner (hc.memLp_flux hpu) hψ.gradMemLp
  have i2 := DirichletAux.integrable_inner hpu hψ.gradMemLp
  have i3 := DirichletAux.integrable_inner hpv hψ.gradMemLp
  have i4 : Integrable (fun x => ρ x * f x * ψ x) (volume.restrict U) := m2.integrable_mul hψ.memLp
  have i5 : Integrable (fun x => ⟪e x, pu x⟫ * ψ x) (volume.restrict U) :=
    m1.integrable_mul hψ.memLp
  have i6 : Integrable (fun x => f x * ψ x) (volume.restrict U) := hf.integrable_mul hψ.memLp
  have a1 : ∫ x in U, ⟪flux ρ k pu x - σ • pu x, s x⟫ =
      (∫ x in U, ⟪flux ρ k pu x, s x⟫) - σ * ∫ x in U, ⟪pu x, s x⟫ := by
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul σ)]
    simp only [inner_sub_left, real_inner_smul_left]
  have a2 : ∫ x in U, ⟪pu x, ψ x • e x⟫ = ∫ x in U, ⟪e x, pu x⟫ * ψ x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [real_inner_smul_right, real_inner_comm (e x) (pu x)]
    ring
  have a3 : ∫ x in U, (ρ x - 1) * f x * ψ x =
      (∫ x in U, ρ x * f x * ψ x) - ∫ x in U, f x * ψ x := by
    rw [← integral_sub i4 i6]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    ring
  have a4 : ∫ x in U, (ρ x * f x - ⟪e x, pu x⟫) * ψ x =
      (∫ x in U, ρ x * f x * ψ x) - ∫ x in U, ⟪e x, pu x⟫ * ψ x := by
    rw [← integral_sub i4 i5]
    simp only [sub_mul]
  have a5 : ∫ x in U, ⟪flux (fun _ => σ) 0 pv x, s x⟫ = σ * ∫ x in U, ⟪pv x, s x⟫ := by
    rw [← integral_const_mul]
    simp [flux, real_inner_smul_left]
  have a6 : ∫ x in U, ⟪s x, pu x - pv x⟫ =
      (∫ x in U, ⟪pu x, s x⟫) - ∫ x in U, ⟪pv x, s x⟫ := by
    rw [← integral_sub i2 i3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [inner_sub_right, real_inner_comm (s x)]
  have a7 : ∫ x in U, g₀ x ^ 2 = ∫ x in U, g₀ x * g₀ x := by simp only [sq]
  rw [a7, ← hd, a6, a1, a2, a3, e1, a4]
  rw [a5] at e2
  linear_combination -e2

/-- The sum of the three terms: `σ a² ≤ C δ D a` for `a² = ∫ φ²`. -/
theorem dirichlet_sum {CP CW CI CT CE K A D δ σ X₁ X₂ X₃ F P S Ψ : ℝ} (hCP : 0 ≤ CP) (hCW : 0 ≤ CW)
    (hCI : 0 ≤ CI) (hCT : 0 ≤ CT) (hK : 0 ≤ K) (hA0 : 0 ≤ A) (hD0 : 0 ≤ D) (hδ0 : 0 ≤ δ)
    (hσ : 1 / 2 ≤ σ) (hid : σ * A = -X₁ - X₂ + X₃)
    (T1 : |X₁| ≤ CP * (3 * (CW * δ) * √((CE ^ 2 + 2) * D ^ 2)) * (2 * CI * √(2 * (K * A + A))))
    (T2 : |X₂| ≤ CP * (3 * CW * √((CE ^ 2 + 2) * D ^ 2)) *
      (2 * (CT * δ) * √(2 * (K * A + K * A))))
    (T3 : |X₃| ≤ δ * (√F * √S + √P * √Ψ)) (hF : F ≤ D ^ 2) (hP : P ≤ D ^ 2) (hS : S ≤ K * A)
    (hΨ : Ψ ≤ K * A) :
    √A ≤ 2 * (CP * (3 * CW * √(CE ^ 2 + 2)) * (2 * CI * √(2 * (K + 1))) +
      CP * (3 * CW * √(CE ^ 2 + 2)) * (2 * CT * √(2 * (K + K))) + 2 * √K) * δ * D := by
  set s₀ := √(CE ^ 2 + 2) with hs₀
  set k₁ := √(2 * (K + 1)) with hk₁
  set k₂ := √(2 * (K + K)) with hk₂
  set C₀ := CP * (3 * CW * s₀) * (2 * CI * k₁) + CP * (3 * CW * s₀) * (2 * CT * k₂) + 2 * √K
    with hC₀
  have hW0 : 0 ≤ CP * (3 * CW * s₀) :=
    mul_nonneg hCP (mul_nonneg (mul_nonneg zero_le_three hCW) (Real.sqrt_nonneg _))
  have hC₀0 : 0 ≤ C₀ := add_nonneg (add_nonneg
    (mul_nonneg hW0 (mul_nonneg (mul_nonneg zero_le_two hCI) (Real.sqrt_nonneg _)))
    (mul_nonneg hW0 (mul_nonneg (mul_nonneg zero_le_two hCT) (Real.sqrt_nonneg _))))
    (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  set a := √A with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have haa : a ^ 2 = A := Real.sq_sqrt hA0
  have hsq : √((CE ^ 2 + 2) * D ^ 2) = s₀ * D := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hD0]
  have r1 : √(2 * (K * A + A)) = k₁ * a := by
    rw [show 2 * (K * A + A) = 2 * (K + 1) * A by ring, Real.sqrt_mul (by positivity)]
  have r2 : √(2 * (K * A + K * A)) = k₂ * a := by
    rw [show 2 * (K * A + K * A) = 2 * (K + K) * A by ring, Real.sqrt_mul (by positivity)]
  have r3 : √(K * A) = √K * a := Real.sqrt_mul hK _
  have b1 : √F ≤ D := Real.sqrt_le_iff.2 ⟨hD0, hF⟩
  have b2 : √P ≤ D := Real.sqrt_le_iff.2 ⟨hD0, hP⟩
  have b3 : √S ≤ √K * a := r3 ▸ Real.sqrt_le_sqrt hS
  have b4 : √Ψ ≤ √K * a := r3 ▸ Real.sqrt_le_sqrt hΨ
  rw [hsq, r1] at T1
  rw [hsq, r2] at T2
  have T3' : |X₃| ≤ 2 * √K * δ * D * a := by
    refine T3.trans ?_
    calc _ ≤ δ * (D * (√K * a) + D * (√K * a)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul b1 b3 (Real.sqrt_nonneg _) hD0)
            (mul_le_mul b2 b4 (Real.sqrt_nonneg _) hD0)) hδ0
      _ = _ := by ring
  have hsum : σ * A ≤ C₀ * δ * D * a := by
    rw [hid]
    have h1 := neg_abs_le X₁
    have h2 := neg_abs_le X₂
    have h3 := le_abs_self X₃
    have h4 : C₀ * δ * D * a = CP * (3 * (CW * δ) * (s₀ * D)) * (2 * CI * (k₁ * a)) +
        CP * (3 * CW * (s₀ * D)) * (2 * (CT * δ) * (k₂ * a)) + 2 * √K * δ * D * a := by
      rw [hC₀]
      ring
    linarith
  have h1 : 1 / 2 * a ^ 2 ≤ C₀ * δ * D * a := by
    rw [haa]
    exact (mul_le_mul_of_nonneg_right hσ hA0).trans hsum
  rcases ha0.eq_or_lt with h2 | h2
  · rw [← h2]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC₀0) hδ0) hD0
  · have h3 : a * a ≤ 2 * C₀ * δ * D * a := by linarith only [h1]
    exact le_of_mul_le_mul_right h3 h2

/-- The proposition in the unit square, for the equation after multiplication by the density. -/
theorem dirichlet_unit (hW : Good.WhitneyLocal.Stmt) (hP : Good.WhitneyPairing.Stmt)
    (hEn : Good.DirichletEnergy.Stmt) (hT : TK.Product.Stmt) (hF : TK.FunToPos.Stmt)
    {U : Set Plane} (hU : IsLipschitzDomain U) (hU1 : U ⊆ openSquare 0 1) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ)
      (e : Plane → Plane) (σ r δ : ℝ), IsGaugedSquare η b ρ k e σ r δ 0 1 → δ ≤ δ₀ →
      ∀ (f h u v : Plane → ℝ) (p ph pu pw pv pz : Plane → Plane) (H : Fin 2 → Plane → Plane),
      IsH1 U f p → IsH2 U h ph H → IsH1 U u pu → IsH10 U (fun x => u x - h x) pw →
      IsGaugedSol U ρ k e 0 (fun x => ρ x * f x) pu →
      IsH1 U v pv → IsH10 U (fun x => v x - h x) pz → IsWeakSol U (fun _ => σ) 0 0 f pv →
      eLpNorm (fun x => u x - v x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (C * δ) * (h1Norm U f p + h2Norm U h ph H) := by
  have hUo := hU.isOpen
  obtain ⟨δ₁, CW, hδ₁, hCW, hW⟩ := hW
  obtain ⟨CP, hCP, hP⟩ := whitney_pairing_le hP
  obtain ⟨δ₂, CE, hδ₂, hCE, hEn⟩ := hEn U hU hU1
  obtain ⟨CT, hCT, hT⟩ := posNorm_smul_residual_le hT hF
  obtain ⟨CI', hI⟩ := Bg.InteriorHalf.proof (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨K, hK, hK'⟩ := exists_dual_solution Bg.LipLayer.proof Bg.LipH10Layer.proof hU hU1
  refine ⟨min δ₁ δ₂, 2 * (CP * (3 * CW * √(CE ^ 2 + 2)) * (2 * |CI'| * √(2 * (K + 1))) +
    CP * (3 * CW * √(CE ^ 2 + 2)) * (2 * CT * √(2 * (K + K))) + 2 * √K), lt_min hδ₁ hδ₂,
    by positivity, ?_⟩
  intro η b ρ k e σ r δ hg hδ f h u v p ph pu pw pv pz H hf hh hu huh hus hv hvh hvs
  have hδ0 := hg.delta_pos
  obtain ⟨D, hD0, hD, hfD, hpD⟩ := data_le hf hh
  have hgU := hg.gauge.mono hUo hU1
  have hcU := hgU.isCoeff
  have heU : MemLp e ∞ (volume.restrict U) :=
    hg.memLp_residual.mono_measure (Measure.restrict_mono hU1 le_rfl)
  obtain ⟨heh, her⟩ := hg.residual_unit
  have hρ0 : ∀ x ∈ U, 0 < ρ x := fun x hx => hgU.pos hUo hx
  -- the difference and the dual solution
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Plane → ℝ, g₀ = fun x => u x - v x := ⟨_, rfl⟩
  have hg₀H : IsH10 U g₀ (fun x => pu x - pv x) := by
    have h1 : IsH10 U g₀ (pw - pz) := (huh.sub hvh).congr_ae
      (ae_of_all _ fun x => by simp [hg₀]) Filter.EventuallyEq.rfl
    exact h1.congr_ae Filter.EventuallyEq.rfl
      (h1.toIsH1.grad_unique hUo (by rw [hg₀]; exact hu.sub hv))
  obtain ⟨ψ, s, hψ, hs1, hs2, hsK, hψK, hsw, hψw⟩ := hK' g₀ hg₀H.memLp
  set A := ∫ x in U, g₀ x ^ 2 with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => by positivity
  have hid := dirichlet_identity (g₀ := g₀) hUo (by linarith [hg.sigma_mem.1]) hcU heU hf.memLp
    hu.gradMemLp hv.gradMemLp hus hvs hψ (hs2 _ _ hg₀H)
  -- the density of the data
  let g : Plane → ℝ := fun x => ρ x * ‖pu x‖ ^ 2 + f x ^ 2 + ‖p x‖ ^ 2
  have i1 : IntegrableOn (fun x => ρ x * ‖pu x‖ ^ 2) U := by
    refine (DirichletAux.integrable_inner (hcU.memLp_flux hu.gradMemLp) hu.gradMemLp).congr
      (ae_of_all _ fun x => ?_)
    simp only [DirichletAux.inner_flux_self]
  have i2 : IntegrableOn (fun x => f x ^ 2) U :=
    (memLp_two_iff_integrable_sq hf.memLp.aestronglyMeasurable).1 hf.memLp
  have i3 : IntegrableOn (fun x => ‖p x‖ ^ 2) U :=
    (memLp_two_iff_integrable_sq_norm hf.gradMemLp.aestronglyMeasurable).1 hf.gradMemLp
  have hgi : ∀ W ⊆ U, IntegrableOn g W ∧ ∫ x in W, g x =
      (∫ x in W, ρ x * ‖pu x‖ ^ 2) + (∫ x in W, f x ^ 2) + ∫ x in W, ‖p x‖ ^ 2 := by
    intro W hWU
    have j1 := i1.mono_set hWU
    have j2 := i2.mono_set hWU
    have j3 := i3.mono_set hWU
    have j4 : IntegrableOn (fun x => ρ x * ‖pu x‖ ^ 2 + f x ^ 2) W := j1.add j2
    exact ⟨j4.add j3, by rw [integral_add j4 j3, integral_add j1 j2]⟩
  have hg0 : ∀ x ∈ U, 0 ≤ g x := fun x hx =>
    add_nonneg (add_nonneg (mul_nonneg (hρ0 x hx).le (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  have hen : ∫ x in U, ρ x * ‖pu x‖ ^ 2 ≤ (CE * D) ^ 2 := by
    have h1 := hEn η b ρ k e σ r δ hg (hδ.trans (min_le_right _ _)) f h u p ph pu pw H hf hh hu huh
      hus
    rw [← hD, ← ENNReal.ofReal_mul hCE.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact (Real.sqrt_le_left (by positivity)).1 h1
  have hIg : ∫ x in U, g x ≤ (CE ^ 2 + 2) * D ^ 2 := by
    rw [(hgi U subset_rfl).2]
    linarith only [hen, hfD, hpD]
  -- the two fields in one Whitney square
  have whit : ∀ (y : Plane) (ℓ : ℝ), 0 < ℓ → openSquare y (4 * ℓ) ⊆ U →
      ENNReal.ofReal ℓ * negNorm (1 / 10) y ℓ (fun x => flux ρ k pu x - σ • pu x) ≤
          ENNReal.ofReal (CW * δ * ℓ ^ (-(1 / 48) : ℝ) * (3 * √(∫ x in openSquare y ℓ, g x))) ∧
        ENNReal.ofReal ℓ * negNorm (1 / 10) y ℓ pu ≤
          ENNReal.ofReal (CW * ℓ ^ (-(1 / 48) : ℝ) * (3 * √(∫ x in openSquare y ℓ, g x))) := by
    intro y ℓ hℓ hsub
    have hWU : openSquare y ℓ ⊆ U := (openSquare_mono y (by linarith)).trans hsub
    have hWo := Spaces.isOpen_openSquare y ℓ
    obtain ⟨h1, h2⟩ := hW η b ρ k e σ r δ hg (hδ.trans (min_le_left _ _)) y ℓ hℓ (hWU.trans hU1) u f
      pu p _ (IsH1.mono hWo hWU hu) (IsH1.mono hWo hWU hf)
      (IsWeakSol.mono hUo.measurableSet hWU hus) rfl
    have hM : energyNorm (openSquare y ℓ) ρ pu + √(∫ x in openSquare y ℓ, f x ^ 2) +
        ℓ * √(∫ x in openSquare y ℓ, ‖p x‖ ^ 2) ≤ 3 * √(∫ x in openSquare y ℓ, g x) := by
      rw [(hgi _ hWU).2]
      exact sqrt_sum_le (setIntegral_nonneg hWo.measurableSet fun x hx =>
          mul_nonneg (hρ0 x (hWU hx)).le (sq_nonneg _)) (integral_nonneg fun x => sq_nonneg _)
        (integral_nonneg fun x => sq_nonneg _) (side_le_one hU1 hℓ hsub)
    have hℓ' := Real.rpow_nonneg hℓ.le (-(1 / 48))
    refine ⟨h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hM (mul_nonneg (mul_nonneg hCW.le hδ0.le) hℓ'))), ?_⟩
    exact (mul_le_mul_right le_self_add _).trans (h2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hM (mul_nonneg hCW.le hℓ'))))
  -- the first term
  have hdist : ∀ (y : Plane) (ℓ : ℝ), 0 < ℓ → openSquare y (4 * ℓ) ⊆ U →
      openSquare y (2 * ℓ) ⊆ U := fun y ℓ hℓ h => (openSquare_mono y (by linarith)).trans h
  have hg₀w : ∫⁻ x in U, ‖g₀ x‖ₑ ^ 2 ≤ ENNReal.ofReal A := by
    rw [lintegral_enorm_sq hg₀H.memLp]
    simp [hA]
  have hsw' : ∫⁻ x in U, ‖s x‖ₑ ^ 2 ≤ ENNReal.ofReal (K * A) := by
    rw [lintegral_enorm_sq hψ.gradMemLp]
    exact ENNReal.ofReal_le_ofReal hsK
  have T1 := hP U hUo hU1 (fun x => flux ρ k pu x - σ • pu x) s g (fun x => ‖s x‖ₑ)
    (fun x => ‖g₀ x‖ₑ) (CW * δ) |CI'| _ (K * A) A
    ((hcU.memLp_flux hu.gradMemLp).sub (hu.gradMemLp.const_smul σ)) hψ.gradMemLp
    (hgi U subset_rfl).1 hg0 hψ.gradMemLp.aestronglyMeasurable.enorm
    hg₀H.memLp.aestronglyMeasurable.enorm (mul_nonneg hCW.le hδ0.le) (abs_nonneg _)
    (mul_nonneg hK.le hA0) hA0 hIg hsw
    hg₀w (fun y ℓ hℓ h => (whit y ℓ hℓ h).1) (by
      intro y ℓ hℓ hsub
      have h2U := hdist y ℓ hℓ hsub
      have h2o := Spaces.isOpen_openSquare y (2 * ℓ)
      have hψ2 := IsH1.mono h2o h2U hψ.toIsH1
      have hg2 := IsH1.mono h2o h2U hg₀H.toIsH1
      have h1 := hI y ℓ g₀ ψ s hℓ hg2.memLp hψ2 fun φ hφ => by
        rw [setIntegral_test_mono hUo.measurableSet h2U hφ fun x _ h1 => by simp [h1],
          setIntegral_test_mono hUo.measurableSet h2U hφ fun x h0 _ => by simp [h0]]
        exact hs1 φ (IsTest.mono hφ h2U)
      refine (mul_le_mul_right (h1.trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (le_abs_self _)) _)) _).trans ?_
      rw [mul_left_comm, mul_add (ENNReal.ofReal ℓ)]
      have h2ℓ : ℓ ≤ 2 * ℓ := by linarith only [hℓ]
      exact mul_le_mul_right (add_le_add
        (side_mul_avgNorm_le hℓ h2ℓ hψ2.gradMemLp.aestronglyMeasurable)
        (mul_le_mul_right (side_mul_avgNorm_le hℓ h2ℓ hg2.memLp.aestronglyMeasurable) _)) _)
  -- the second term
  have T2 := hP U hUo hU1 pu (fun x => ψ x • e x) g (fun x => ‖ψ x‖ₑ)
    (fun x => ‖s x‖ₑ) CW (CT * δ) _ (K * A) (K * A) hu.gradMemLp
    (memLp_smul_residual heU hψ.memLp) (hgi U subset_rfl).1 hg0
    hψ.memLp.aestronglyMeasurable.enorm hψ.gradMemLp.aestronglyMeasurable.enorm hCW.le
    (mul_nonneg hCT.le hδ0.le) (mul_nonneg hK.le hA0) (mul_nonneg hK.le hA0) hIg hψw hsw'
    (fun y ℓ hℓ h => (whit y ℓ hℓ h).2) (by
      intro y ℓ hℓ hsub
      have hWU : openSquare y ℓ ⊆ U := (openSquare_mono y (by linarith)).trans hsub
      have h12 : openSquare y ℓ ⊆ openSquare y (2 * ℓ) := openSquare_mono y (by linarith)
      refine (hT e δ y ℓ ψ s hℓ hδ0 ((holderNorm_mono (by norm_num) hℓ.le
        (side_le_one hU1 hℓ hsub) (hWU.trans hU1) e).trans heh)
        (IsH1.mono (Spaces.isOpen_openSquare y ℓ) hWU hψ.toIsH1)).trans ?_
      have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
      exact mul_le_mul_right (add_le_add
        (ENNReal.rpow_le_rpow (lintegral_mono_set h12) hhalf)
        (mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono_set h12) hhalf) _)) _)
  -- the third term
  have T3 := density_term_le hUo hgU (fun x hx => her x (hU1 hx)) hg.length_pos hf hψ
  have hfin := dirichlet_sum hCP.le hCW.le (abs_nonneg CI') hCT.le hK.le hA0 hD0 hδ0.le
    hg.sigma_mem.1 hid T1 T2 T3 hfD hpD hsK hψK
  rw [← hg₀, eLpNorm_two_eq_ofReal_sqrt hg₀H.memLp, ← hD, ← ENNReal.ofReal_mul' hD0]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa [hA] using hfin

/-! ### The change of units -/

/-- Proposition 4.6 in a gauged square. -/
theorem Good.DirichletGauged.proof_of (hDi : Good.Dilate.Stmt) (hG : Good.GaugePrimal.Stmt)
    (hW : Good.WhitneyLocal.Stmt) (hP : Good.WhitneyPairing.Stmt) (hEn : Good.DirichletEnergy.Stmt)
    (hT : TK.Product.Stmt) (hF : TK.FunToPos.Stmt) : Good.DirichletGauged.Stmt := by
  intro U hU hU1
  obtain ⟨δ₀, C, hδ₀, hC, H⟩ := dirichlet_unit hW hP hEn hT hF hU hU1
  refine ⟨δ₀, C, hδ₀, hC, fun η b ρ k e σ r δ z l hg hδ f h u v p ph HH hf hh hu hv => ?_⟩
  have hl := hg.side_pos
  have hUo := hU.isOpen
  have hg' := hDi η b ρ k e σ r δ z l z l hl hg
  rw [sub_self, smul_zero, div_self hl.ne'] at hg'
  obtain ⟨pu, pw, hu1, hu2, hu3⟩ := hu
  obtain ⟨pv, pz, hv1, hv2, hv3⟩ := hv
  refine H _ _ _ _ _ σ _ δ hg' hδ f h u v p ph pu pw pv pz HH hf hh hu1 hu2 ?_ hv1 hv2 ?_
  · refine (hG U (l * η) (rescale z l b) _ _ _ (r / l) hUo hg'.measurable hg'.norm_le hg'.length_pos
      (hg'.gauge.mono hUo hU1) u f pu (fun y t ht => IsH1.mono (Spaces.isOpen_openSquare y t)
        (subset_closure.trans ht) hu1) hf.memLp).1 fun φ hφ => ?_
    have hm : AEStronglyMeasurable (rescale z l b) (volume.restrict U) :=
      hg'.measurable.aestronglyMeasurable
    have m0 : MemLp (fun x => ⟪rescale z l b x, pu x⟫) 2 (volume.restrict U) :=
      hu1.gradMemLp.of_le (hm.inner hu1.gradMemLp.aestronglyMeasurable)
        (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hg'.norm_le x)))
    have m1 : MemLp (fun x => l * η * ⟪rescale z l b x, pu x⟫) 2 (volume.restrict U) :=
      m0.const_mul _
    have e1 := hu3 φ hφ
    rw [one_mul, ← integral_add (integrable_inner_test hu1.gradMemLp hφ) ?_] at e1
    · rw [← e1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [rescale, real_inner_smul_left, zero_mul, add_zero, mul_comm η l]
    · refine (integrable_mul_test m1 hφ).congr (ae_of_all _ fun x => ?_)
      simp only [rescale, real_inner_smul_left, mul_comm η l]
  · intro φ hφ
    have e1 := hv3 φ hφ
    simp only [Pi.zero_apply, inner_zero_left, zero_mul, integral_zero, add_zero, sub_zero] at e1 ⊢
    rw [← e1, ← integral_const_mul]
    simp [flux]

end PlanarDrift
