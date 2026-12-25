module

public import PlanarDrift.Proofs.Good.AssemblyDirichlet
public import PlanarDrift.Proofs.Good.Dirichlet.Energy
public import PlanarDrift.Proofs.Good.Dirichlet.Pairing
public import PlanarDrift.Proofs.Good.Unit.InteriorUnitLocal
public import PlanarDrift.Statements.Good.DirichletUnit
import PlanarDrift.Proofs.Elliptic.Norms.Product

/-! Target `Good.InteriorUnit`, for Section 13, §13.3: the interior regularity of the difference of
the two solutions of p.dirichlet. With `(ρ - 1) f = r² f ∇·𝐞` the difference `u - v` solves
`-σΔ(u-v) = ∇·G + q`, `G = (𝐚-σ)∇u + r² f 𝐞`, `q = -𝐞·∇u - r² 𝐞·∇f`, and `G`, `q` are of order `δ`
in the norm of order `-1/10`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace InteriorUnit

/-- The equation of the difference. -/
theorem difference_eqn {Q : Set Plane} (hQ : IsOpen Q) {ρ k f : Plane → ℝ}
    {e β pu pv p : Plane → Plane} {σ r : ℝ} (hσ : 0 < σ) (hg : IsLocalGauge Q r β ρ k e)
    (he : MemLp e ∞ (volume.restrict Q)) (hf : IsH1 Q f p)
    (hpu : MemLp pu 2 (volume.restrict Q)) (hpv : MemLp pv 2 (volume.restrict Q))
    (hu : IsGaugedSol Q ρ k e 0 (fun x => ρ x * f x) pu)
    (hv : IsWeakSol Q (fun _ => σ) 0 0 f pv) :
    MemLp (fun x => (r ^ 2 * f x) • e x) 2 (volume.restrict Q) ∧
    MemLp (fun x => ⟪e x, pu x⟫) 2 (volume.restrict Q) ∧
    MemLp (fun x => r ^ 2 * ⟪e x, p x⟫) 2 (volume.restrict Q) ∧
    MemLp (fun x => flux ρ k pu x - σ • pu x) 2 (volume.restrict Q) ∧
    IsWeakSol Q (fun _ => σ) 0 (fun x => (flux ρ k pu x - σ • pu x) + (r ^ 2 * f x) • e x)
      (fun x => -⟪e x, pu x⟫ - r ^ 2 * ⟪e x, p x⟫) (fun x => pu x - pv x) := by
  have hc := hg.isCoeff
  have hσc := NormsPf.isCoeff_const hσ Q
  have m0 : ∀ {g : Plane → Plane}, MemLp g 2 (volume.restrict Q) →
      MemLp (fun x => ⟪e x, g x⟫) 2 (volume.restrict Q) := fun {g} hg' => by
    have h1 : MemLp (fun x => ‖e x‖) ∞ (volume.restrict Q) := he.norm
    exact (MemLp.fun_mul (r := 2) h1 hg'.norm).mono' (he.aestronglyMeasurable.inner
      hg'.aestronglyMeasurable) (ae_of_all _ fun x => norm_inner_le_norm _ _)
  have m1 : MemLp (fun x => (r ^ 2 * f x) • e x) 2 (volume.restrict Q) :=
    memLp_smul_residual he (hf.memLp.const_mul _)
  have m2 := m0 hpu
  have m3 : MemLp (fun x => r ^ 2 * ⟪e x, p x⟫) 2 (volume.restrict Q) :=
    (m0 hf.gradMemLp).const_mul _
  have m4 : MemLp (fun x => flux ρ k pu x - σ • pu x) 2 (volume.restrict Q) :=
    (hc.memLp_flux hpu).sub (hpu.const_smul σ)
  refine ⟨m1, m2, m3, m4, fun φ hφ => ?_⟩
  have e1 := hu φ hφ
  have e2 := hv φ hφ
  have e3 := hg.integral_density_sub_one hQ hf hφ
  simp only [Pi.zero_apply, inner_zero_left, sub_zero] at e1 e2
  have i1 := integrable_inner_test (hc.memLp_flux hpu) hφ
  have i2 := integrable_inner_test hpu hφ
  have i3 := integrable_inner_test hpv hφ
  have i4 := integrable_mul_test (hc.memLp_mul hf.memLp) hφ
  have i5 := integrable_mul_test m2 hφ
  have i6 := integrable_mul_test hf.memLp hφ
  have i5' : Integrable (fun x => -(⟪e x, pu x⟫ * φ x)) (volume.restrict Q) := i5.neg
  have i7 := integrable_mul_test m3 hφ
  have i8 := integrable_inner_test m1 hφ
  have j1 : Integrable (fun x => ⟪flux ρ k pu x, ∇ φ x⟫ - σ * ⟪pu x, ∇ φ x⟫)
      (volume.restrict Q) := i1.sub (i2.const_mul σ)
  have j2 : Integrable (fun x => ⟪flux ρ k pu x, ∇ φ x⟫ - σ * ⟪pu x, ∇ φ x⟫ +
      ⟪(r ^ 2 * f x) • e x, ∇ φ x⟫) (volume.restrict Q) := j1.add i8
  have j3 : Integrable (fun x => -(⟪e x, pu x⟫ * φ x) - r ^ 2 * ⟪e x, p x⟫ * φ x)
      (volume.restrict Q) := i5'.sub i7
  have a1 : ∫ x in Q, ⟪flux (fun _ => σ) 0 (fun x => pu x - pv x) x, ∇ φ x⟫ =
      σ * (∫ x in Q, ⟪pu x, ∇ φ x⟫) - σ * ∫ x in Q, ⟪pv x, ∇ φ x⟫ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i2.const_mul σ) (i3.const_mul σ)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [flux, mul_sub]
  have a2 : ∫ x in Q, ⟪flux (fun _ => σ) 0 pv x, ∇ φ x⟫ = σ * ∫ x in Q, ⟪pv x, ∇ φ x⟫ := by
    rw [← integral_const_mul]
    simp [flux]
  have a3 : ∫ x in Q, (ρ x * f x - ⟪e x, pu x⟫) * φ x =
      (∫ x in Q, ρ x * f x * φ x) - ∫ x in Q, ⟪e x, pu x⟫ * φ x := by
    rw [← integral_sub i4 i5]
    simp only [sub_mul]
  have a4 : ∫ x in Q, (ρ x - 1) * f x * φ x =
      (∫ x in Q, ρ x * f x * φ x) - ∫ x in Q, f x * φ x := by
    rw [← integral_sub i4 i6]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    ring
  have a5 : r ^ 2 * ∫ x in Q, (φ x * ⟪e x, p x⟫ + f x * ⟪e x, ∇ φ x⟫) =
      (∫ x in Q, r ^ 2 * ⟪e x, p x⟫ * φ x) + ∫ x in Q, ⟪(r ^ 2 * f x) • e x, ∇ φ x⟫ := by
    rw [← integral_const_mul, ← integral_add i7 i8]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [real_inner_smul_left]
    ring
  have a6 : ∫ x in Q, ((-⟪e x, pu x⟫ - r ^ 2 * ⟪e x, p x⟫) * φ x -
      ⟪(flux ρ k pu x - σ • pu x) + (r ^ 2 * f x) • e x, ∇ φ x⟫) =
      (-(∫ x in Q, ⟪e x, pu x⟫ * φ x) - ∫ x in Q, r ^ 2 * ⟪e x, p x⟫ * φ x) -
        (((∫ x in Q, ⟪flux ρ k pu x, ∇ φ x⟫) - σ * ∫ x in Q, ⟪pu x, ∇ φ x⟫) +
          ∫ x in Q, ⟪(r ^ 2 * f x) • e x, ∇ φ x⟫) := by
    rw [← integral_const_mul, ← integral_neg, ← integral_sub i5' i7,
      ← integral_sub i1 (i2.const_mul σ), ← integral_add j1 i8, ← integral_sub j3 j2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    ring
  rw [a2] at e2
  rw [a3] at e1
  rw [a4, a5] at e3
  rw [a1, a6]
  linear_combination e1 - e2 + e3

/-- The norm of `L²` of a field which is at most `δ` times `f`. -/
theorem side_mul_negNorm_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {E : Type*}
    [NormedAddCommGroup E] {y : Plane} {L δ D : ℝ} {U : Set Plane} (hL : 0 < L)
    (hLU : openSquare y L ⊆ U) (hδ : 0 ≤ δ) {g : Plane → F} {f : Plane → E}
    (hg : MemLp g 2 (volume.restrict (openSquare y L)))
    (hf : eLpNorm f 2 (volume.restrict U) ≤ ENNReal.ofReal D)
    (h : ∀ x ∈ openSquare y L, ‖g x‖ ≤ δ * ‖f x‖) :
    ENNReal.ofReal L * negNorm (1 / 10) y L g ≤ ENNReal.ofReal (δ * D) := by
  refine (mul_le_mul_right (Norms.negNorm_le_avgNorm hL _ hg) _).trans ?_
  rw [side_mul_avgNorm_two y hL, ENNReal.ofReal_mul hδ]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := f) (c := δ) hg.aestronglyMeasurable ?_
    2).trans ?_
  · filter_upwards [ae_restrict_mem (Norms.isOpen_openSquare y L).measurableSet] with x hx
      using h x hx
  · exact mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono hLU le_rfl)).trans hf) _

/-- The product of the residual and a field, in the norm of order `-1/10`. -/
theorem exists_negNorm_inner : ∃ C : ℝ, 0 < C ∧ ∀ (e : Plane → Plane) (δ : ℝ) (y : Plane) (L : ℝ)
    (g : Plane → Plane), 0 < L → holderNorm (1 / 8) y L e ≤ ENNReal.ofReal δ →
      negNorm (1 / 10) y L (fun x => ⟪e x, g x⟫) ≤
        ENNReal.ofReal (C * δ) * negNorm (1 / 10) y L g := by
  obtain ⟨C, hC, H⟩ := TK.Product.proof (1 / 10) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨C, hC, fun e δ y L g hL he => ?_⟩
  have hA : holderNorm (1 / 8) y L (fun x => innerSL ℝ (e x)) = holderNorm (1 / 8) y L e := by
    have h1 : ∀ a : Plane, ‖innerSL ℝ a‖ₑ = ‖a‖ₑ := fun a => by
      rw [← ofReal_norm, ← ofReal_norm, innerSL_apply_norm]
    simp only [holderNorm, ← map_sub, h1]
  have h := (H Plane ℝ y L δ hL (fun x => innerSL ℝ (e x)) (hA.le.trans he) g).2
  simpa only [innerSL_apply_apply] using h

end InteriorUnit

/-- The interior regularity of the difference of the two solutions of Proposition 4.6, §13.3. -/
theorem Good.InteriorUnit.proof : Good.InteriorUnit.Stmt := by
  intro U hU hU1
  obtain ⟨δ₁, CD, hδ₁, hCD, hDi⟩ := dirichlet_unit Good.WhitneyLocal.proof Good.WhitneyPairing.proof
    Good.DirichletEnergy.proof TK.Product.proof TK.FunToPos.proof hU hU1
  obtain ⟨δ₂, CE, hδ₂, hCE, hEn⟩ := Good.DirichletEnergy.proof U hU hU1
  obtain ⟨δ₃, CW, hδ₃, hCW, hW⟩ := Good.WhitneyLocal.proof
  obtain ⟨CT, hCT, hT⟩ := InteriorUnit.exists_negNorm_inner
  obtain ⟨C₀, hC₀, hI⟩ := InteriorUnit.exists_interior_cells
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun ℓ hℓ => ?_⟩
  set L := 2 * ℓ with hLdef
  have hL : 0 < L := by positivity
  set T := L ^ (-(1 / 48) : ℝ) with hTdef
  have hT0 : 0 < T := Real.rpow_pos_of_pos hL _
  refine ⟨C₀ * (CD + (CW * T * (CE + 2) + 1) + (CT * (CW * T * (CE + 2)) + 1)), by positivity, ?_⟩
  intro η b ρ k e σ r δ hg hδ f h u v p ph pu pv H hP y hy i
  obtain ⟨hf, hh, hu, ⟨pw, huh⟩, hus, hv, ⟨pz, hvh⟩, hvs⟩ := hP
  have hUo := hU.isOpen
  have hδ0 := hg.delta_pos
  obtain ⟨D, hD0, hD, hfD, hpD⟩ := data_le hf hh
  have hgU := hg.gauge.mono hUo hU1
  have hQU : openSquare y L ⊆ U := (openSquare_mono y (by linarith)).trans hy
  have hQo := Norms.isOpen_openSquare y L
  have hQ1 := hQU.trans hU1
  have hL1 : L ≤ 1 := WDir.side_le_one hL hQ1
  have hgQ := hg.gauge.mono hQo hQ1
  obtain ⟨heh, her⟩ := hg.residual_unit
  have heQ : MemLp e ∞ (volume.restrict (openSquare y L)) :=
    hg.memLp_residual.mono_measure (Measure.restrict_mono hQ1 le_rfl)
  have hσ0 : 0 < σ := by linarith [hg.sigma_mem.1]
  have huQ := IsH1.mono hQo hQU hu
  have hvQ := IsH1.mono hQo hQU hv
  have hfQ := IsH1.mono hQo hQU hf
  have husQ : IsGaugedSol (openSquare y L) ρ k e 0 (fun x => ρ x * f x) pu :=
    IsWeakSol.mono hUo.measurableSet hQU hus
  obtain ⟨m1, m2, m3, m4, heq⟩ := InteriorUnit.difference_eqn hQo hσ0 hgQ heQ hfQ huQ.gradMemLp
    hvQ.gradMemLp husQ (IsWeakSol.mono hUo.measurableSet hQU hvs)
  -- the data
  have hf2 : eLpNorm f 2 (volume.restrict U) ≤ ENNReal.ofReal D := by
    rw [hD]
    exact le_self_add.trans le_self_add
  have hp2 : eLpNorm p 2 (volume.restrict U) ≤ ENNReal.ofReal D := by
    rw [hD]
    exact le_add_self.trans le_self_add
  have hM : energyNorm (openSquare y L) ρ pu + √(∫ x in openSquare y L, f x ^ 2) +
      L * √(∫ x in openSquare y L, ‖p x‖ ^ 2) ≤ (CE + 2) * D := by
    have h1 := hEn η b ρ k e σ r δ hg (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
      f h u p ph pu pw H hf hh hu huh hus
    rw [← hD, ← ENNReal.ofReal_mul hCE.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have i1 : IntegrableOn (fun x => ρ x * ‖pu x‖ ^ 2) U := by
      refine (DirichletAux.integrable_inner (hgU.isCoeff.memLp_flux hu.gradMemLp)
        hu.gradMemLp).congr (ae_of_all _ fun x => ?_)
      simp only [DirichletAux.inner_flux_self]
    have a1 : energyNorm (openSquare y L) ρ pu ≤ CE * D := by
      refine (Real.sqrt_le_sqrt (setIntegral_mono_set i1 ?_ hQU.eventuallyLE)).trans h1
      filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
      exact mul_nonneg (hgU.pos hUo hx).le (sq_nonneg _)
    have a2 : √(∫ x in openSquare y L, f x ^ 2) ≤ D :=
      Real.sqrt_le_iff.2 ⟨hD0, (setIntegral_mono_set hf.memLp.integrable_sq
        (ae_of_all _ fun x => sq_nonneg _) hQU.eventuallyLE).trans hfD⟩
    have a3 : √(∫ x in openSquare y L, ‖p x‖ ^ 2) ≤ D :=
      Real.sqrt_le_iff.2 ⟨hD0, (setIntegral_mono_set hf.gradMemLp.norm.integrable_sq
        (ae_of_all _ fun x => sq_nonneg _) hQU.eventuallyLE).trans hpD⟩
    have a4 := mul_le_mul hL1 a3 (Real.sqrt_nonneg _) zero_le_one
    linarith
  obtain ⟨w1, w2⟩ := hW η b ρ k e σ r δ hg (hδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    y L hL hQ1 u f pu p _ huQ hfQ husQ rfl
  -- the four norms
  have b1 : ENNReal.ofReal ℓ * avgNorm 2 y L (fun x => u x - v x) ≤
      ENNReal.ofReal (CD * δ * D) := by
    have h1 := hDi η b ρ k e σ r δ hg (hδ.trans (min_le_left _ _)) f h u v p ph pu pw pv pz H hf hh
      hu huh hus hv hvh hvs
    rw [← hD, ← ENNReal.ofReal_mul' hD0] at h1
    refine le_trans ?_ ((eLpNorm_mono_measure _ (Measure.restrict_mono hQU le_rfl)).trans h1)
    rw [← InteriorUnit.side_mul_avgNorm_two y hL]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  have b2 : ENNReal.ofReal L * negNorm (1 / 10) y L
      (fun x => (flux ρ k pu x - σ • pu x) + (r ^ 2 * f x) • e x) ≤
      ENNReal.ofReal ((CW * T * (CE + 2) + 1) * δ * D) := by
    refine (mul_le_mul_right (Norms.negNorm_add_le _ m4 m1) _).trans ?_
    rw [mul_add]
    refine (add_le_add w1 (InteriorUnit.side_mul_negNorm_le hL hQU hδ0.le m1 hf2
      fun x hx => ?_)).trans ?_
    · rw [norm_smul, norm_mul, Real.norm_of_nonneg (sq_nonneg r)]
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (her x (hQ1 hx)) (norm_nonneg _)
    · rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (by unfold energyNorm; positivity))
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ CW * δ * T)
      linarith
  have b3 : ENNReal.ofReal L * negNorm (1 / 10) y L
      (fun x => -⟪e x, pu x⟫ - r ^ 2 * ⟪e x, p x⟫) ≤
      ENNReal.ofReal ((CT * (CW * T * (CE + 2)) + 1) * δ * D) := by
    refine (mul_le_mul_right (Norms.negNorm_sub_le _ m2.neg m3) _).trans ?_
    rw [mul_add, show negNorm (1 / 10) y L (-fun x => ⟪e x, pu x⟫) =
      negNorm (1 / 10) y L (fun x => ⟪e x, pu x⟫) from Norms.negNorm_neg _ _]
    have c1 : ENNReal.ofReal L * negNorm (1 / 10) y L (fun x => ⟪e x, pu x⟫) ≤
        ENNReal.ofReal (CT * δ * (CW * T * ((CE + 2) * D))) := by
      have h1 := hT e δ y L pu hL ((holderNorm_mono (by norm_num) hL.le hL1 hQ1 e).trans heh)
      refine (mul_le_mul_right h1 _).trans ?_
      rw [mul_left_comm, ENNReal.ofReal_mul (by positivity : 0 ≤ CT * δ)]
      refine mul_le_mul_right ((mul_le_mul_right le_self_add _).trans (w2.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hM (by positivity))))) _
    refine (add_le_add c1 (InteriorUnit.side_mul_negNorm_le hL hQU hδ0.le m3 hp2
      fun x hx => ?_)).trans ?_
    · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg r)]
      refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (sq_nonneg r)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (her x (hQ1 hx)) (norm_nonneg _)
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- the conclusion
  have m5 := m4.add m1
  have m6 := m2.neg.sub m3
  have hfin := hI y ℓ σ (fun x => u x - v x) (fun x => -⟪e x, pu x⟫ - r ^ 2 * ⟪e x, p x⟫)
    (fun x => pu x - pv x) (fun x => (flux ρ k pu x - σ • pu x) + (r ^ 2 * f x) • e x) hℓ
    hg.sigma_mem m5 m6 (huQ.sub hvQ) heq i
  have hℓ1 : ENNReal.ofReal ℓ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hLe : ENNReal.ofReal (L ^ 2) ≤ ENNReal.ofReal L :=
    ENNReal.ofReal_le_ofReal (pow_le_of_le_one hL.le hL1 two_ne_zero)
  rw [← InteriorUnit.side_mul_avgNorm_two y hℓ, ← hD]
  refine (mul_le_mul_right hfin _).trans ?_
  rw [mul_left_comm, mul_add (ENNReal.ofReal ℓ), mul_add (ENNReal.ofReal ℓ)]
  refine (mul_le_mul_right (add_le_add (add_le_add b1 ((mul_le_of_le_one_left' hℓ1).trans b2))
    ((mul_le_of_le_one_left' hℓ1).trans ((mul_le_mul_left hLe _).trans b3))) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end PlanarDrift
