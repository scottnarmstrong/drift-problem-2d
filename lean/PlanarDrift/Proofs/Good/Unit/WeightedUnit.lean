module

public import PlanarDrift.Proofs.Good.AssemblyDirichlet
public import PlanarDrift.Proofs.Good.Dirichlet.Energy
public import PlanarDrift.Proofs.Good.Dirichlet.Pairing
public import PlanarDrift.Proofs.Good.Unit.WeightedUnitCut
public import PlanarDrift.Statements.Good.DirichletUnit

/-! `Good.WeightedUnit`, §13.3: the difference of the two solutions of Proposition 4.6 in `L²(U)`
with the weight `dist^{-5/4}`. The proof is that of `dirichlet_unit`, §8.2, with the dual
solution of `Good.DualWeighted`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

open WeightedUnit in
/-- The bound outside the layer of width `τ`, with a constant which does not depend on `τ`. -/
theorem WeightedUnit.sqrt_le (hDW : Good.DualWeighted.Stmt) {U : Set Plane}
    (hU : IsLipschitzDomain U) (hU1 : U ⊆ openSquare 0 1) : ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
    ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ),
      IsGaugedSquare η b ρ k e σ r δ 0 1 → δ ≤ δ₀ →
    ∀ (f h u v : Plane → ℝ) (p ph pu pv : Plane → Plane) (H : Fin 2 → Plane → Plane),
      IsDirichletPair U ρ k e σ f h u v p ph pu pv H → ∀ D : ℝ, 0 ≤ D →
      ENNReal.ofReal D = h1Norm U f p + h2Norm U h ph H → ∫ x in U, f x ^ 2 ≤ D ^ 2 →
      ∫ x in U, ‖p x‖ ^ 2 ≤ D ^ 2 → ∀ τ : ℝ, 0 < τ →
      √(∫ x in U, cut U τ (-(5 / 8)) (fun x => u x - v x) x ^ 2) ≤ C * δ * D := by
  have hUo := hU.isOpen
  obtain ⟨δ₁, CW, hδ₁, hCW, hW⟩ := Good.WhitneyLocal.proof
  obtain ⟨CP, hCP, hP⟩ := whitney_pairing_le Good.WhitneyPairing.proof
  obtain ⟨δ₂, CE, hδ₂, hCE, hEn⟩ := Good.DirichletEnergy.proof U hU hU1
  obtain ⟨CT, hCT, hT⟩ := posNorm_smul_residual_le TK.Product.proof TK.FunToPos.proof
  obtain ⟨CI', hI⟩ := Bg.InteriorHalf.proof (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨K₀, hK₀, hK'⟩ := hDW U hU hU1
  obtain ⟨K, hKK⟩ : ∃ K : ℝ, K = 2 * K₀ + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by linarith
  refine ⟨min δ₁ δ₂, 2 * (CP * (3 * CW * √(CE ^ 2 + 2)) * (2 * (2 * |CI'|) * √(2 * (K + 1))) +
    CP * (3 * CW * √(CE ^ 2 + 2)) * (2 * CT * √(2 * (K + K))) + 2 * √K), lt_min hδ₁ hδ₂,
    by positivity, ?_⟩
  intro η b ρ k e σ r δ hg hδ f h u v p ph pu pv H hpair D hD0 hD hfD hpD τ hτ
  obtain ⟨hf, hh, hu, ⟨pw, huh⟩, hus, hv, ⟨pz, hvh⟩, hvs⟩ := hpair
  have hδ0 := hg.delta_pos
  have hgU := hg.gauge.mono hUo hU1
  have hcU := hgU.isCoeff
  have heU : MemLp e ∞ (volume.restrict U) :=
    hg.memLp_residual.mono_measure (Measure.restrict_mono hU1 le_rfl)
  obtain ⟨heh, her⟩ := hg.residual_unit
  have hρ0 : ∀ x ∈ U, 0 < ρ x := fun x hx => hgU.pos hUo hx
  have hne : (Uᶜ).Nonempty := Lip.compl_nonempty hU.isBounded
  -- the difference and the dual solution
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Plane → ℝ, g₀ = fun x => u x - v x := ⟨_, rfl⟩
  rw [← hg₀]
  have hg₀H : IsH10 U g₀ (fun x => pu x - pv x) := by
    have h1 : IsH10 U g₀ (pw - pz) := (huh.sub hvh).congr_ae
      (ae_of_all _ fun x => by simp [hg₀]) Filter.EventuallyEq.rfl
    exact h1.congr_ae Filter.EventuallyEq.rfl
      (h1.toIsH1.grad_unique hUo (by rw [hg₀]; exact hu.sub hv))
  have hγ := memLp_cut hτ (show (-(5 / 4) : ℝ) ≤ 0 by norm_num) hg₀H.memLp
  set A := ∫ x in U, cut U τ (-(5 / 8)) g₀ x ^ 2 with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hAe : A = ∫ x in {x ∈ U | τ < Metric.infDist x Uᶜ},
      g₀ x ^ 2 * Metric.infDist x Uᶜ ^ (-(5 / 4) : ℝ) := by
    simp only [hA, cut_sq hτ]
    exact setIntegral_indicator (measurableSet_far U τ)
  obtain ⟨ψ, s, hψ, hs2, hsK, hψK, hsw, hψw⟩ := hK' g₀ τ A hg₀H.memLp hτ hAe
  simp only [setIntegral_cut] at hs2
  have hKA : K₀ * A ≤ K * A := mul_le_mul_of_nonneg_right (by linarith) hA0
  replace hsK := hsK.trans hKA
  replace hψK := hψK.trans hKA
  replace hψw := hψw.trans (ENNReal.ofReal_le_ofReal hKA)
  have hid := dirichlet_identity (g₀ := cut U τ (-(5 / 8)) g₀) hUo (by linarith [hg.sigma_mem.1])
    hcU heU hf.memLp hu.gradMemLp hv.gradMemLp hus hvs hψ (by
      rw [hs2 _ _ hg₀H]
      simp only [cut_mul_self hτ])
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
  have hsw' : ∫⁻ x in U, ‖s x‖ₑ ^ 2 ≤ ENNReal.ofReal (K * A) := by
    rw [lintegral_enorm_sq hψ.gradMemLp]
    exact ENNReal.ofReal_le_ofReal hsK
  have hsw₂ := lintegral_weight_cut_le hUo hU1 hτ hg₀H.memLp (fun x => ‖s x‖ₑ)
    (mul_nonneg hK₀.le hA0) hsw
  rw [← hA, show 2 * (K₀ * A + A) = K * A + A by rw [hKK]; ring] at hsw₂
  have T1 := hP U hUo hU1 (fun x => flux ρ k pu x - σ • pu x) s g
    (fun x => ‖s x‖ₑ + ENNReal.ofReal (Metric.infDist x Uᶜ) * ‖cut U τ (-(5 / 4)) g₀ x‖ₑ)
    (fun _ => 0) (CW * δ) (2 * |CI'|) _ (K * A + A) 0
    ((hcU.memLp_flux hu.gradMemLp).sub (hu.gradMemLp.const_smul σ)) hψ.gradMemLp
    (hgi U subset_rfl).1 hg0 (hψ.gradMemLp.aestronglyMeasurable.enorm.add
      ((Metric.continuous_infDist_pt _).measurable.ennreal_ofReal.aemeasurable.mul
        hγ.aestronglyMeasurable.enorm)) aemeasurable_const
    (mul_nonneg hCW.le hδ0.le) (mul_nonneg zero_le_two (abs_nonneg _))
    (add_nonneg (mul_nonneg hK.le hA0) hA0) le_rfl hIg hsw₂ (by simp)
    (fun y ℓ hℓ h => (whit y ℓ hℓ h).1) (by
      intro y ℓ hℓ hsub
      have h2U := hdist y ℓ hℓ hsub
      have h2o := Spaces.isOpen_openSquare y (2 * ℓ)
      have hψ2 := IsH1.mono h2o h2U hψ.toIsH1
      have hg2 := hγ.mono_measure (Measure.restrict_mono h2U le_rfl)
      have h1 := hI y ℓ (cut U τ (-(5 / 4)) g₀) ψ s hℓ hg2 hψ2 fun φ hφ => by
        rw [setIntegral_test_mono hUo.measurableSet h2U hφ fun x _ h1 => by simp [h1],
          setIntegral_test_mono hUo.measurableSet h2U hφ fun x h0 _ => by simp [h0]]
        exact hs2 φ _ (IsTest.mono hφ h2U).isH10
      refine (mul_le_mul_right (h1.trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (le_abs_self _)) _)) _).trans ?_
      rw [mul_left_comm, mul_add (ENNReal.ofReal ℓ)]
      have h2ℓ : ℓ ≤ 2 * ℓ := by linarith only [hℓ]
      have h3 := (add_le_add
        (side_mul_avgNorm_le hℓ h2ℓ hψ2.gradMemLp.aestronglyMeasurable)
        (mul_le_mul_right (side_mul_avgNorm_le hℓ h2ℓ hg2.aestronglyMeasurable)
          (ENNReal.ofReal ℓ))).trans (half_add_half_le h2o.measurableSet
            fun x hx => side_le_infDist hne hsub hx)
      refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
      rw [mul_comm 2 |CI'|, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
      simp)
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
  rw [add_zero] at T1
  exact dirichlet_sum hCP.le hCW.le
    (mul_nonneg zero_le_two (abs_nonneg CI')) hCT.le hK.le hA0 hD0 hδ0.le
    hg.sigma_mem.1 hid T1 T2 T3 hfD hpD hsK hψK

/-- `Good.WeightedUnit`, from the bounds of the dual solution. -/
theorem Good.WeightedUnit.proof_of (hD : Good.DualWeighted.Stmt) : Good.WeightedUnit.Stmt := by
  intro U hU hU1
  obtain ⟨δ₀, C, hδ₀, hC, h⟩ := WeightedUnit.sqrt_le hD hU hU1
  refine ⟨δ₀, C, hδ₀, hC, fun η b ρ k e σ r δ hg hδ f h' u v p ph pu pv H hpair => ?_⟩
  obtain ⟨D, hD0, hD, hfD, hpD⟩ := data_le hpair.source hpair.boundary
  rw [← hD, ← ENNReal.ofReal_mul' hD0]
  exact WeightedUnit.lintegral_le_of_cut hU.isOpen hU1
    (hpair.isH1.memLp.sub hpair.isH1_hom.memLp)
    (h η b ρ k e σ r δ hg hδ f h' u v p ph pu pv H hpair D hD0 hD hfD hpD)

end PlanarDrift
