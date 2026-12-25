module

public import PlanarDrift.Proofs.Good.AssemblyExitPoint

/-! Section 8, for Proposition 8.8 (ii), (iii), §8.3: in a fixed Lipschitz domain and for fixed
data the solution is uniformly close to its limit in an interior set, if the square is
`δ₀`-good; and the change of units for the equation `𝓛u = f`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- The equation `𝓛u = f` in the unit of length `l`, for a multiple `c` of the function. -/
theorem IsWeakDriftSol.comp_affine {V : Set Plane} {η : ℝ} {b : Plane → Plane} {f u : Plane → ℝ}
    {p : Plane → Plane} (h : IsWeakDriftSol V η b 0 f u p) (z : Plane) {l : ℝ} (hl : l ≠ 0)
    (c : ℝ) : IsWeakDriftSol ((fun y : Plane => z + l • y) ⁻¹' V) (l * η) (rescale z l b) 0
      (fun y => c * l ^ 2 * f (z + l • y)) (fun y => c * u (z + l • y))
      (fun y => (c * l) • p (z + l • y)) := by
  intro φ hφ
  set ψ : Plane → ℝ := fun x => φ (l⁻¹ • (-z + x)) with hψ
  have h1 := h ψ (Spaces.isTest_comp_inv_affine hφ hl)
  have h2 : ∀ y : Plane, ψ (z + l • y) = φ y := fun y => by
    simp only [hψ, neg_add_cancel_left, inv_smul_smul₀ hl]
  have h3 : ∀ y : Plane, ∇ φ y = l • ∇ ψ (z + l • y) := fun y => by
    have k1 : HasFDerivAt (fun x : Plane => l⁻¹ • (-z + x))
        (l⁻¹ • ContinuousLinearMap.id ℝ Plane) (z + l • y) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (z + l • y)).const_add (-z)).const_smul l⁻¹
    have k0 : HasFDerivAt φ (fderiv ℝ φ y) (l⁻¹ • (-z + (z + l • y))) := by
      rw [neg_add_cancel_left, inv_smul_smul₀ hl]
      exact ((hφ.contDiff.differentiable (by simp)) y).hasFDerivAt
    have k2 : HasFDerivAt ψ
        ((fderiv ℝ φ y).comp (l⁻¹ • ContinuousLinearMap.id ℝ Plane)) (z + l • y) :=
      k0.comp (z + l • y) k1
    ext i
    rw [PiLp.smul_apply, Spaces.gradient_apply, Spaces.gradient_apply, k2.fderiv]
    simp [hl]
  have e1 := Spaces.setIntegral_affine z hl V fun x =>
    ⟪p x, ∇ ψ x⟫ + (η * ⟪b x, p x⟫ + 0 * u x) * ψ x
  have e2 := Spaces.setIntegral_affine z hl V fun x => f x * ψ x
  rw [h1, ← e2] at e1
  have e3 := congrArg (fun t => c * l ^ 2 * t) e1
  simp only [← integral_const_mul] at e3
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (e3.trans
    (integral_congr_ae (ae_of_all _ fun y => ?_)))
  · simp only [h2, h3, rescale, real_inner_smul_left, real_inner_smul_right]
    ring
  · simp only [h2]
    ring

/-- The equation in the form of `SolvesDirichlet`. -/
theorem IsWeakDriftSol.integral_eq {U : Set Plane} {η l : ℝ} {b : Plane → Plane} {z : Plane}
    (hbm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) {f u : Plane → ℝ} {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict U)) (h : IsWeakDriftSol U (l * η) (rescale z l b) 0 f u p)
    {φ : Plane → ℝ} (hφ : IsTest U φ) :
    1 * (∫ x in U, ⟪p x, ∇ φ x⟫) + ∫ x in U, ⟪(η * l) • b (z + l • x), p x⟫ * φ x =
      ∫ x in U, f x * φ x := by
  have hm : AEStronglyMeasurable (fun x => b (z + l • x)) (volume.restrict U) :=
    (hbm.comp (by fun_prop)).aestronglyMeasurable
  have m1 : MemLp (fun x => ⟪(η * l) • b (z + l • x), p x⟫) 2 (volume.restrict U) := by
    simp only [real_inner_smul_left]
    refine MemLp.const_mul (hp.of_le (hm.inner hp.aestronglyMeasurable)
      (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans ?_)) _
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  rw [one_mul, ← integral_add (integrable_inner_test hp hφ) (integrable_mul_test m1 hφ), ← h φ hφ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [rescale, real_inner_smul_left, zero_mul, add_zero, mul_comm η l]

/-- In a fixed domain and for fixed data: the solution is within `ε` of its limit `G σ` in `U₀`. -/
theorem exit_uniform (hG : Good.GaugePrimal.Stmt) (hDi : Good.Dilate.Stmt)
    (hD : Good.DirichletGauged.Stmt) (hI : TK.Interior.Stmt) (hT : TK.Product.Stmt)
    (hF : TK.FunToPos.Stmt) {U U₀ : Set Plane} (hU : IsLipschitzDomain U)
    (hU1 : U ⊆ openSquare 0 1) (hU₀ : MeasurableSet U₀) {m : ℝ} (hm : |m| ≤ 1)
    {h : Plane → ℝ} {ph : Plane → Plane} {H : Fin 2 → Plane → Plane}
    (hh : IsH2 U h ph H)
    {G : ℝ → Plane → ℝ} {κ₀ A : ℝ} (hκ₀ : 0 < κ₀)
    (hA : 0 ≤ A) (hGs : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, SolvesDirichlet U σ 0 (fun _ => m) h (G σ))
    (hGc : ∀ σ, ContinuousOn (G σ) U)
    (hG0 : ∀ y₀ ∈ U₀, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → openSquare y₀ (3 * κ) ⊆ U ∧
      ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ y ∈ openSquare y₀ (3 * κ), |G σ y - G σ y₀| ≤ A * κ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane)
      (σ r δ : ℝ) (z : Plane) (l : ℝ), IsGaugedSquare η b ρ k e σ r δ z l → δ ≤ δ₀ →
      ∀ (u : Plane → ℝ) (p q : Plane → Plane), IsH1 U u p → IsH10 U (fun x => u x - h x) q →
        IsWeakDriftSol U (l * η) (rescale z l b) 0 (fun _ => m) u p →
        ∀ᵐ y ∂volume.restrict U₀, |u y - G σ y| ≤ ε := by
  have hUo := hU.isOpen
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU.isBounded.measure_lt_top⟩
  obtain ⟨δ₁, CD, hδ₁, hCD, hD⟩ := hD U hU hU1
  obtain ⟨CE, hCE, hE⟩ := exit_point hI hT hF
  have hf : IsH1 U (fun _ => m) 0 := IsH1.const m
  obtain ⟨N, hN0, hN, -⟩ := data_le hf hh
  set κ := min κ₀ (min (1 / 3) (ε / (2 * (CE * (A + 1) + A + 1)))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ κ₀ := min_le_left _ _
  have hκ2 : 3 * κ ≤ 1 := by
    have : κ ≤ 1 / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hκ3 : κ * (2 * (CE * (A + 1) + A + 1)) ≤ ε := by
    have : κ ≤ ε / (2 * (CE * (A + 1) + A + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  set B := CE * (CD * N / (3 * κ) + 1) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨min δ₁ (min (3 * κ) (ε / (2 * B))), by positivity, ?_⟩
  intro η b ρ k e σ r δ z l hg hδ u p q hu hq hs
  have hδ1 : δ ≤ δ₁ := hδ.trans (min_le_left _ _)
  have hδ2 : δ ≤ 3 * κ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ * (2 * B) ≤ ε := by
    have : δ ≤ ε / (2 * B) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  have hδ0 := hg.delta_pos
  have hl := hg.side_pos
  have hdiff := hD η b ρ k e σ r δ z l hg hδ1 (fun _ => m) h u (G σ) 0 ph H hf hh
    ⟨p, q, hu, hq, fun φ hφ => hs.integral_eq hg.measurable hg.norm_le hu.gradMemLp hφ⟩
    (hGs σ hg.sigma_mem)
  rw [← hN, ← ENNReal.ofReal_mul (by positivity)] at hdiff
  -- the gauged square of side one
  have hg' := hDi η b ρ k e σ r δ z l z l hl hg
  rw [sub_self, smul_zero, div_self hl.ne'] at hg'
  have hgs := (hG U (l * η) (rescale z l b) _ _ _ (r / l) hUo hg'.measurable hg'.norm_le
    hg'.length_pos (hg'.gauge.mono hUo hU1) u (fun _ => m) p (fun y t ht =>
      IsH1.mono (Spaces.isOpen_openSquare y t) (subset_closure.trans ht) hu) hf.memLp).1 hs
  have key : ∀ y₀ ∈ U₀, ∀ᵐ y ∂volume.restrict (openSquare y₀ κ), |u y - G σ y| ≤ ε := by
    intro y₀ hy₀
    obtain ⟨hsub, hosc⟩ := hG0 y₀ hy₀ κ hκ0 hκ1
    have h3o := Spaces.isOpen_openSquare y₀ (3 * κ)
    have hG2 : AEStronglyMeasurable (G σ) (volume.restrict (openSquare y₀ (3 * κ))) :=
      ((hGc σ).mono hsub).aestronglyMeasurable h3o.measurableSet
    have hu2 := IsH1.mono h3o hsub hu
    have b1 : avgNorm 2 y₀ (3 * κ) (fun y => u y - G σ y) ≤
        ENNReal.ofReal (CD * δ * N / (3 * κ)) := by
      have h1 : AEStronglyMeasurable (fun y => u y - G σ y)
          (volume.restrict (openSquare y₀ (3 * κ))) :=
        hu2.memLp.aestronglyMeasurable.sub hG2
      have h2 := side_mul_avgNorm_le (by positivity : 0 < 3 * κ) le_rfl h1
      have h3 : (∫⁻ y in openSquare y₀ (3 * κ), ‖u y - G σ y‖ₑ ^ 2) ^ (1 / 2 : ℝ) =
          eLpNorm (fun y => u y - G σ y) 2 (volume.restrict (openSquare y₀ (3 * κ))) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero (by simp) h1]
        simp
      rw [h3] at h2
      have h4 := h2.trans ((eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans hdiff)
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
        (Or.inl (by simpa using hκ0)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h4
    have b2 : avgNorm 2 y₀ (3 * κ) (fun y => G σ y - G σ y₀) ≤ ENNReal.ofReal (A * κ) :=
      avgNorm_two_le_of_forall (by positivity) (((hGc σ).mono hsub).sub continuousOn_const)
        (hosc σ hg.sigma_mem)
    have b3 : avgNorm 2 y₀ (3 * κ) (fun y => u y - G σ y₀) ≤
        ENNReal.ofReal (CD * δ * N / (3 * κ) + A * κ) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      have h1 : (fun y => u y - G σ y₀) =
          (fun y => u y - G σ y) + fun y => G σ y - G σ y₀ := by
        funext y
        simp
      rw [h1]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add b1 b2)
    have h1 := hE (l * η) _ _ _ _ σ (r / l) δ hg' y₀ κ hκ0 hκ2 hδ2 (hsub.trans hU1) m (G σ y₀) _
      u p hm (by positivity) hu2 (IsWeakSol.mono hUo.measurableSet hsub hgs) b3
    filter_upwards [h1, ae_restrict_mem (Spaces.isOpen_openSquare y₀ κ).measurableSet] with y hy hyκ
    have h2 := hosc σ hg.sigma_mem y (openSquare_mono y₀ (by linarith) hyκ)
    rw [abs_sub_comm] at h2
    have h3 := abs_sub_le (u y) (G σ y₀) (G σ y)
    have h4 : CE * (CD * δ * N / (3 * κ) + A * κ + κ + δ) + A * κ =
        δ * B + κ * (CE * (A + 1) + A) := by
      rw [hB]
      ring
    linarith
  rw [ae_restrict_iff' hU₀, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  have hxκ : x ∈ openSquare x κ := fun i => by simpa using hκ0
  have h1 := key x hx.1
  rw [ae_restrict_iff' (Spaces.isOpen_openSquare x κ).measurableSet, ae_iff] at h1
  refine ⟨_, ?_, h1⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((Spaces.isOpen_openSquare x κ).mem_nhds hxκ)] with y hy hyκ
  simp only [Classical.not_imp] at hy ⊢
  exact ⟨hyκ, hy.2⟩

end PlanarDrift
