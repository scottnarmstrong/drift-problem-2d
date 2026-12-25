module

public import PlanarDrift.Proofs.Density.AssemblyMoments
public import PlanarDrift.Proofs.Density.Averages.Subdivision
public import PlanarDrift.Proofs.Closing.Dirichlet1
public import PlanarDrift.Proofs.Closing.Dirichlet2
public import PlanarDrift.Proofs.Closing.Model1

/-! `Density.GoodAverage`, (10.13), Step 2 of the proof of Lemma 10.4, §10.3: in a good
square `𝖬_r(z) ≤ C (1 + ‖ρ_r⁻¹‖)`, by Corollary 6.8, and Markov's inequality. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensAv

/-- An admissible field in units of `r`, with the centre `z`. -/
lemma isAdmissible_scaled {ψ : Plane → Plane} (hψ : IsAdmissible ψ) {r : ℝ} (hr : 0 < r)
    (z : Plane) : ContDiff ℝ 2 (fun y => ψ (r⁻¹ • (y - z))) ∧
      HasCompactSupport (fun y => ψ (r⁻¹ • (y - z))) ∧
      tsupport (fun y => ψ (r⁻¹ • (y - z))) ⊆ openSquare z (2 * r) ∧
      ∀ j ≤ 2, ∀ y, ‖iteratedFDeriv ℝ j (fun y => ψ (r⁻¹ • (y - z))) y‖ ≤ (r ^ j)⁻¹ := by
  have hsub : tsupport (fun y => ψ (r⁻¹ • (y - z))) ⊆ openSquare z (2 * r) := by
    refine (closure_mono (t := (fun y : Plane => r⁻¹ • (y - z)) ⁻¹' tsupport ψ)
      fun y hy => subset_tsupport _ hy).trans ?_
    rw [((isClosed_tsupport ψ).preimage (by fun_prop)).closure_eq]
    intro y hy i
    have := hψ.support hy i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero, abs_mul,
      abs_inv, abs_of_pos hr] at this
    rw [inv_mul_lt_iff₀ hr] at this
    linarith
  refine ⟨hψ.contDiff.comp (by fun_prop), ?_, hsub, fun j hj y => ?_⟩
  · exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      ((Spaces.isBounded_openSquare z (2 * r)).subset hsub)
  · have hj' : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
    have h2 := norm_iteratedFDeriv_affine (hψ.contDiff.of_le hj') (-(r⁻¹ • z)) r⁻¹ y
    have e : (fun x => ψ (-(r⁻¹ • z) + r⁻¹ • x)) = fun y => ψ (r⁻¹ • (y - z)) := by
      funext x; congr 1; rw [smul_sub]; abel
    rw [e] at h2
    rw [h2, abs_of_pos (by positivity), ← inv_pow]
    exact mul_le_of_le_one_right (by positivity) (hψ.bound j hj _)

/-- The estimate in a good square, §10.3. -/
theorem exists_averageBound_le (hG : Good.OfGood.Stmt) (hW : Good.WeightedDrift.Stmt) :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ ∀ (η σ r δ : ℝ) (b : Drift) (z : Plane), δ ≤ δ₀ →
      IsGoodSquare η σ r δ b z (3 * r) →
      ENNReal.ofReal (averageBound η b r z) ≤
        ENNReal.ofReal C * (1 + avgNorm 4 z (3 * r) fun y => (density η b r y)⁻¹) := by
  obtain ⟨C₁, hC₁, hG⟩ := hG
  obtain ⟨C, hC, hW⟩ := hW
  refine ⟨C, C₁⁻¹, hC, by positivity, fun η σ r δ b z hδ hgood => ?_⟩
  have g := hG η σ r δ b z (3 * r) hgood
  have hr := g.length_pos
  have hl := g.side_pos
  have hδ1 : C₁ * δ ≤ 1 := by
    calc _ ≤ C₁ * C₁⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hex : excess z (3 * r) (density η b r) (stream η b r) σ ≤ 1 := by
    refine (g.excess z (3 * r) hl subset_rfl).trans ?_
    rw [div_self hl.ne', Real.one_rpow, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hδ1
  have hres : ENNReal.ofReal r * holderNorm (1 / 8) z (3 * r) (residual η b r) ≤ 1 := by
    refine le_trans ?_ (g.residual.trans ?_)
    · gcongr
      nlinarith [sq_nonneg (r / (3 * r))]
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hδ1
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  set Rn := avgNorm 4 z (3 * r) fun y => (density η b r y)⁻¹ with hRn
  have hρm : AEStronglyMeasurable (fun y => (density η b r y)⁻¹)
      (volume.restrict (openSquare z (3 * r))) :=
    g.gauge.isCoeff.aestronglyMeasurable_rho.aemeasurable.inv.aestronglyMeasurable
  have hRfin : Rn ≠ ∞ := by
    obtain ⟨M, hM, hb⟩ := g.gauge.isCoeff.bounds
    refine ((Norms.memLp_squareMeasure_iff hl).2 (MemLp.of_bound hρm M ?_)).ne
    filter_upwards [hb] with y hy
    rw [norm_inv, Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ M⁻¹).trans hy.1)]
    exact inv_le_of_inv_le₀ hM hy.1
  have key : averageBound η b r z ≤ C * (1 + Rn.toReal) := by
    refine averageBound_le ⟨by positivity, fun ψ θ lam u p hψ hθ hu => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := isAdmissible_scaled hψ hr z
    have h1 := hW z η r σ θ lam b (residual η b r) (density η b r) (stream η b r) hr g.measurable
      g.norm_le g.sigma_mem hθ g.gauge hex hres u p hu.isH1 (fun φ hφ => ?_) _ a1 a2 a3 a4
    · have hum := hu.isH1.memLp.aestronglyMeasurable
      have h2 : avgNorm 2 z (3 * r) (fun x => u x / density η b r x) ≤
          avgNorm 4 z (3 * r) u * Rn := by
        have : ENNReal.HolderTriple 4 4 2 := ⟨by
          rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
        have h3 := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
          (μ := squareMeasure z (3 * r)) (hρm.smul_measure _) (hum.smul_measure _)
        refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq (mul_comm _ _)))
        rw [avgNorm]
        congr 1
        funext x
        rw [Pi.smul_apply', smul_eq_mul, div_eq_mul_inv, mul_comm]
      have hU : avgNorm 4 z (3 * r) u ≠ ∞ :=
        ((Norms.memLp_squareMeasure_iff hl).2 (hu.isH1.memLp_four hl)).ne
      set U := avgNorm 4 z (3 * r) u
      have h4 := h1.trans (mul_le_mul_right (add_le_add_left h2 _) _)
      have h5 : ENNReal.ofReal C * (U * Rn + ENNReal.ofReal |lam|) =
          ENNReal.ofReal (C * (U.toReal * Rn.toReal + |lam|)) := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) (abs_nonneg _),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hU,
          ENNReal.ofReal_toReal hRfin]
      rw [h5, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
      have e : ∀ x, ⟪ψ (r⁻¹ • (x - z)), (η * u x) • b x⟫ =
          ⟪ψ (r⁻¹ • (x - z)), η • b x⟫ * u x := fun x => by
        simp only [inner_smul_right]; ring
      simp only [e]
      refine h4.trans ?_
      have h6 : 0 ≤ U.toReal := ENNReal.toReal_nonneg
      have h7 : 0 ≤ Rn.toReal := ENNReal.toReal_nonneg
      have h8 := abs_nonneg lam
      rw [mul_assoc]
      gcongr
      nlinarith [mul_nonneg h7 h8]
    · have h2 := hu.eqn φ hφ
      rw [integral_const_mul]
      calc _ = _ := integral_congr_ae (ae_of_all _ fun x => by ring)
        _ = _ := h2
        _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal key).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
    ENNReal.ofReal_one, ENNReal.ofReal_toReal hRfin]

/-- Markov's inequality for the norm of `ρ_r⁻¹`, §10.3. -/
lemma measure_inv_density_le (hC : Model.Continuous.Stmt)
    {μ : Measure Drift} [IsProbabilityMeasure μ] {η r g B : ℝ} (z : Plane) (hη : 0 < η)
    (hr : 0 < r) (hg : 0 < g)
    (h : ∀ y : Plane, ∫⁻ b : Drift, ENNReal.ofReal (density η b r y ^ (-4 : ℝ)) ∂μ ≤
      ENNReal.ofReal (g ^ (-B))) :
    μ {b : Drift | ENNReal.ofReal (g ^ (-((B + 1) / 4))) ≤
      avgNorm 4 z (3 * r) fun y => (density η b r y)⁻¹} ≤ ENNReal.ofReal g := by
  obtain ⟨C, hC1, hD⟩ := Gauge.Density.proof (η * r)
  have hpos : ∀ (b : Drift) y, 0 < density η b r y := fun b y =>
    lt_of_lt_of_le (by positivity) ((hD η r b hη.le hr le_rfl b.measurable_coe b.norm_value_le).2.1
      y).1
  have hcont : Continuous fun x : Drift × Plane => (density η x.1 r x.2)⁻¹ :=
    (hC η r hη.le hr).1.inv₀ fun q => (hpos q.1 q.2).ne'
  have h4 : ENNReal.ofReal 4 = 4 := by norm_num
  have h1 := lintegral_avgNorm_rpow_le (μ := μ) (q := 4) (l := 3 * r) (by norm_num) (by positivity)
    z (f := fun (b : Drift) y => (density η b r y)⁻¹) hcont (K := ENNReal.ofReal (g ^ (-B)))
    fun y => by
      refine (lintegral_mono fun b => le_of_eq ?_).trans (h y)
      rw [Real.enorm_eq_ofReal (inv_pos.2 (hpos b y)).le,
        ENNReal.ofReal_rpow_of_nonneg (inv_pos.2 (hpos b y)).le (by norm_num),
        Real.inv_rpow (hpos b y).le, Real.rpow_neg (hpos b y).le]
  have hm := measurable_avgNorm_rpow (q := 4) (l := 3 * r) (by norm_num) (by positivity) z
    (f := fun (b : Drift) y => (density η b r y)⁻¹) hcont
  rw [h4] at h1 hm
  have h2 := mul_meas_ge_le_lintegral hm (ENNReal.ofReal (g ^ (-(B + 1)))) (μ := μ)
  have h3 : {b : Drift | ENNReal.ofReal (g ^ (-((B + 1) / 4))) ≤
      avgNorm 4 z (3 * r) fun y => (density η b r y)⁻¹} ⊆ {b : Drift |
        ENNReal.ofReal (g ^ (-(B + 1))) ≤
          (avgNorm 4 z (3 * r) fun y => (density η b r y)⁻¹) ^ (4 : ℝ)} := fun b hb => by
    have := ENNReal.rpow_le_rpow hb (by norm_num : (0 : ℝ) ≤ 4)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hg.le] at this
    rw [mem_ofPred_eq]
    convert this using 3
    ring
  have h5 : ENNReal.ofReal (g ^ (B + 1)) * ENNReal.ofReal (g ^ (-(B + 1))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hg]; simp
  calc _ ≤ _ := measure_mono h3
    _ = ENNReal.ofReal (g ^ (B + 1)) * (ENNReal.ofReal (g ^ (-(B + 1))) * μ {b : Drift |
        ENNReal.ofReal (g ^ (-(B + 1))) ≤
          (avgNorm 4 z (3 * r) fun y => (density η b r y)⁻¹) ^ (4 : ℝ)}) := by
        rw [← mul_assoc, h5, one_mul]
    _ ≤ ENNReal.ofReal (g ^ (B + 1)) * ENNReal.ofReal (g ^ (-B)) := by gcongr; exact h2.trans h1
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hg]; simp

end DensAv

open DensAv

/-- `u.s910.goodM`, (10.13), §10.3. -/
theorem Density.GoodAverage.proof_of (hP : Good.Probability.Stmt)
    (hL : Density.PointLower.Stmt) (hC : Model.Continuous.Stmt) : Density.GoodAverage.Stmt := by
  intro μ _ Q hQ
  obtain ⟨C₀, δ₀, hC₀, hδ₀, hdet⟩ :=
    exists_averageBound_le Good.OfGood.proof Good.WeightedDrift.proof
  obtain ⟨C₁, hC₁, hP⟩ := hP
  obtain ⟨P₁, hP⟩ := hP μ Q hQ
  obtain ⟨B, P₂, hB, hL⟩ := hL μ Q hQ 4 (by norm_num)
  refine ⟨(B + 1) / 4 + 1, C₁ * 9 + 1, max (max P₁ P₂) 1, by positivity, fun Cst P hCst hPP => ?_⟩
  have hP1 : 1 ≤ P := (le_max_right _ _).trans hPP
  obtain ⟨e₁, he₁, h₁⟩ := hP Cst P hCst
    (((le_max_left _ _).trans (le_max_left _ _)).trans hPP)
  obtain ⟨e₂, he₂, h₂⟩ := hL Cst P hCst
    (((le_max_right _ _).trans (le_max_left _ _)).trans hPP)
  obtain ⟨D, hDdef⟩ : ∃ D, D = C₁ * Cst * 3 ^ (9 / 8 : ℝ) * √P := ⟨_, rfl⟩
  obtain ⟨e₃, he₃, h₃⟩ := exists_eta_of_eventually
    (((eventually_log_pow_mul_rpow_le D 1 (by norm_num : (1 / 4 : ℝ) < 1 / 2)).and
      (eventually_const_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 4)
        (lt_min hδ₀ one_pos))).and
      ((eventually_absorb (2 * C₀) (lt_add_one ((B + 1) / 4))).and (eventually_le one_pos)))
    hQ.nondegenerate
  refine ⟨min e₁ (min e₂ e₃), by positivity, fun η hη R hR hI r hr z => ?_⟩
  have hr0 : 0 < r := by linarith [hr.1]
  have hg := coupling_pos hη.1 hQ.nondegenerate r
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h₃ η
    ⟨hη.1, hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ r
  set g := coupling η Q r with hgdef
  set δ := C₁ * Cst * (3 * r / r) ^ (9 / 8 : ℝ) * √(P * g) * Real.log g⁻¹ with hδ
  have hδ' : δ ≤ min δ₀ 1 := by
    refine le_trans (le_of_eq ?_) (k1.trans (by simpa using k2))
    rw [hδ, hDdef, mul_div_cancel_right₀ _ hr0.ne', Real.sqrt_mul (by linarith),
      Real.sqrt_eq_rpow g, pow_one]
    ring
  have p1 := h₁ η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ R hR hI r (3 * r) δ z hr (by linarith) hδ
    (hδ'.trans (min_le_right _ _))
  have p2 := measure_inv_density_le hC (μ := μ) (B := B) z hη.1 hr0 hg fun y =>
    h₂ η ⟨hη.1, hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ R hR hI r
      ⟨hr.1, by linarith [hr.2]⟩ y
  have hsub : {b : Drift | g ^ (-((B + 1) / 4 + 1)) < averageBound η b r z} ⊆
      {b | ¬IsGoodSquare η (runningDiffusivity μ η r) r δ b z (3 * r)} ∪
      {b : Drift | ENNReal.ofReal (g ^ (-((B + 1) / 4))) ≤
        avgNorm 4 z (3 * r) fun y => (density η b r y)⁻¹} := by
    intro b hb
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have hc1 := not_not.1 hc1
    rw [mem_ofPred_eq, not_le] at hc2
    replace hc2 := hc2.le
    have h5 := hdet η _ r δ b z (hδ'.trans (min_le_left _ _)) hc1
    have hone : 1 ≤ g ^ (-((B + 1) / 4)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg k4 (by linarith)
    have h6 : ENNReal.ofReal (averageBound η b r z) ≤
        ENNReal.ofReal (g ^ (-((B + 1) / 4 + 1))) := by
      refine h5.trans (le_trans ?_ (ENNReal.ofReal_le_ofReal k3))
      calc _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal (g ^ (-((B + 1) / 4))) +
            ENNReal.ofReal (g ^ (-((B + 1) / 4)))) := by
            gcongr
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal hone
        _ = _ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul hC₀.le]
            congr 1; ring
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
    exact absurd hb (not_lt.2 h6)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C₁ * 9 * g) + ENNReal.ofReal g := by
        refine add_le_add (p1.trans (ENNReal.ofReal_le_ofReal ?_)) p2
        rw [mul_div_cancel_right₀ _ hr0.ne']
        have : g ^ P ≤ g ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hg k4 hP1
        rw [Real.rpow_one] at this
        calc _ ≤ C₁ * 3 ^ 2 * g := by gcongr
          _ = _ := by norm_num
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) hg.le]
        congr 1; ring

end PlanarDrift
