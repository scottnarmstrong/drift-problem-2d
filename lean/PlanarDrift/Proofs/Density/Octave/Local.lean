module

public import PlanarDrift.Proofs.Density.Octave.ExpInt
public import PlanarDrift.Proofs.Density.Octave.Fields
public import PlanarDrift.Proofs.Density.Octave.Params
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Density.Octave

/-! Target `Density.OctaveLocal.Stmt`, the localized variable of Lemma 9.2, §9.1, from
(9.7). `exists_localized` is the form of (9.7) which is also used for the decay of the
covariance, §9.1. -/

public section

open MeasureTheory Set Metric ProbabilityTheory Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensOctave

lemma gradient_const_mul_apply {f : Plane → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (x : Plane) :
    ∇ (fun y => c * f y) x = c • ∇ f x := by
  rw [gradient_eq_toDual, gradient_eq_toDual, fderiv_const_mul (hf x), map_smul]

lemma dist_lt_of_mem_square {z p y : Plane} {l : ℝ} (hp : p ∈ openSquare z l)
    (hy : y ∈ openSquare z l) : dist y p < 2 * l := by
  have h (i : Fin 2) : |(y - p) i| < l := by
    calc _ = |(y i - z i) - (p i - z i)| := by rw [PiLp.sub_apply]; congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ < _ := by linarith [hp i, hy i]
  have hl : 0 < l := (abs_nonneg _).trans_lt (h 0)
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' (by positivity),
    Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [h 0, h 1, abs_nonneg ((y - p) 0), abs_nonneg ((y - p) 1)]

/-- (9.7) for a function whose gradient lives in a closed subset `S` of a disk: the integral
against the residual is close to a variable which is determined by the drift near `S`. -/
lemma exists_localized (hK : Density.Kill.Stmt) (μ : Measure Drift) [IsProbabilityMeasure μ] {Q : ℝ}
    (hμ : IsDriftLaw μ Q) : ∃ C c P₀ : ℝ, 0 ≤ C ∧ 0 < c ∧ UnderInduction μ Q P₀ fun _ _ η R =>
      ∀ ℓ ∈ Icc 1 (2 * R), ∀ n : ℝ, 1 ≤ n → ∀ (f : Plane → ℝ) (M ρ : ℝ) (a : Plane)
        (S U : Set Plane), IsTest univ f → 0 < M → (∀ x, |f x| ≤ M) → 0 ≤ ρ → IsClosed S →
        (∀ y, ∇ f y ≠ 0 → y ∈ S) → S ⊆ closedBall a ρ → IsOpen U →
        (∀ y ∈ S, ball y (6 * n * ℓ) ⊆ U) →
        ∃ Z' : Drift → ℝ, Measurable[Drift.sigma U] Z' ∧
          eLpNorm (fun b : Drift => (∫ x, ⟪residual η b ℓ x, ∇ f x⟫) - Z' b) 2 μ ≤
            ENNReal.ofReal (C * M * (ℓ ^ 2)⁻¹ * (ρ ^ 2 + ℓ ^ 2) * Real.exp (-(c * n))) := by
  obtain ⟨C, c, P₀, hc, h⟩ := hK.1 μ Q hμ
  obtain ⟨K, hK0, hK1⟩ := exists_kill_integral hc
  refine ⟨|C| * K, c / 2, P₀, by positivity, by positivity, h.mono le_rfl ?_⟩
  intro Cst P η R _ hη _ hX ℓ hℓ n hn f M ρ a S U hf hM hfM hρ hS hfS hSa hU hSU
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ.1
  have hd : Differentiable ℝ f := hf.differentiable
  by_cases h0 : ∀ y, ∇ f y = 0
  · refine ⟨fun _ => 0, measurable_const, ?_⟩
    simp [h0]
  push Not at h0
  obtain ⟨y₀, hy₀⟩ := h0
  set F : Plane → ℝ := fun x => M⁻¹ * f x with hF
  have hFg (x : Plane) : ∇ F x = M⁻¹ • ∇ f x := gradient_const_mul_apply hd _ x
  have hF1 : IsTest univ F :=
    ⟨contDiff_const.mul hf.contDiff, hf.compact.mul_left, subset_univ _⟩
  have hFM (x : Plane) : |F x| ≤ 1 := by
    rw [hF, abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM, mul_one]
    exact hfM x
  have hT : tsupport (∇ F) ⊆ S := closure_minimal (fun y hy => hfS y fun h => hy (by
    rw [hFg, h, smul_zero])) hS
  have hTn : (tsupport (∇ F)).Nonempty := ⟨y₀, subset_closure (by
    rw [Function.mem_support, hFg]; exact smul_ne_zero (inv_ne_zero hM.ne') hy₀)⟩
  have hm := hK.2 η ℓ n F U hℓ0 hn hF1 hU fun x ⟨p, hp, hpT⟩ y hy => hSU p (hT hpT) (by
    rw [mem_ball]
    refine (dist_lt_of_mem_square hp hy).trans_le ?_
    nlinarith)
  refine ⟨fun b => -(M * ((ℓ ^ 2)⁻¹ * ∫ x, localIncrement η b ℓ n F x)),
    ((hm.const_mul _).const_mul _).neg, ?_⟩
  have e (b : Drift) : (∫ x, ⟪residual η b ℓ x, ∇ f x⟫) -
      -(M * ((ℓ ^ 2)⁻¹ * ∫ x, localIncrement η b ℓ n F x)) =
      (-M) • (-(∫ x, ⟪residual η b ℓ x, ∇ F x⟫) - (ℓ ^ 2)⁻¹ * ∫ x, localIncrement η b ℓ n F x) := by
    simp only [hFg, inner_smul_right, integral_const_mul, smul_eq_mul]
    field_simp
    ring
  simp only [e]
  have e2 := eLpNorm_const_smul (-M) (fun b : Drift => -(∫ x, ⟪residual η b ℓ x, ∇ F x⟫) -
    (ℓ ^ 2)⁻¹ * ∫ x, localIncrement η b ℓ n F x) 2 μ
  refine e2.le.trans ?_
  rw [enorm_neg, Real.enorm_eq_ofReal hM.le]
  calc _ ≤ ENNReal.ofReal M * (ENNReal.ofReal (|C| * (ℓ ^ 2)⁻¹) *
        ENNReal.ofReal (K * (ρ ^ 2 + ℓ ^ 2) * Real.exp (-(c / 2 * n)))) := by
        gcongr
        refine (hX ℓ hℓ n hn F hF1 hFM).trans ?_
        gcongr
        · exact le_abs_self C
        · exact hK1 ℓ ρ n a _ hℓ0 hρ (by linarith) hTn (hT.trans hSa)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

lemma lintegral_sq_eq_eLpNorm {μ : Measure Drift} {f : Drift → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ b, ENNReal.ofReal (f b ^ 2) ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_two_sq hf]
  refine lintegral_congr fun b => ?_
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]

/-- Lemma 9.2, the localized variable, §9.1. -/
theorem _root_.PlanarDrift.Density.OctaveLocal.proof_of (hK : Density.Kill.Stmt)
    (hR : Density.Ring.Stmt) (hF : Flow.Running.Stmt) (hC : Model.Continuous.Stmt) :
    Density.OctaveLocal.Stmt := by
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨C, c, P₁, hC0, hc, h1⟩ := exists_localized hK μ hμ
  obtain ⟨P₂, h2⟩ := exists_flow hF hμ
  obtain ⟨B, hB, hb⟩ := exists_bumps hR
  -- the choice `n = (8/c) log g⁻¹` and what is small
  have h3 : UnderInduction μ Q P₁ fun _ _ η _ => ∀ r, 0 < coupling η Q r ∧ (coupling η Q r ≤ 1 ∧
      c / 8 ≤ Real.log (coupling η Q r)⁻¹ ∧
      96 * (8 / c) * Real.log (coupling η Q r)⁻¹ ^ 1 * coupling η Q r ^ (1 / 20 : ℝ) ≤
        coupling η Q r ^ (0 : ℝ) ∧
      34 * C * B * coupling η Q r ^ (79 / 10 : ℝ) ≤ coupling η Q r ^ (3 : ℝ)) :=
    .of_eventually hQ ((eventually_le one_pos).and ((eventually_le_log_inv _).and
      ((eventually_log_pow_mul_rpow_le _ 1 (by norm_num)).and
        (eventually_const_mul_rpow_le_rpow _ (by norm_num)))))
  refine ⟨max P₁ (max P₂ P₁), (h1.and (h2.and h3)).mono le_rfl ?_⟩
  intro Cst P η R _ hη hR1 ⟨hX, hY, hg⟩ ℓ K s ho a
  obtain ⟨hg0, hg1, hlog, hlog2, hpow⟩ := hg ℓ
  obtain ⟨hℓ, hK2, hs⟩ := octave_bounds hη hQ hg1 ho
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ.1
  have hā := (hY ℓ hℓ).1
  set g := coupling η Q ℓ
  set n := 8 / c * Real.log g⁻¹ with hn
  have hn1 : 1 ≤ n := by
    rw [hn, div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  have hnK : 48 * n ≤ K := by
    refine le_trans ?_ ho.factor.1
    rw [Real.rpow_neg hg0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rw [pow_one, Real.rpow_zero] at hlog2
    linarith
  have hexp : Real.exp (-(c * n)) = g ^ (8 : ℝ) := by
    rw [hn, Real.rpow_def_of_pos hg0, Real.log_inv]
    congr 1
    field_simp
  obtain ⟨b1, -⟩ := hb s hs
  have hd := b1.test.differentiable
  have hg2 (y : Plane) : ∇ (fun x => ringPotential s (x - a)) y = ∇ (ringPotential s) (y - a) :=
    gradient_comp_sub _ a y
  have hopen : IsOpen (annulus a (s / 4) (3 * s)) :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  obtain ⟨Z, hZ, hZ2⟩ := hX ℓ ⟨hℓ.1, by linarith [hℓ.2]⟩ n hn1 (fun x => ringPotential s (x - a)) B
    (2 * s) a (closedBall a (2 * s) \ ball a (s / 2)) (annulus a (s / 4) (3 * s))
    (b1.isTest_comp_sub a) (by linarith) (fun x => by simpa using b1.abs_le (x - a))
    (by positivity) (isClosed_closedBall.sdiff isOpen_ball) (fun y hy => by
      rw [hg2] at hy
      refine ⟨?_, fun h => hy (gradient_ringPotential_eq_zero hR hs (by
        rwa [mem_ball, dist_eq_norm] at h))⟩
      rw [mem_closedBall, dist_eq_norm]
      by_contra h
      exact hy (b1.grad_zero_of _ (not_le.1 h))) sdiff_subset
    hopen (fun y hy z hz => by
      have h1 := mem_closedBall.1 hy.1
      have h2 := not_lt.1 fun h => hy.2 (mem_ball.2 h)
      have h3 := mem_ball.1 hz
      have h4 : 6 * n * ℓ ≤ s / 8 := by rw [ho.eq]; nlinarith
      have h5 := dist_triangle z y a
      have h6 := dist_triangle_left y a z
      constructor <;> linarith)
  simp only [hg2] at hZ2
  refine ⟨fun b => -((runningDiffusivity μ η ℓ)⁻¹ * Z b), (hZ.const_mul _).neg, ?_⟩
  have hZ' : Measurable Z := hZ.mono (Drift.sigma_le hopen.measurableSet) le_rfl
  have hI := stronglyMeasurable_pairing hC hη.le hℓ0
    (b1.continuous_grad.comp (continuous_sub_right a))
  have e (b : Drift) : octaveTerm μ η ℓ s a b - -((runningDiffusivity μ η ℓ)⁻¹ * Z b) =
      (-(runningDiffusivity μ η ℓ)⁻¹) •
        ((∫ x, ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫) - Z b) := by
    rw [octaveTerm, smul_eq_mul]; ring
  simp only [e]
  have h6 := lintegral_sq_eq_eLpNorm (μ := μ) (f := fun b : Drift =>
    (-(runningDiffusivity μ η ℓ)⁻¹) •
      ((∫ x, ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫) - Z b))
    ((hI.measurable.sub hZ').const_mul (-(runningDiffusivity μ η ℓ)⁻¹)).aestronglyMeasurable
  have h5 : eLpNorm (fun b : Drift => (-(runningDiffusivity μ η ℓ)⁻¹) •
      ((∫ x, ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫) - Z b)) 2 μ ≤
      ENNReal.ofReal (g ^ 3) := by
    refine (eLpNorm_const_smul (-(runningDiffusivity μ η ℓ)⁻¹) (fun b : Drift =>
      (∫ x, ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫) - Z b) 2 μ).le.trans ?_
    have hā0 : 0 < runningDiffusivity μ η ℓ := by linarith [hā.1]
    rw [enorm_neg, Real.enorm_eq_ofReal (by positivity)]
    refine (mul_le_mul_right hZ2 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), hexp]
    refine ENNReal.ofReal_le_ofReal ?_
    have hK3 : K ^ 2 ≤ 4 * g ^ (-(1 / 10) : ℝ) := by
      calc K ^ 2 ≤ (2 * g ^ (-(1 / 20) : ℝ)) ^ 2 := by
            gcongr
            exact ho.factor.2
        _ = _ := by
            rw [mul_pow, ← Real.rpow_natCast (g ^ _), ← Real.rpow_mul hg0.le]; norm_num
    have hg3 : 1 ≤ g ^ (-(1 / 10) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg1 (by norm_num)
    have hā2 : (runningDiffusivity μ η ℓ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hā0 two_pos]; linarith [hā.1]
    calc _ = (runningDiffusivity μ η ℓ)⁻¹ * (C * B * (4 * K ^ 2 + 1) * g ^ (8 : ℝ)) := by
          rw [ho.eq]; field_simp
          ring
      _ ≤ 2 * (C * B * (17 * g ^ (-(1 / 10) : ℝ)) * g ^ (8 : ℝ)) := by gcongr; linarith
      _ = 34 * C * B * g ^ (79 / 10 : ℝ) := by
          rw [show (79 / 10 : ℝ) = -(1 / 10) + 8 by norm_num, Real.rpow_add hg0]; ring
      _ ≤ g ^ (3 : ℝ) := hpow
      _ = g ^ 3 := by rw [← Real.rpow_natCast]; norm_num
  calc _ ≤ ENNReal.ofReal (g ^ 3) ^ 2 := h6.le.trans (by gcongr)
    _ = _ := by rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul]

end PlanarDrift.DensOctave
