module

public import PlanarDrift.Proofs.Density.LogOctave.Tools
public import PlanarDrift.Proofs.Density.Octave.Fields
public import PlanarDrift.Proofs.Closing.Density1
public import PlanarDrift.Proofs.Closing.Elliptic1
public import PlanarDrift.Proofs.Closing.Excess1
public import PlanarDrift.Proofs.Closing.Model1
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The core of the proof of Lemma 9.1, §9.1, for one drift: the equation of the
quotient `ζ` is tested with the potential of the octave, and `(ρ_ℓ - 1) ζ` with the two weights. The
square has the centre `z` and the side `16 s`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.LogOctave

/-- The quotient `ζ` with the gradient `p` in the square of side `16 s`, (9.5), §9.1,
with `d` for `δ` and `ε` for `C g^{1/6}`. -/
structure IsFlat (η ℓ σ d ε s : ℝ) (b : Drift) (z : Plane) (ζ : Plane → ℝ) (p : Plane → Plane) :
    Prop where
  eta_pos : 0 < η
  length_pos : 0 < ℓ
  scale_pos : 0 < s
  sigma_mem : σ ∈ Icc (1 / 2 : ℝ) 2
  d_nonneg : 0 ≤ d
  eps_nonneg : 0 ≤ ε
  eps_le : ε ≤ 1
  holder_le : holderNorm (1 / 8) z (16 * s) (residual η b ℓ) ≤ ENNReal.ofReal (d / s)
  isH1 : IsH1 (openSquare z (16 * s)) ζ p
  eqn : IsQuotientSol (openSquare z (16 * s)) (density η b ℓ) (stream η b ℓ) (residual η b ℓ)
    0 0 0 ζ p
  close : ∀ y ∈ openSquare z (16 * s), |ζ y - 1| ≤ ε
  grad : ENNReal.ofReal (16 * s) * negNorm (1 / 10) z (16 * s) p ≤ ENNReal.ofReal ε
  defect : ENNReal.ofReal (16 * s) * negNorm (1 / 10) z (16 * s)
    (fun y => flux (density η b ℓ) (-stream η b ℓ) p y - σ • p y) ≤ ENNReal.ofReal (d * ε)

variable {η ℓ σ d ε s : ℝ} {b : Drift} {z a : Plane} {ζ : Plane → ℝ} {p : Plane → Plane}

lemma IsFlat.norm_residual_le (h : IsFlat η ℓ σ d ε s b z ζ p) {y : Plane}
    (hy : y ∈ openSquare z (16 * s)) : ‖residual η b ℓ y‖ ≤ d / s := by
  have hs := h.scale_pos
  exact (Norms.holderNorm_bounds (by positivity) (div_nonneg h.d_nonneg hs.le) h.holder_le).1 y hy

lemma continuous_residual (hη : 0 < η) (hℓ : 0 < ℓ) (b : Drift) : Continuous (residual η b ℓ) := by
  obtain ⟨C, h⟩ := Gauge.Residual.proof (η * ℓ)
  exact (h η ℓ b hη.le hℓ le_rfl b.measurable_coe b.norm_value_le).1.continuous

lemma continuous_density (hη : 0 < η) (hℓ : 0 < ℓ) (b : Drift) : Continuous (density η b ℓ) := by
  obtain ⟨C, -, h⟩ := Gauge.Density.proof (η * ℓ)
  exact (h η ℓ b hη.le hℓ le_rfl b.measurable_coe b.norm_value_le).1

lemma density_pos (hη : 0 < η) (hℓ : 0 < ℓ) (b : Drift) (y : Plane) : 0 < density η b ℓ y := by
  obtain ⟨C, hC, h⟩ := Gauge.Density.proof (η * ℓ)
  exact (inv_pos.2 (one_pos.trans_le hC)).trans_le
    ((h η ℓ b hη.le hℓ le_rfl b.measurable_coe b.norm_value_le).2.1 y).1

lemma memLp_square {E : Type*} [NormedAddCommGroup E] {f : Plane → E} (hf : Continuous f)
    (z : Plane) (l : ℝ) : MemLp f 2 (volume.restrict (openSquare z l)) := by
  obtain ⟨M, hM⟩ := ((Spaces.isBounded_openSquare z l).isCompact_closure.image_of_continuousOn
    hf.continuousOn).isBounded.exists_norm_le
  have : IsFiniteMeasure (volume.restrict (openSquare z l)) := Spaces.isFiniteMeasure_openSquare z l
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  exact ae_restrict_of_forall_mem (Spaces.isOpen_openSquare z l).measurableSet fun x hx =>
    hM _ ⟨x, subset_closure hx, rfl⟩

/-- The linear term is at most `C d`, §9.1. -/
theorem exists_term_le : ∃ C : ℝ, 0 < C ∧ ∀ (η ℓ σ d s : ℝ) (b : Drift) (z a : Plane), 0 < s →
    0 ≤ d → σ ∈ Icc (1 / 2 : ℝ) 2 →
    holderNorm (1 / 8) z (16 * s) (residual η b ℓ) ≤ ENNReal.ofReal (d / s) → ‖a - z‖ ≤ s →
    |-(σ⁻¹ * ∫ x, ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫)| ≤ C * d := by
  obtain ⟨C, hC1, hC⟩ := DensOctave.exists_bumps Density.Ring.proof
  have hC0 : 0 < C := one_pos.trans_le hC1
  refine ⟨2 * (256 * C), by positivity, fun η ℓ σ d s b z a hs hd hσ1 he ha => ?_⟩
  have hσ : 0 < σ := by linarith [hσ1.1]
  have hσ2 : σ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hσ two_pos]; linarith [hσ1.1]
  have hb := (hC s hs).1
  have hsub : closedBall a (2 * s) ⊆ openSquare z (16 * s) :=
    closedBall_subset_square (by linarith)
  have hbd := (Norms.holderNorm_bounds (by positivity) (div_nonneg hd hs.le) he).1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openSquare z (16 * s))
    fun x hx => by
      rw [hb.grad_zero_of _ (not_le.1 fun h => hx (hsub (by
        rwa [mem_closedBall, dist_eq_norm]))), inner_zero_right],
    abs_neg, abs_mul, abs_of_pos (inv_pos.2 hσ)]
  calc _ ≤ 2 * (d / s * (C / s ^ 1) * (16 * s) ^ 2) := by
        gcongr
        exact abs_setIntegral_le (by positivity) fun x hx =>
          (abs_real_inner_le_norm _ _).trans (mul_le_mul (hbd x hx) (hb.grad_le _)
            (norm_nonneg _) (by positivity))
    _ = _ := by field_simp; ring

/-- The equation tested with the potential, §9.1. -/
theorem exists_linear : ∃ C : ℝ, 0 < C ∧ ∀ (η ℓ σ d ε s : ℝ) (b : Drift) (z a : Plane)
    (ζ : Plane → ℝ) (p : Plane → Plane), IsFlat η ℓ σ d ε s b z ζ p → ‖a - z‖ ≤ s →
    |(∫ x in openSquare z (16 * s), ζ x * ringDensity s (x - a)) -
        (∫ x in openSquare z (16 * s), ζ x * ringDensity (2 * s) (x - a)) -
        -(σ⁻¹ * ∫ x, ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫)| ≤ C * d * ε := by
  obtain ⟨C, hC1, hC⟩ := DensOctave.exists_bumps Density.Ring.proof
  obtain ⟨A, hA, hP⟩ := HarmonicSq.exists_posNorm_lipschitz
  have hC0 : 0 < C := one_pos.trans_le hC1
  refine ⟨2 * (256 * C + 16 * (A * (17 * C))), by positivity, ?_⟩
  intro η ℓ σ d ε s b z a ζ p h ha
  have hs := h.scale_pos
  have hd := h.d_nonneg
  have hε := h.eps_nonneg
  have hσ : 0 < σ := by linarith [h.sigma_mem.1]
  have hσ2 : σ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hσ two_pos]; linarith [h.sigma_mem.1]
  set Q := openSquare z (16 * s) with hQ
  have hQo : IsOpen Q := Spaces.isOpen_openSquare z _
  have hb := (hC s hs).1
  have hφ : IsTest Q fun y => ringPotential s (y - a) :=
    isTest_shift hb (closedBall_subset_square (by linarith))
  have hgr : ∇ (fun y => ringPotential s (y - a)) = fun y => ∇ (ringPotential s) (y - a) :=
    funext fun y => DensOctave.gradient_comp_sub _ a y
  have hφg : MemLp (fun y => ∇ (ringPotential s) (y - a)) 2 (volume.restrict Q) :=
    hgr ▸ hφ.memLp_gradient 2 _
  have h0 (x : Plane) (hx : x ∉ Q) : ∇ (ringPotential s) (x - a) = 0 := by
    rw [← DensOctave.gradient_comp_sub]; exact hφ.gradient_eq_zero_of_notMem hx
  have hre : MemLp (residual η b ℓ) 2 (volume.restrict Q) :=
    memLp_square (continuous_residual h.eta_pos h.length_pos b) z _
  have hρ := continuous_density h.eta_pos h.length_pos b
  have hZ : ∫ x, ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫ =
      ∫ x in Q, ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [h0 x hx, inner_zero_right]).symm
  rw [hZ]
  have hin (x : Plane) (hx : x ∈ Q) :
      |⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫| ≤ d / s * (C / s ^ 1) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (h.norm_residual_le hx) (hb.grad_le _)
      (norm_nonneg _) (by positivity))
  set I := ∫ x in Q, ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫ with hI
  -- the error with `(ζ - 1) 𝐞`
  have b2 : |∫ x in Q, (ζ x - 1) * ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫| ≤
      256 * C * d * ε := by
    refine (abs_setIntegral_le (M := ε * (d / s * (C / s ^ 1))) (by positivity)
      fun x hx => ?_).trans_eq ?_
    · rw [abs_mul]
      exact mul_le_mul (h.close x hx) (hin x hx) (abs_nonneg _) hε
    · field_simp; ring
  -- the error with the defect of the flux
  have b3 : |∫ x in Q, ⟪flux (density η b ℓ) (-stream η b ℓ) p x - σ • p x,
      ∇ (ringPotential s) (x - a)⟫| ≤ 16 * (A * (17 * C)) * d * ε := by
    have h1 := hP z (16 * s) (C / s ^ 1) (C / s ^ 2) (fun y => ∇ (ringPotential s) (y - a))
      (by positivity) (by positivity) (by positivity) (fun x _ => hb.grad_le _)
      fun x _ y _ => by simpa using hb.grad_sub_le (x - a) (y - a)
    refine (abs_integral_inner_le (by positivity) (by positivity) (by positivity)
      h.defect h1).trans_eq ?_
    field_simp; ring
  -- the equation
  have e1 := h.eqn _ hφ
  simp only [hgr] at e1
  have hζe : Integrable (fun x => ζ x * ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫)
      (volume.restrict Q) := by
    have hbd : MemLp (fun x => ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫) 2
        (volume.restrict Q) :=
      memLp_square ((continuous_residual h.eta_pos h.length_pos b).inner
        (hgr ▸ hφ.continuous_gradient)) z _
    exact h.isH1.memLp.integrable_mul hbd
  have hinn : Integrable (fun x => ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫)
      (volume.restrict Q) := Norms.integrable_inner hre hφg
  have e2 : ∫ x in Q, ⟪flux (density η b ℓ) (-stream η b ℓ) p x, ∇ (ringPotential s) (x - a)⟫ =
      -(∫ x in Q, (ζ x - 1) * ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫) - I := by
    rw [e1, ← integral_neg, hI, ← integral_sub (by
      refine (hζe.sub hinn).neg.congr (.of_forall fun x => ?_)
      simp only [Pi.neg_apply, Pi.sub_apply]; ring) hinn]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.zero_apply, add_zero, real_inner_smul_left]
    ring
  have hfl : MemLp (flux (density η b ℓ) (-stream η b ℓ) p) 2 (volume.restrict Q) :=
    (Excess.LocalGauge.proof η ℓ b h.eta_pos h.length_pos z (16 * s) (by positivity)).isCoeff.neg
      |>.memLp_flux h.isH1.gradMemLp
  have e3 : ∫ x in Q, ⟪p x, ∇ (ringPotential s) (x - a)⟫ =
      (∫ x in Q, ζ x * ringDensity s (x - a)) - ∫ x in Q, ζ x * ringDensity (2 * s) (x - a) := by
    have e := integral_inner_gradient h.isH1 hφ
    simp only [hgr] at e
    have i1 (t : ℝ) (ht : 0 < t) : Integrable (fun x => ζ x * ringDensity t (x - a))
        (volume.restrict Q) := h.isH1.memLp.integrable_mul
      (((hC t ht).2.isTest_comp_sub a).memLp 2 _)
    rw [e, ← integral_sub (i1 s hs) (i1 (2 * s) (by positivity))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hr := (Density.Ring.proof.1 s hs).2.2.2.2.2.2.2.2.2 (x - a)
    have hdv : divergence (fun y => ∇ (ringPotential s) (y - a)) x =
        divergence (∇ (ringPotential s)) (x - a) := by
      simp only [divergence]
      rw [fderiv_comp_sub]
    simp only
    rw [hdv, hr]; ring
  have e4 : ∫ x in Q, ⟪flux (density η b ℓ) (-stream η b ℓ) p x - σ • p x,
      ∇ (ringPotential s) (x - a)⟫ =
      (∫ x in Q, ⟪flux (density η b ℓ) (-stream η b ℓ) p x, ∇ (ringPotential s) (x - a)⟫) -
        σ * ∫ x in Q, ⟪p x, ∇ (ringPotential s) (x - a)⟫ := by
    rw [← integral_const_mul, ← integral_sub (Norms.integrable_inner hfl hφg)
      ((Norms.integrable_inner h.isH1.gradMemLp hφg).const_mul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_sub_left, real_inner_smul_left]
  rw [e4, e2, e3] at b3
  set J := (∫ x in Q, ζ x * ringDensity s (x - a)) - ∫ x in Q, ζ x * ringDensity (2 * s) (x - a)
  set T := ∫ x in Q, (ζ x - 1) * ⟪residual η b ℓ x, ∇ (ringPotential s) (x - a)⟫
  have e5 : J - -(σ⁻¹ * I) = σ⁻¹ * (-T - (-T - I - σ * J)) := by field_simp; ring
  rw [e5, abs_mul, abs_of_pos (inv_pos.2 hσ)]
  calc _ ≤ 2 * (256 * C * d * ε + 16 * (A * (17 * C)) * d * ε) := by
        gcongr
        refine (abs_sub _ _).trans (add_le_add ?_ b3)
        rwa [abs_neg]
    _ = _ := by ring

/-- The averages of `ζ` and of `(ρ_ℓ - 1) ζ`, §9.1. -/
theorem exists_average : ∃ C : ℝ, 0 < C ∧ ∀ (η ℓ σ d ε s : ℝ) (b : Drift) (z a : Plane)
    (ζ : Plane → ℝ) (p : Plane → Plane), IsFlat η ℓ σ d ε s b z ζ p → ‖a - z‖ ≤ s →
    ∀ t ∈ Icc s (2 * s),
    |(∫ x in openSquare z (16 * s), ζ x * ringDensity t (x - a)) - 1| ≤ ε ∧
    |∫ x in openSquare z (16 * s), (density η b ℓ x - 1) * (ringDensity t (x - a) * ζ x)| ≤
      C * d * (ℓ / s) ^ 2 := by
  obtain ⟨C, hC1, hC⟩ := DensOctave.exists_bumps Density.Ring.proof
  obtain ⟨A, hA, hP⟩ := exists_posNorm_scalar
  obtain ⟨B, hB, hpr⟩ := HarmonicSq.exists_products
  have hC0 : 0 < C := one_pos.trans_le hC1
  refine ⟨512 * C + 16 * (B * (A * (17 * C))), by positivity, ?_⟩
  intro η ℓ σ d ε s b z a ζ p h ha t ht
  have hs := h.scale_pos
  have hd := h.d_nonneg
  have hε := h.eps_nonneg
  have ht0 : 0 < t := hs.trans_le ht.1
  set Q := openSquare z (16 * s) with hQ
  have hQo : IsOpen Q := Spaces.isOpen_openSquare z _
  have hb := (hC t ht0).2
  have hring := Density.Ring.proof.1 t ht0
  have hψ : IsTest Q fun y => ringDensity t (y - a) :=
    isTest_shift hb (closedBall_subset_square (by linarith [ht.2]))
  have hgr : ∇ (fun y => ringDensity t (y - a)) = fun y => ∇ (ringDensity t) (y - a) :=
    funext fun y => DensOctave.gradient_comp_sub _ a y
  have hψi : Integrable (fun x => ringDensity t (x - a)) (volume.restrict Q) :=
    (hψ.continuous.integrable_of_hasCompactSupport hψ.compact).integrableOn
  have hζψ : Integrable (fun x => ζ x * ringDensity t (x - a)) (volume.restrict Q) :=
    h.isH1.memLp.integrable_mul (hψ.memLp 2 _)
  have hone : ∫ x in Q, ringDensity t (x - a) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hψ.eq_zero_of_notMem hx,
      integral_sub_right_eq_self (ringDensity t) a]
    exact hring.2.2.2.1
  constructor
  · have e : (∫ x in Q, ζ x * ringDensity t (x - a)) - 1 =
        ∫ x in Q, (ζ x * ringDensity t (x - a) - ringDensity t (x - a)) := by
      rw [integral_sub hζψ hψi, hone]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hψi.const_mul ε) ?_).trans_eq
      (by rw [integral_const_mul, hone, mul_one])
    refine ae_restrict_of_forall_mem hQo.measurableSet fun x hx => ?_
    rw [← sub_one_mul, norm_mul, Real.norm_of_nonneg (hring.2.1 _)]
    exact mul_le_mul_of_nonneg_right (h.close x hx) (hring.2.1 _)
  have hcut := Bg.H1Cutoff.proof Q hQo ζ p _ h.isH1 hψ
  simp only [hgr] at hcut
  rw [DensOctave.integral_residual_inner Gauge.Divergence.proof h.eta_pos.le h.length_pos b hcut]
  have hre : MemLp (residual η b ℓ) 2 (volume.restrict Q) :=
    memLp_square (continuous_residual h.eta_pos h.length_pos b) z _
  have hrc := continuous_residual h.eta_pos h.length_pos b
  have i1 : Integrable (fun x => ⟪p x, ringDensity t (x - a) • residual η b ℓ x⟫)
      (volume.restrict Q) :=
    Norms.integrable_inner h.isH1.gradMemLp (memLp_square (hψ.continuous.smul hrc) z _)
  have i2 : Integrable (fun x => ζ x * ⟪residual η b ℓ x, ∇ (ringDensity t) (x - a)⟫)
      (volume.restrict Q) :=
    h.isH1.memLp.integrable_mul
      (memLp_square (hrc.inner (hgr ▸ hψ.continuous_gradient)) z _)
  have e : ∫ x in Q, ⟪residual η b ℓ x, ringDensity t (x - a) • p x +
      ζ x • ∇ (ringDensity t) (x - a)⟫ =
      (∫ x in Q, ⟪p x, ringDensity t (x - a) • residual η b ℓ x⟫) +
        ∫ x in Q, ζ x * ⟪residual η b ℓ x, ∇ (ringDensity t) (x - a)⟫ := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm (p x)]
  have b1 : |∫ x in Q, ζ x * ⟪residual η b ℓ x, ∇ (ringDensity t) (x - a)⟫| ≤
      512 * C * d / s ^ 2 := by
    refine (abs_setIntegral_le (M := 2 * (d / s * (C / s ^ 3))) (by positivity)
      fun x hx => ?_).trans_eq ?_
    · rw [abs_mul]
      refine mul_le_mul ?_ ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (h.norm_residual_le hx) ((hb.grad_le _).trans ?_) (norm_nonneg _)
          (by positivity))) (abs_nonneg _) two_pos.le
      · have := abs_add_le (ζ x - 1) 1
        rw [sub_add_cancel, abs_one] at this
        linarith [h.close x hx, h.eps_le]
      · change C / t ^ 3 ≤ _
        gcongr; exact ht.1
    · field_simp; ring
  have b2 : |∫ x in Q, ⟪p x, ringDensity t (x - a) • residual η b ℓ x⟫| ≤
      16 * (B * (A * (17 * C))) * d / s ^ 2 := by
    have h1 := hP z (16 * s) (C / s ^ 2) (C / s ^ 3) (fun y => ringDensity t (y - a))
      (by positivity) (by positivity) (by positivity)
      (fun x => (hb.abs_le _).trans (by
        change C / t ^ 2 ≤ _
        gcongr; exact ht.1))
      fun x y => by
        have := DensOctave.norm_sub_le_of_fderiv hb.test.differentiable
          (fun x => (Basic.norm_gradient_eq _ x).symm.trans_le (hb.grad_le x)) (x - a) (y - a)
        rw [sub_sub_sub_cancel_right] at this
        refine this.trans ?_
        change C / t ^ 3 * _ ≤ _
        gcongr; exact ht.1
    have h2 := (hpr z (16 * s) (d / s) _ (by positivity) h.holder_le).1
      fun y => ringDensity t (y - a)
    have h3 := h2.trans (mul_le_mul_right h1 _)
    rw [← ENNReal.ofReal_mul (by positivity)] at h3
    refine (abs_integral_inner_le (by positivity) hε (by positivity) h.grad h3).trans ?_
    calc _ ≤ 16 * s * (1 * (B * (d / s) * (A * (C / s ^ 2 + 16 * s * (C / s ^ 3))))) := by
          gcongr; exact h.eps_le
      _ = _ := by field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ℓ)]
  calc _ ≤ ℓ ^ 2 * (16 * (B * (A * (17 * C))) * d / s ^ 2 + 512 * C * d / s ^ 2) := by
        gcongr; exact (abs_add_le _ _).trans (add_le_add b2 b1)
    _ = _ := by field_simp; ring

end PlanarDrift.LogOctave
