module

public import PlanarDrift.Proofs.Density.Octave.AvgCov
public import PlanarDrift.Proofs.Density.Octave.ExpInt
public import PlanarDrift.Proofs.Density.Octave.Moments
public import PlanarDrift.Proofs.Density.Octave.Ring
public import PlanarDrift.Proofs.Model.SetupSpace
public import PlanarDrift.Statements.Model.Continuity
public import PlanarDrift.Statements.Model.Covariance

/-! The function `γ = smearedCov μ η ℓ` of §9.1: it is the integral of the averaged covariances of
the components of `𝐞_ℓ` against derivatives of `ψ_ℓ`. So its integral is zero, and its second
moments are `-2 η² Q_ℓ |ξ|²`, which is `γ̂(ξ) = η² Q_ℓ |ξ|² + O(|ξ|⁴)`, §9.1. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensOctave

/-- What the proofs use about `Υ` and `γ`. -/
structure SmearFacts (μ : Measure Drift) (η ℓ : ℝ) : Prop where
  measurable : Measurable (Function.uncurry fun (b : Drift) y => smearedDivergence η b ℓ y)
  bounded : ∃ M : ℝ, ∀ (b : Drift) y, |smearedDivergence η b ℓ y| ≤ M
  periodic : ∀ (k : Fin 2 → ℤ) p q,
    cov[fun b : Drift => smearedDivergence η b ℓ (p + latticePoint k),
        fun b : Drift => smearedDivergence η b ℓ (q + latticePoint k); μ] =
      cov[fun b : Drift => smearedDivergence η b ℓ p, fun b : Drift => smearedDivergence η b ℓ q; μ]
  integrable : Integrable (smearedCov μ η ℓ)
  integral_eq_zero : ∫ z, smearedCov μ η ℓ z = 0
  integrable_sq : ∀ ξ : Plane, Integrable fun z => ⟪ξ, z⟫ ^ 2 * smearedCov μ η ℓ z
  integral_sq : ∀ ξ : Plane, ∫ z, ⟪ξ, z⟫ ^ 2 * smearedCov μ η ℓ z =
    -2 * (η ^ 2 * runningStrength μ η ℓ * ‖ξ‖ ^ 2)

lemma smearedCov_eq_avgCov (μ : Measure Drift) (η ℓ : ℝ) : smearedCov μ η ℓ =
    avgCov μ (fun (b : Drift) y => smearedDivergence η b ℓ y)
      fun (b : Drift) y => smearedDivergence η b ℓ y := rfl

/-- `γ` is even, §9.1. -/
lemma SmearFacts.even {μ : Measure Drift} {η ℓ : ℝ}
    (h : SmearFacts μ η ℓ) (z : Plane) : smearedCov μ η ℓ (-z) = smearedCov μ η ℓ z := by
  rw [smearedCov, smearedCov]
  have h1 := setIntegral_unitCell_add
    (m := fun y => cov[fun b : Drift => smearedDivergence η b ℓ y,
      fun b : Drift => smearedDivergence η b ℓ (y + -z); μ]) (fun k y => by
      have := h.periodic k y (y + -z)
      rw [← this]
      congr 3
      funext b
      congr 1
      abel) z
  rw [← h1]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [add_neg_cancel_right]
  exact covariance_comm _ _

section bump

variable {ψ : Plane → ℝ} (hψ : IsTest univ ψ)
include hψ

lemma continuous_grad_apply (i : Fin 2) : Continuous fun u => ∇ ψ u i :=
  (by fun_prop : Continuous fun y : Plane => y i).comp hψ.continuous_gradient

lemma integrable_grad_apply (i : Fin 2) : Integrable fun u => ∇ ψ u i :=
  (continuous_grad_apply hψ i).integrable_of_hasCompactSupport
    (hψ.hasCompactSupport_gradient.comp_left (g := fun y : Plane => y i) rfl)

lemma integral_mul_grad_apply {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) :
    ∫ u, f u * ∇ ψ u i = -∫ u, fderiv ℝ f u (EuclideanSpace.single i 1) * ψ u := by
  have hc : Continuous fun u => fderiv ℝ f u (EuclideanSpace.single i 1) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : (fun u => ∇ ψ u i) = fun u => fderiv ℝ ψ u (EuclideanSpace.single i 1) :=
    funext fun u => Spaces.gradient_apply ψ u i
  have h2 := hψ.hasCompactSupport_fderiv_apply (EuclideanSpace.single i 1)
  have h3 := hψ.continuous_fderiv_apply (EuclideanSpace.single i 1)
  have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := f) (g := ψ) (v := EuclideanSpace.single i 1)
    ((hc.mul hψ.continuous).integrable_of_hasCompactSupport hψ.compact.mul_left)
    ((hf.continuous.mul h3).integrable_of_hasCompactSupport h2.mul_left)
    ((hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψ.compact.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hψ.differentiable x)
  simp only [fun u => congrFun h1 u]
  exact h4

lemma integral_grad_apply (i : Fin 2) : ∫ u, ∇ ψ u i = 0 := by
  simpa using integral_mul_grad_apply hψ (f := fun _ => 1) contDiff_const i

lemma integral_inner_mul_grad_apply (h1 : ∫ u, ψ u = 1) (ξ : Plane) (i : Fin 2) :
    ∫ u, ⟪ξ, u⟫ * ∇ ψ u i = -ξ i := by
  rw [integral_mul_grad_apply hψ (f := fun u => ⟪ξ, u⟫) (innerSL ℝ ξ).contDiff i]
  have e (u : Plane) : fderiv ℝ (fun u : Plane => ⟪ξ, u⟫) u (EuclideanSpace.single i 1) = ξ i := by
    have : HasFDerivAt (fun u : Plane => ⟪ξ, u⟫) (innerSL ℝ ξ) u := (innerSL ℝ ξ).hasFDerivAt
    rw [this.fderiv, innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp
  simp only [e]
  rw [integral_const_mul, h1, mul_one]

end bump

/-- `Υ` in components. -/
lemma smearedDivergence_eq {η ℓ : ℝ} {b : Drift} (hc : Continuous (residual η b ℓ))
    (hψ : IsTest univ (ringDensity ℓ)) (y : Plane) : smearedDivergence η b ℓ y =
      ∑ i, ∫ x, residual η b ℓ x i * ∇ (ringDensity ℓ) (y - x) i := by
  rw [smearedDivergence, ← integral_finsetSum]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro i _
    have h1 : HasCompactSupport fun x => ∇ (ringDensity ℓ) (y - x) i :=
      (hψ.hasCompactSupport_gradient.comp_left (g := fun y : Plane => y i) rfl).comp_homeomorph
        (Homeomorph.subLeft y)
    exact (((by fun_prop : Continuous fun y : Plane => y i).comp hc).mul
      ((continuous_grad_apply hψ i).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport h1.mul_left

/-- The facts on `γ`. -/
lemma smearFacts (hR : Density.Ring.Stmt) (hC : Model.Continuous.Stmt) (hG : Gauge.Residual.Stmt)
    (hP : Covariance.Pointwise.Stmt) (hV : Covariance.Stmt) {μ : Measure Drift}
    [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q) {η ℓ : ℝ} (hη : 0 ≤ η) (hℓ : 0 < ℓ) :
    SmearFacts μ η ℓ := by
  obtain ⟨B, hB, hb⟩ := exists_bumps hR
  obtain ⟨-, b2⟩ := hb ℓ hℓ
  have hψ := b2.test
  have h1ψ : ∫ u, ringDensity ℓ u = 1 := (hR.1 ℓ hℓ).2.2.2.1
  obtain ⟨Cr, hCr⟩ := hG (η * ℓ)
  have hres (b : Drift) := hCr η ℓ b hη hℓ le_rfl b.measurable_coe b.norm_value_le
  have hc (b : Drift) : Continuous (residual η b ℓ) := (hres b).1.continuous
  have hbd (b : Drift) (x : Plane) : ‖residual η b ℓ x‖ ≤ Cr * η := ((hres b).2.1 x).1
  have hbdi (i : Fin 2) (b : Drift) (x : Plane) : |residual η b ℓ x i| ≤ Cr * η :=
    (PiLp.norm_apply_le _ i).trans (hbd b x)
  have hjc : Continuous fun q : Drift × Plane => residual η q.1 ℓ q.2 := (hC η ℓ hη hℓ).2.1
  let X : Fin 2 → Drift → Plane → ℝ := fun i b x => residual η b ℓ x i
  have hXm (i : Fin 2) : Measurable (Function.uncurry (X i)) :=
    ((by fun_prop : Continuous fun y : Plane => y i).comp hjc).measurable
  let v : Fin 2 → Plane → ℝ := fun i u => ∇ (ringDensity ℓ) u i
  have hvc (i : Fin 2) : Continuous (v i) := continuous_grad_apply hψ i
  have hvi (i : Fin 2) : Integrable (v i) := integrable_grad_apply hψ i
  have hv0 (i : Fin 2) (y : Plane) (hy : ℓ < ‖y‖) : v i y = 0 := by
    simp only [v, b2.grad_zero_of y hy]; rfl
  let Γ : Fin 2 → Fin 2 → Plane → ℝ := fun i j => avgCov μ (X i) (X j)
  have hΓm (i j : Fin 2) : Measurable (Γ i j) := measurable_avgCov (hXm i) (hXm j)
  obtain ⟨Cp, c, hc0, hp⟩ := hP (η * ℓ)
  have hp' := hp μ Q η ℓ hμ hη hℓ le_rfl
  have hper (i j : Fin 2) (k : Fin 2 → ℤ) (p q : Plane) :
      cov[fun b => X i b (p + latticePoint k), fun b => X j b (q + latticePoint k); μ] =
        cov[fun b => X i b p, fun b => X j b q; μ] := ((hp' i j p q).2.2 k).1
  -- the averaged covariances decay
  have hΓd (i j : Fin 2) (w : Plane) : |Γ i j w| ≤
      |Cp| * η ^ 2 * Real.exp (c / ℓ) * Real.exp (-(c * (‖w‖ / ℓ))) := by
    refine abs_avgCov_le fun y => ((hp' i j y (y + w)).1).trans ?_
    rw [dist_self_add_right, mul_assoc _ (Real.exp _), ← Real.exp_add]
    have e : -(c * (‖w‖ - 1) / ℓ) = c / ℓ + -(c * (‖w‖ / ℓ)) := by ring
    rw [e]
    gcongr
    exact le_abs_self Cp
  have hΓi (i j : Fin 2) : Integrable fun w => (1 + ‖w‖) ^ 2 * Γ i j w := by
    obtain ⟨_, -, k0⟩ := exists_exp_moment 0 hc0
    obtain ⟨_, -, k2⟩ := exists_exp_moment 2 hc0
    refine ((((k0 ℓ hℓ).1.add (k2 ℓ hℓ).1).const_mul
      (2 * (|Cp| * η ^ 2 * Real.exp (c / ℓ))))).mono'
      (((by fun_prop : Continuous fun w : Plane => (1 + ‖w‖) ^ 2).measurable.mul
        (hΓm i j)).aestronglyMeasurable) (.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (2 * (1 + ‖w‖ ^ 2)) * (|Cp| * η ^ 2 * Real.exp (c / ℓ) *
          Real.exp (-(c * (‖w‖ / ℓ)))) := by
          gcongr
          · nlinarith [sq_nonneg (1 - ‖w‖)]
          · exact hΓd i j w
      _ = _ := by simp only [Pi.add_apply]; ring
  -- `Υ` in components
  have hΥ (b : Drift) (y : Plane) : smearedDivergence η b ℓ y =
      ∑ i, ∫ x, X i b x * v i (-(x - y)) := by
    simp only [neg_sub]
    exact smearedDivergence_eq (hc b) hψ y
  have hXp (i : Fin 2) (b : Drift) (x : Plane) : |X i b x| ≤ Cr * η := hbdi i b x
  have hCr0 : 0 ≤ Cr * η := (abs_nonneg _).trans (hXp 0 0 0)
  have hcomp (i : Fin 2) (b : Drift) (y : Plane) :
      |∫ x, X i b x * v i (-(x - y))| ≤ Cr * η * ∫ u, |v i u| := by
    have h2 : Integrable fun x => Cr * η * |v i (y - x)| :=
      ((hvi i).comp_sub_left y).abs.const_mul _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le h2 (.of_forall fun x => ?_)).trans ?_
    · rw [neg_sub, norm_mul]
      gcongr
      · exact hXp i b x
      · exact le_rfl
    · rw [integral_const_mul, integral_sub_left_eq_self (fun u => |v i u|)]
  have hΥm (i : Fin 2) : Measurable fun q : Drift × Plane =>
      ∫ x, X i q.1 x * v i (-(x - q.2)) := by
    have h2 : Measurable fun p : (Drift × Plane) × Plane => X i p.1.1 p.2 * v i (-(p.2 - p.1.2)) :=
      ((hXm i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((hvc i).measurable.comp (measurable_snd.sub (measurable_snd.comp measurable_fst)).neg)
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable
  have hYm : Measurable (Function.uncurry fun (b : Drift) y => smearedDivergence η b ℓ y) := by
    have e : (Function.uncurry fun (b : Drift) y => smearedDivergence η b ℓ y) =
        fun q => ∑ i, ∫ x, X i q.1 x * v i (-(x - q.2)) := by
      funext q; exact hΥ q.1 q.2
    rw [e]
    exact Finset.measurable_fun_sum _ fun i _ => hΥm i
  have hLp (i : Fin 2) (y : Plane) : MemLp (fun b : Drift => ∫ x, X i b x * v i (-(x - y))) 2 μ :=
    MemLp.of_bound ((hΥm i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable _
      (.of_forall fun b => hcomp i b y)
  -- the covariance of `Υ` at two points
  have hcov (y z : Plane) : cov[fun b : Drift => smearedDivergence η b ℓ y,
      fun b : Drift => smearedDivergence η b ℓ (y + z); μ] =
      ∑ i, ∑ j, cov[fun b => ∫ x, X i b x * v i (-(x - y)),
        fun b => ∫ x, X j b x * v j (z - (x - y)); μ] := by
    have e1 : (fun b : Drift => smearedDivergence η b ℓ y) =
        fun b => ∑ i, ∫ x, X i b x * v i (-(x - y)) := funext fun b => hΥ b y
    have e2 : (fun b : Drift => smearedDivergence η b ℓ (y + z)) =
        fun b => ∑ i, ∫ x, X i b x * v i (-(x - (y + z))) := funext fun b => hΥ b (y + z)
    rw [e1, e2, covariance_fun_sum_fun_sum (fun i => hLp i y) fun i => hLp i (y + z)]
    have e3 (x : Plane) : -(x - (y + z)) = z - (x - y) := by abel
    simp only [e3]
  have hg (i : Fin 2) : Measurable fun p => v i (-p) := (hvc i).measurable.comp measurable_neg
  have hh (j : Fin 2) (z : Plane) : Measurable fun q => v j (z - q) :=
    (hvc j).measurable.comp (measurable_const.sub measurable_id)
  have hgi (i : Fin 2) : Integrable fun p => v i (-p) := (hvi i).comp_neg
  have hhi (j : Fin 2) (z : Plane) : Integrable fun q => v j (z - q) := (hvi j).comp_sub_left z
  have hcm (i j : Fin 2) (z : Plane) : Measurable fun y : Plane =>
      cov[fun b => ∫ x, X i b x * v i (-(x - y)),
        fun b => ∫ x, X j b x * v j (z - (x - y)); μ] := by
    have h2 := (measurable_cov (μ := μ)
      (X := fun b y => ∫ x, X i b x * v i (-(x - y)))
      (Y := fun b y => ∫ x, X j b x * v j (-(x - y)))
      (hΥm i) (hΥm j)).comp (measurable_id.prodMk (measurable_id.add_const z))
    refine (congrArg Measurable ?_).mp h2
    funext y
    have e3 (x : Plane) : -(x - (y + z)) = z - (x - y) := by abel
    simp only [Function.comp, id, e3]
  have hγ : smearedCov μ η ℓ = fun z => ∑ i, ∑ j, smear (v i) (v j) (Γ i j) z := by
    funext z
    have hint (i j : Fin 2) : Integrable (fun y : Plane =>
        cov[fun b => ∫ x, X i b x * v i (-(x - y)), fun b => ∫ x, X j b x * v j (z - (x - y)); μ])
        (volume.restrict unitCell) := by
      set M := Cr * η * ((∫ u, |v i u|) + ∫ u, |v j u|)
      refine Integrable.of_bound (hcm i j z).aestronglyMeasurable ((2 * M) ^ 2)
        (.of_forall fun y => abs_cov_le_sq (fun b => (hcomp i b y).trans ?_) fun b => ?_)
      · exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)) hCr0
      · have e3 (x : Plane) : z - (x - y) = -(x - (y + z)) := by abel
        simp only [e3]
        exact (hcomp j b (y + z)).trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _)) hCr0)
    rw [smearedCov]
    simp only [hcov]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_cov_pairing (hXm i) (hXm j) (hXp i) (hXp j) (hper i j) (hg i) (hh j z) (hgi i)
      (hhi j z)
  have hz (i : Fin 2) : ∫ u, v i u = 0 := integral_grad_apply hψ i
  have z1 (i j : Fin 2) := integral_smear_eq_zero (hvc i).measurable (hvc j).measurable (hΓm i j)
    (hvi i) (hvi j) (hv0 i) (hv0 j) hℓ.le (hΓi i j) (hz j)
  have z2 (ξ : Plane) (i j : Fin 2) := integral_inner_sq_smear (hvc i).measurable (hvc j).measurable
    (hΓm i j) (hvi i) (hvi j) (hv0 i) (hv0 j) hℓ.le (hΓi i j) (hz i) (hz j) ξ
  have hΓ1 (i j : Fin 2) : ∫ w, Γ i j w = if i = j then η ^ 2 * runningStrength μ η ℓ else 0 :=
    (hV μ Q η ℓ hμ hη hℓ).2 i j
  refine ⟨hYm, ⟨∑ i, Cr * η * ∫ u, |v i u|, fun b y => ?_⟩, fun k p q => ?_, ?_, ?_, fun ξ => ?_,
    fun ξ => ?_⟩
  · rw [hΥ]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hcomp i b y)
  · have h2 := hcov p (q - p)
    have h3 := hcov (p + latticePoint k) (q - p)
    rw [show p + (q - p) = q by abel] at h2
    rw [show p + latticePoint k + (q - p) = q + latticePoint k by abel] at h3
    rw [h2, h3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [cov_pairing (hXm i) (hXm j) (hXp i) (hXp j) (hg i) (hh j _) (hgi i) (hhi j _),
      cov_pairing (hXm i) (hXm j) (hXp i) (hXp j) (hg i) (hh j _) (hgi i) (hhi j _)]
    simp only [← add_assoc, hper]
  · rw [hγ]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (z1 i j).1
  · rw [hγ, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (z1 i j).1]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (z1 i j).1]
    exact Finset.sum_eq_zero fun j _ => (z1 i j).2
  · rw [hγ]
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (z2 ξ i j).1
  · rw [hγ]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (z2 ξ i j).1]
    simp only [fun i => integral_finsetSum Finset.univ fun j _ => (z2 ξ i j).1, (z2 ξ _ _).2, hΓ1]
    have e4 (i : Fin 2) : ∫ u, ⟪ξ, u⟫ * v i u = -ξ i := integral_inner_mul_grad_apply hψ h1ψ ξ i
    simp only [e4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp
    ring

end PlanarDrift.DensOctave
