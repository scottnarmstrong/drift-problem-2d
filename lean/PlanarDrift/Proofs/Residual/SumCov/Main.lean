module

public import PlanarDrift.Proofs.Residual.SumCov.Cell
public import PlanarDrift.Proofs.Residual.Params.SmallPower
public import PlanarDrift.Statements.Flow.Main
public import PlanarDrift.Statements.Model.Covariance
public import PlanarDrift.Proofs.Closing.Model1

/-! `u.CU.sumcov`, `Residual.SumCov.Stmt`, Step 2 of the proof of Lemma 11.8, §11.4: the
sum of all covariances of the variables `ξ̃_z` converges absolutely and is `η² Q_{r₀}`, by
Lemma 3.2 and `∑_z 𝓑(ω_z p) = p`, used twice; and `η² Q_{r₀} = 4π ā_{r₀}² ĝ_{r₀} ≤ C g` by
p.flow. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace LatticeCov

variable {S : Scales} {M : ℝ}

/-- The covariances of the components of `𝐞_{r₀}` at two points. -/
noncomputable def resCov (S : Scales) (i j : Fin 2) (q : Plane × Plane) : ℝ :=
  cov[fun b : Drift => residual S.η b S.r₀ q.1 i, fun b : Drift => residual S.η b S.r₀ q.2 j; S.μ]

/-- The function `β` of §11.4, for `𝐞_{r₀}` before the change of units. -/
noncomputable def beta (S : Scales) (i j : Fin 2) (x : Plane) : ℝ := ∫ z, resCov S i j (x, x + z)

lemma cov_trueField (S : Scales) (i j : Fin 2) (x y : Plane) :
    cov[fun b : Drift => S.trueField b x i, fun b : Drift => S.trueField b y j; S.μ] =
      S.r₀ ^ 2 * resCov S i j (S.r₀ • x, S.r₀ • y) := by
  have e (b : Drift) (x : Plane) (i : Fin 2) :
      S.trueField b x i = S.r₀ * residual S.η b S.r₀ (S.r₀ • x) i := by
    simp [Scales.trueField, rescale]
  simp only [e, covariance_const_mul_left, covariance_const_mul_right, resCov]
  ring

/-- What Lemma 3.2 and `u.model.cov.decay` say about these covariances. -/
structure CovFacts (S : Scales) (K k : ℝ) : Prop where
  k_pos : 0 < k
  cont : ∀ i j, Continuous (resCov S i j)
  bound : ∀ i j x y, |resCov S i j (x, y)| ≤ K * Real.exp (-(k * ‖y - x‖))
  periodic : ∀ i j x y (w : Fin 2 → ℤ),
    resCov S i j (x + latticePoint w, y + latticePoint w) = resCov S i j (x, y)
  mean : ∀ i j, ∫ x in unitCell, beta S i j x =
    if i = j then S.η ^ 2 * runningStrength S.μ S.η S.r₀ else 0

lemma exists_covFacts (hC : Model.Continuous.Stmt) (hV : Covariance.Stmt)
    (hP : Covariance.Pointwise.Stmt) (hμ : IsDriftLaw S.μ S.Q) (hη : 0 ≤ S.η) (hr : 0 < S.r₀) :
    ∃ K k, CovFacts S K k := by
  obtain ⟨C₀, c, hc, h⟩ := hP (S.η * S.r₀)
  have h := h S.μ S.Q S.η S.r₀ hμ hη hr le_rfl
  obtain ⟨hI, hQ⟩ := hV S.μ S.Q S.η S.r₀ hμ hη hr
  obtain ⟨C₁, hb⟩ := Gauge.Residual.proof (S.η * S.r₀)
  refine ⟨C₀ * S.η ^ 2 * Real.exp (c / S.r₀), c / S.r₀, div_pos hc hr, fun i j => ?_,
    fun i j x y => ?_, fun i j x y w => ((h i j x y).2.2 w).1, fun i j => ?_⟩
  · exact continuous_cov (F := fun b : Drift => residual S.η b S.r₀) (hC S.η S.r₀ hη hr).2.1
      (M := C₁ * S.η) (fun b y => ((hb S.η S.r₀ b hη hr le_rfl b.measurable_coe
        b.norm_value_le).2.1 y).1) i j
  · refine (h i j x y).1.trans_eq ?_
    rw [mul_assoc (C₀ * S.η ^ 2), ← Real.exp_add, dist_comm, dist_eq_norm]
    congr 2
    ring
  · rw [← hQ i j]
    exact (integral_integral_swap (hI i j)).symm

variable {K k : ℝ}

lemma CovFacts.continuous_beta (F : CovFacts S K k) (i j : Fin 2) : Continuous (beta S i j) := by
  have hc := F.cont i j
  refine continuous_of_dominated (bound := fun z => K * Real.exp (-(k * ‖z‖))) (fun x => ?_)
    (fun x => .of_forall fun z => ?_) ((GaugeLemmas.integrable_exp F.k_pos).const_mul K)
    (.of_forall fun z => by fun_prop)
  · exact (by fun_prop : Continuous fun z => resCov S i j (x, x + z)).aestronglyMeasurable
  · simpa using F.bound i j x (x + z)

lemma CovFacts.beta_periodic (F : CovFacts S K k) (i j : Fin 2) (w : Fin 2 → ℤ) (x : Plane) :
    beta S i j (x + latticePoint w) = beta S i j x := by
  unfold beta
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [add_right_comm x (latticePoint w) z, F.periodic]

/-- The change of units: the integral of the covariance over the second point. -/
lemma integral_resCov (S : Scales) (hr : 0 < S.r₀) (i j : Fin 2) (x : Plane) :
    ∫ y, S.r₀ ^ 2 * resCov S i j (S.r₀ • x, S.r₀ • y) = beta S i j (S.r₀ • x) := by
  rw [integral_const_mul,
    Measure.integral_comp_smul volume (fun y => resCov S i j (S.r₀ • x, y)) S.r₀,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]
  exact (integral_add_left_eq_self _ _).symm

/-- "It turns the integral over the plane into one over a period", §11.4. -/
lemma CovFacts.integral_cellOp_mul (F : CovFacts S K k) {ω : Plane → ℝ} (hω : IsLatticeProfile ω)
    (hσ : S.σ ∈ Icc (1 / 2 : ℝ) 2) (hr : 0 < S.r₀) (p : Plane) (i j : Fin 2) :
    ∫ x, cellOp S.σ ω p x i * beta S i j (S.r₀ • x) =
      p i * if i = j then S.η ^ 2 * runningStrength S.μ S.η S.r₀ else 0 := by
  have hu : Continuous fun x => cellOp S.σ ω p x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_cellOp hω hσ p)
  have hB := F.continuous_beta i j
  have h := LeadingB.integral_unfold hu (ρ := 2)
    (fun x hx => norm_le_of_cellOp (σ := S.σ) hω p fun h => hx (by simp [h]))
    (finsum_cellOp hω hσ p · i) (m := fun x => beta S i j (S.r₀ • x))
    (by fun_prop : Continuous fun x => beta S i j (S.r₀ • x)).locallyIntegrable fun w x => by
      obtain ⟨w', hw'⟩ := LeadingB.r₀_smul_latticePoint S w
      rw [smul_add, hw', F.beta_periodic]
  simp only [smul_eq_mul] at h
  rw [h, ← F.mean i j]
  congr 1
  have hn : (0 : ℝ) < (⌊S.g ^ (1 / 10 : ℝ) * S.r⌋₊ : ℝ) := hr
  exact setIntegral_unitCell_smul hB (F.beta_periodic i j) (by exact_mod_cast hn)

/-- §11.4: the sum of the covariances is `η² Q_{r₀}`. -/
lemma CovFacts.hasSum (F : CovFacts S K k) (T : LeadingB.TrueFacts S M) {ω : Plane → ℝ}
    (hω : IsLatticeProfile ω) (hr : 0 < S.r₀) {p : Plane} (hp : ‖p‖ = 1) :
    HasSum (fun z => cov[S.trueCell ω p 0, S.trueCell ω p z; S.μ])
      (S.η ^ 2 * runningStrength S.μ S.η S.r₀) := by
  have hu := continuous_cellOp hω T.sigma p
  have hcs := hasCompactSupport_cellOp hω S.σ p
  have hui := hu.integrable_of_hasCompactSupport (μ := volume) hcs
  obtain ⟨D, hD⟩ := hcs.exists_bound_of_continuous hu
  have hc (i : Fin 2) : Continuous fun x => cellOp S.σ ω p x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu
  have hi (i : Fin 2) : Integrable fun x => cellOp S.σ ω p x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hui
  have hDi (i : Fin 2) (x : Plane) : |cellOp S.σ ω p x i| ≤ D :=
    (PiLp.norm_apply_le _ i).trans (hD x)
  have hG : Integrable fun y : Plane => S.r₀ ^ 2 * (K * Real.exp (-(k * S.r₀ * ‖y‖))) :=
    ((GaugeLemmas.integrable_exp (mul_pos F.k_pos hr)).const_mul K).const_mul _
  have hcc (i j : Fin 2) : Continuous fun q : Plane × Plane =>
      S.r₀ ^ 2 * resCov S i j (S.r₀ • q.1, S.r₀ • q.2) := by
    have := F.cont i j
    fun_prop
  have hcG (i j : Fin 2) (x y : Plane) : |S.r₀ ^ 2 * resCov S i j (S.r₀ • x, S.r₀ • y)| ≤
      S.r₀ ^ 2 * (K * Real.exp (-(k * S.r₀ * ‖y - x‖))) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < S.r₀ ^ 2)]
    refine mul_le_mul_of_nonneg_left ((F.bound i j _ _).trans_eq ?_) (by positivity)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, mul_assoc]
  have hterm (i j : Fin 2) (z : Fin 2 → ℤ) := integrable_term (hc i) (hi i) (hc j) (hDi j) hG
    (hcc i j) (hcG i j) (latticePoint z)
  have hs (i j : Fin 2) := LatticeCov.hasSum_integral (hc i) (hi i) (hc j) (ρ := 2) (by norm_num)
    (fun x hx => norm_le_of_cellOp (σ := S.σ) hω p fun h => hx (by simp [h])) (hDi j)
    (finsum_cellOp hω T.sigma p · j) hG (hcc i j) (hcG i j)
  have e (z : Fin 2 → ℤ) : cov[S.trueCell ω p 0, S.trueCell ω p z; S.μ] =
      ∑ i, ∑ j, ∫ q : Plane × Plane, cellOp S.σ ω p q.1 i *
        cellOp S.σ ω p (q.2 - latticePoint z) j *
          (S.r₀ ^ 2 * resCov S i j (S.r₀ • q.1, S.r₀ • q.2)) := by
    rw [cov_trueCell T hω p z]
    simp only [cov_trueField]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j z]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hterm i j z
  have hv : ∑ i : Fin 2, ∑ j : Fin 2, p j * (∫ x, cellOp S.σ ω p x i *
      ∫ y, S.r₀ ^ 2 * resCov S i j (S.r₀ • x, S.r₀ • y)) =
      S.η ^ 2 * runningStrength S.μ S.η S.r₀ := by
    simp only [integral_resCov S hr, F.integral_cellOp_mul hω T.sigma hr]
    have h1 : p 0 ^ 2 + p 1 ^ 2 = 1 := by
      have := EuclideanSpace.real_norm_sq_eq p
      rw [hp, Fin.sum_univ_two] at this
      linarith
    simp only [Fin.sum_univ_two, Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false,
      mul_zero, add_zero, zero_add]
    linear_combination (S.η ^ 2 * runningStrength S.μ S.η S.r₀) * h1
  simp only [e]
  rw [← hv]
  exact hasSum_sum fun i _ => hasSum_sum fun j _ => hs i j

/-! ### The size of the sum -/

private lemma strength_le {C g x a q : ℝ} (hg : 0 < g) (hx : C * g ^ (1 / 10 : ℝ) ≤ 1 / 2)
    (ha : a ∈ Icc (1 / 2 : ℝ) 2) (hq : x = q / (4 * Real.pi * a ^ 2))
    (h : |x⁻¹ - g⁻¹| ≤ C * g ^ (-(9 / 10) : ℝ)) : q ≤ 32 * Real.pi * g := by
  have hp := Real.pi_pos
  have ha0 : 0 < a := by linarith [ha.1]
  have e1 : C * g ^ (-(9 / 10) : ℝ) ≤ (2 * g)⁻¹ := by
    calc C * g ^ (-(9 / 10) : ℝ) = C * g ^ (1 / 10 : ℝ) * g⁻¹ := by
          rw [mul_assoc, ← Real.rpow_neg_one g, ← Real.rpow_add hg]; norm_num
      _ ≤ 1 / 2 * g⁻¹ := by gcongr
      _ = _ := by rw [mul_inv]; norm_num
  have e2 : (2 * g)⁻¹ ≤ x⁻¹ := by
    have h3 := (abs_le.1 (h.trans e1)).1
    have : g⁻¹ = 2 * (2 * g)⁻¹ := by rw [mul_inv]; ring
    linarith
  have e3 : 0 < x := inv_pos.1 ((by positivity : 0 < (2 * g)⁻¹).trans_le e2)
  have e4 : x ≤ 2 * g := (inv_le_inv₀ (by positivity) e3).1 e2
  have e5 : q = x * (4 * Real.pi * a ^ 2) := by
    rw [hq, div_mul_cancel₀ _ (by positivity)]
  rw [e5]
  calc _ ≤ 2 * g * (4 * Real.pi * 2 ^ 2) := by gcongr; exact ha.2
    _ = _ := by ring

/-- `η² Q_{r₀} = 4π ā_{r₀}² ĝ_{r₀} ≤ C g`, §11.4, by p.flow. -/
lemma standing_strength (hF : Flow.Running.Stmt) (hpar : Residual.Params.Stmt)
    {μ : Measure Drift} [IsProbabilityMeasure μ] {Q : ℝ} (hμ : IsDriftLaw μ Q) {A : ℝ}
    (hA : 100 ≤ A) : Standing μ Q A fun S _ => LeadingB.Numbers S 1 ∧
      S.η ^ 2 * runningStrength S.μ S.η S.r₀ ≤ 64 * Real.pi * S.g := by
  obtain ⟨C, P₁, hF⟩ := hF μ Q hμ
  set K := max 2 (2 * (2 * max C 0) ^ 10) with hK
  have hK1 : 1 ≤ K := one_le_two.trans (le_max_left _ _)
  obtain ⟨P₂, hN⟩ := LeadingB.standing_and
    (LeadingB.standing_numbers Residual.SmallPower.proof hpar hμ le_rfl hA)
    (LeadingB.standing_numbers Residual.SmallPower.proof hpar hμ hK1 hA)
  refine ⟨max P₁ P₂, fun Cst P hCst hP => ?_⟩
  obtain ⟨e₁, he₁, hF⟩ := hF Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨L, e₂, hL, he₂, hN⟩ := hN Cst P hCst ((le_max_right _ _).trans hP)
  refine ⟨L, min e₁ e₂, hL, lt_min he₁ he₂, fun η hη R hR hI r hr => ?_⟩
  obtain ⟨hN1, hNK⟩ := hN η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ R hR hI r hr
  refine ⟨hN1, ?_⟩
  have hF := hF η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ _ hN1.one_le_r₀ hN1.ind
  set S : Scales := ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩
  have hg := coupling_pos hη.1 hμ.nondegenerate S.r₀
  have hg2 : coupling η Q S.r₀ ≤ 2 * S.g := hN1.coupling_le
  have hsm : (2 * max C 0) ^ 10 * coupling η Q S.r₀ ≤ 1 := by
    have h1 : 2 * (2 * max C 0) ^ 10 * S.g ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hN1.g_pos.le).trans hNK.small
    calc _ ≤ (2 * max C 0) ^ 10 * (2 * S.g) := by gcongr
      _ = 2 * (2 * max C 0) ^ 10 * S.g := by ring
      _ ≤ 1 := h1
  have hle : coupling η Q S.r₀ ≤ 1 :=
    hg2.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hN1.g_pos.le).trans hNK.small)
  have h1 := hF S.r₀ S.r₀ hN1.one_le_r₀ le_rfl
    (le_mul_of_one_le_left (by linarith [hN1.one_le_r₀])
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hle (by norm_num)))
  have hx : C * coupling η Q S.r₀ ^ (1 / 10 : ℝ) ≤ 1 / 2 := by
    have h2 : 2 * max C 0 * coupling η Q S.r₀ ^ (1 / 10 : ℝ) ≤ 1 := by
      refine (pow_le_one_iff_of_nonneg (n := 10) (by positivity) (by norm_num)).1 ?_
      rw [mul_pow, ← Real.rpow_natCast (coupling η Q S.r₀ ^ (1 / 10 : ℝ)), ← Real.rpow_mul hg.le]
      norm_num
      exact hsm
    have h3 : C * coupling η Q S.r₀ ^ (1 / 10 : ℝ) ≤ max C 0 * coupling η Q S.r₀ ^ (1 / 10 : ℝ) :=
      by gcongr; exact le_max_left _ _
    linarith
  have h2 := strength_le hg hx hN1.sigma rfl h1.2.1
  have hp := Real.pi_pos
  calc _ ≤ 32 * Real.pi * coupling η Q S.r₀ := h2
    _ ≤ 32 * Real.pi * (2 * S.g) := by gcongr
    _ = _ := by ring

end LatticeCov

open LatticeCov in
/-- `u.CU.sumcov`, §11.4. -/
theorem Residual.SumCov.proof_of (hC : Model.Continuous.Stmt) (hV : Covariance.Stmt)
    (hP : Covariance.Pointwise.Stmt) (hF : Flow.Running.Stmt) (hpar : Residual.Params.Stmt) :
    Residual.SumCov.Stmt := by
  intro ω hω μ _ Q hμ
  refine ⟨64 * Real.pi, 100, fun A hA => ?_⟩
  refine LeadingB.standing_mono hμ (standing_strength hF hpar hμ hA) ?_
  rintro S - - hS ⟨hN, hle⟩ p hp
  have hr : 0 < S.r₀ := one_pos.trans_le hN.one_le_r₀
  obtain ⟨M, T⟩ := LeadingB.exists_trueFacts hC Gauge.Residual.proof hN.eta_mem.1.le hr hN.sigma
  obtain ⟨K, k, F⟩ := exists_covFacts hC hV hP hS hN.eta_mem.1.le hr
  exact ⟨F.hasSum T hω hr hp, hle⟩

end PlanarDrift
