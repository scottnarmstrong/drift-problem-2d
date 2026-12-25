module

public import PlanarDrift.Statements.Model.Killed
public import PlanarDrift.Proofs.Model.SetupResolvent
import PlanarDrift.Proofs.Bg.Harnack.Main
import PlanarDrift.Proofs.Bg.Dirichlet.Basic

/-! Tools for the targets of `Statements/Model/Killed.lean` (`u.model.killed.*`, §7.1): the sign of
the amplitude, measures which agree on bounded sets, differences of weak
solutions, integration by parts with the Laplacian of a test function, and the identity
`φ(x) = ∫ (θ+𝓛)φ d(killedGreen)` for test functions, which replaces Dynkin's formula. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.KilledB

/-! ### The sign of the amplitude -/

theorem bornTerm_neg (η : ℝ) (b : Plane → Plane) (θ : ℝ) (n : ℕ) :
    bornTerm (-η) (fun x => -b x) θ n = bornTerm η b θ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x y
    simp only [bornTerm, ih, inner_neg_left, neg_mul_neg]

theorem greenDensity_neg (η : ℝ) (b : Plane → Plane) (θ : ℝ) :
    greenDensity (-η) (fun x => -b x) θ = greenDensity η b θ := by
  have h0 : bornDensity (-η) (fun x => -b x) = bornDensity η b := by
    funext θ x y
    simp only [bornDensity, bornTerm_neg]
  have h1 (m : ℝ) (k : ℕ) : observedTerm (-η) (fun x => -b x) θ m univ k =
      observedTerm η b θ m univ k := by
    induction k with
    | zero => funext x y; simp only [observedTerm, h0]
    | succ k ih => funext x y; simp only [observedTerm, ih, h0]
  funext x y
  simp only [greenDensity, observedDensity, h1, even_two.neg_pow]

/-- The resolvent in the plane for `η < 0` is that of `(-η, -b)`. -/
theorem exists_nonneg (η : ℝ) {b : Plane → Plane} (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    ∃ (η' : ℝ) (b' : Plane → Plane), 0 ≤ η' ∧ η' = |η| ∧ Measurable b' ∧ (∀ x, ‖b' x‖ ≤ 1) ∧
      (∀ r, resolventLaw η b r = resolventLaw η' b' r) ∧ ∀ x v, η * ⟪b x, v⟫ = η' * ⟪b' x, v⟫ := by
  rcases le_total 0 η with h | h
  · exact ⟨η, b, h, (abs_of_nonneg h).symm, hb, hb1, fun _ => rfl, fun _ _ => rfl⟩
  · refine ⟨-η, fun x => -b x, by linarith, (abs_of_nonpos h).symm, hb.neg,
      fun x => by simpa using hb1 x, fun r => ?_, fun x v => ?_⟩
    · funext x
      simp only [resolventLaw, green, greenDensity_neg]
    · rw [inner_neg_left, neg_mul_neg]

/-- `Resolvent.Law` for every sign of the amplitude. -/
theorem law_all (h : Resolvent.Law.Stmt) (A : ℝ) : ∃ C c : ℝ, 0 < c ∧
    ∀ (η r : ℝ) (b : Plane → Plane), 0 < r → |η| * r ≤ A → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
      ∀ x, IsProbabilityMeasure (resolventLaw η b r x) ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp (c * ‖y - x‖ / r)) ∂(resolventLaw η b r x) ≤
        ENNReal.ofReal C := by
  obtain ⟨C, c, hc, H⟩ := h A
  refine ⟨C, c, hc, fun η r b hr hA hb hb1 x => ?_⟩
  obtain ⟨η', b', h0, h1, h2, h3, h4, -⟩ := exists_nonneg η hb hb1
  rw [h4]
  exact (H η' r b' h0 hr (h1 ▸ hA) h2 h3).2 x

theorem isProbabilityMeasure_resolventLaw (h : Resolvent.Law.Stmt) {η r : ℝ} {b : Plane → Plane}
    (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (x : Plane) :
    IsProbabilityMeasure (resolventLaw η b r x) := by
  obtain ⟨C, c, -, H⟩ := law_all h (|η| * r)
  exact (H η r b hr le_rfl hb hb1 x).1

/-! ### Measures and bounded sets -/

theorem measure_ext_bounded {μ ν : Measure Plane}
    (h : ∀ s, MeasurableSet s → Bornology.IsBounded s → μ s = ν s) : μ = ν := by
  have key : ∀ (κ : Measure Plane) (s : Set Plane),
      κ s = ⨆ n : ℕ, κ (s ∩ Metric.ball 0 n) := fun κ s => by
    have hm : Monotone fun n : ℕ => s ∩ Metric.ball (0 : Plane) n := fun m n hmn =>
      inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast hmn))
    rw [← hm.measure_iUnion, ← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
  ext s hs
  rw [key μ, key ν]
  exact iSup_congr fun n => h _ (hs.inter measurableSet_ball)
    (Metric.isBounded_ball.subset inter_subset_right)

theorem memLp_indicator_one {s : Set Plane} (hs : MeasurableSet s) (hb : Bornology.IsBounded s)
    (U : Set Plane) : MemLp (s.indicator (1 : Plane → ℝ)) 2 (volume.restrict U) :=
  memLp_indicator_const 2 hs (1 : ℝ)
    (Or.inr (((Measure.restrict_apply_le U s).trans_lt hb.measure_lt_top).ne))

section Killed

variable {U : Set Plane} {η θ : ℝ} {b : Plane → Plane}

theorem killedSol_indicator {s : Set Plane} (hs : MeasurableSet s) (x : Plane) :
    killedSol U η b θ (s.indicator 1) x = (killedGreen U η b θ x).real s :=
  integral_indicator_one hs

/-- The measure `killedGreen` is finite on bounded sets. -/
theorem killedGreen_ne_top (hS : Killed.Solves.Stmt) (hU : IsOpen U)
    (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    {s : Set Plane} (hs : MeasurableSet s) (hsb : Bornology.IsBounded s) (x : Plane) :
    killedGreen U η b θ x s ≠ ⊤ := by
  have h := (hS U η θ b hU hθ hb hb1 _ (memLp_indicator_one hs hsb U)).1 x
  have h1 := (integrable_indicator_iff hs).1 h
  have h2 := (integrableOn_const_iff (C := (1 : ℝ))).1 h1
  exact (h2.resolve_left (by simp)).ne

end Killed

/-! ### Weak solutions -/

section Weak

variable {U : Set Plane} {η θ : ℝ} {b : Plane → Plane} {u v f g : Plane → ℝ} {p q : Plane → Plane}

/-- `H¹_loc` gives square integrability on compact sets. -/
theorem memLp_of_isH1Loc (hU : IsOpen U) (h : IsH1Loc U u p) {K : Set Plane} (hK : IsCompact K)
    (hKU : K ⊆ U) : MemLp u 2 (volume.restrict K) ∧ MemLp p 2 (volume.restrict K) := by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  have h1 := HarnackProof.isH1_of_isH1Loc hU hV (hVc.isBounded.subset subset_closure) hVU h
  exact ⟨h1.memLp.mono_measure (Measure.restrict_mono hKV le_rfl),
    h1.gradMemLp.mono_measure (Measure.restrict_mono hKV le_rfl)⟩

theorem isH1Loc_of_isH1 (h : IsH1 U u p) : IsH1Loc U u p :=
  fun z l hzl => h.mono (Spaces.isOpen_openSquare z l) (subset_closure.trans hzl)

theorem memLp_drift {μ : Measure Plane} (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hp : MemLp p 2 μ) (η : ℝ) : MemLp (fun x => η * ⟪b x, p x⟫) 2 μ := by
  refine MemLp.const_mul (hp.norm.mono (hb.aestronglyMeasurable.inner hp.aestronglyMeasurable) ?_) η
  refine Eventually.of_forall fun x => ?_
  rw [norm_norm]
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb1 x))

/-- A function which vanishes off the support of a test function is integrable in `U` if it is
integrable on this support. -/
theorem integrableOn_of_tsupport {φ F : Plane → ℝ}
    (h0 : ∀ x ∉ tsupport φ, F x = 0) (h : IntegrableOn F (tsupport φ)) : IntegrableOn F U := by
  refine Integrable.integrableOn ?_
  rwa [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)]
  exact fun x hx => by_contra fun h' => hx (h0 x h')

theorem gradient_eq_zero_off {φ : Plane → ℝ} {x : Plane} (hx : x ∉ tsupport φ) : ∇ φ x = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx, map_zero]

theorem integrableOn_lhs (hU : IsOpen U) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hu : IsH1Loc U u p) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    IntegrableOn (fun x => ⟪p x, ∇ φ x⟫ + (η * ⟪b x, p x⟫ + θ * u x) * φ x) U := by
  obtain ⟨h1, h2⟩ := memLp_of_isH1Loc hU hu hφ.compact hφ.support
  refine integrableOn_of_tsupport (φ := φ) (fun x hx => ?_) ?_
  · rw [gradient_eq_zero_off hx, image_eq_zero_of_notMem_tsupport hx]; simp
  · exact (DirichletAux.integrable_inner h2 (hφ.memLp_gradient 2 _)).add
      (((memLp_drift hb hb1 h2 η).add (h1.const_mul θ)).integrable_mul (hφ.memLp 2 _))

theorem integrableOn_rhs (hf : ∀ K, IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K))
    {φ : Plane → ℝ} (hφ : IsTest U φ) : IntegrableOn (fun x => f x * φ x) U := by
  refine integrableOn_of_tsupport (φ := φ) (fun x hx => ?_) ?_
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · exact (hf _ hφ.compact hφ.support).integrable_mul (hφ.memLp 2 _)

/-- The difference of two solutions with the same right side. -/
theorem weakSol_sub (hU : IsOpen U) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hu : IsH1Loc U u p) (hv : IsH1Loc U v q) (h1 : IsWeakDriftSol U η b θ f u p)
    (h2 : IsWeakDriftSol U η b θ f v q) :
    IsWeakDriftSol U η b θ 0 (fun x => u x - v x) (fun x => p x - q x) := by
  intro φ hφ
  have e := integral_sub (integrableOn_lhs (η := η) (θ := θ) hU hb hb1 hu hφ)
    (integrableOn_lhs (η := η) (θ := θ) hU hb hb1 hv hφ)
  rw [h1 φ hφ, h2 φ hφ, sub_self] at e
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [← e]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [inner_sub_left, inner_sub_right]
  ring

theorem isH1Loc_sub (hu : IsH1Loc U u p) (hv : IsH1Loc U v q) :
    IsH1Loc U (fun x => u x - v x) (fun x => p x - q x) :=
  fun z l h => (hu z l h).sub (hv z l h)

theorem isH1Loc_const_mul (hu : IsH1Loc U u p) (c : ℝ) :
    IsH1Loc U (fun x => c * u x) (fun x => c • p x) :=
  fun z l h => (hu z l h).const_smul c

theorem weakSol_const_mul (c : ℝ) (h1 : IsWeakDriftSol U η b θ f u p) :
    IsWeakDriftSol U η b θ (fun x => c * f x) (fun x => c * u x) (fun x => c • p x) := by
  intro φ hφ
  simp only [mul_assoc c]
  rw [integral_const_mul, ← h1 φ hφ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

/-- The equation in a smaller open set. -/
theorem weakSol_mono {V : Set Plane} (hUV : U ⊆ V) (h : IsWeakDriftSol V η b θ f u p) :
    IsWeakDriftSol U η b θ f u p := by
  intro φ hφ
  have h1 := h φ (hφ.mono hUV)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [(hφ.mono hUV).gradient_eq_zero_of_notMem hx, (hφ.mono hUV).eq_zero_of_notMem hx]; simp,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [(hφ.mono hUV).eq_zero_of_notMem hx, mul_zero]] at h1
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ.gradient_eq_zero_of_notMem hx, hφ.eq_zero_of_notMem hx]; simp,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ.eq_zero_of_notMem hx, mul_zero]]

/-! ### Integration by parts -/

theorem laplacian_eq_sum_test {χ : Plane → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (x : Plane) :
    Δ χ x = ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ χ y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ χ) x :=
    (hχ.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).differentiable (by simp) x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis χ
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_clm_apply hd (differentiableAt_const _), iteratedFDeriv_two_apply]
  simp

theorem continuous_laplacian_test {χ : Plane → ℝ} (hχ : IsTest U χ) : Continuous (Δ χ) := by
  rw [funext (laplacian_eq_sum_test hχ.contDiff)]
  exact continuous_finsetSum _ fun i _ => (hχ.fderiv_apply _).continuous_fderiv_apply _

theorem laplacian_eq_zero_off {χ : Plane → ℝ} (hχ : IsTest U χ) {x : Plane}
    (hx : x ∉ tsupport χ) : Δ χ x = 0 := by
  rw [laplacian_eq_sum_test hχ.contDiff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (tsupport_fderiv_apply_subset ℝ _ h)]
  rfl

theorem memLp_laplacian_test {χ : Plane → ℝ} (hχ : IsTest U χ) (r : ℝ≥0∞) (κ : Measure Plane)
    [IsFiniteMeasureOnCompacts κ] : MemLp (Δ χ) r κ :=
  (continuous_laplacian_test hχ).memLp_of_hasCompactSupport
    (hχ.compact.mono' fun _ hx => by_contra fun h => hx (laplacian_eq_zero_off hχ h))

/-- `∫ φ ∇u·∇χ = -∫ u (∇φ·∇χ + φ Δχ)` for smooth `φ` and a test function `χ`. -/
theorem integral_inner_gradient (hu : IsH1 U u p) {χ φ : Plane → ℝ} (hχ : IsTest U χ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∫ x in U, φ x * ⟪p x, ∇ χ x⟫ = -∫ x in U, u x * (⟪∇ φ x, ∇ χ x⟫ + φ x * Δ χ x) := by
  have ht : ∀ i, IsTest U fun x => φ x * fderiv ℝ χ x (EuclideanSpace.single i 1) :=
    fun i => (hχ.fderiv_apply _).smooth_mul hφ
  have h := fun i => hu.weakGrad _ (ht i) i
  have i1 : ∀ i, Integrable (fun x => u x * fderiv ℝ (fun x => φ x * fderiv ℝ χ x
      (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) (volume.restrict U) :=
    fun i => hu.memLp.integrable_mul ((ht i).memLp_fderiv_apply _ 2 _)
  have i2 : ∀ i, Integrable (fun x => p x i * (φ x * fderiv ℝ χ x
      (EuclideanSpace.single i 1))) (volume.restrict U) :=
    fun i => (Spaces.memLp_apply hu.gradMemLp i).integrable_mul ((ht i).memLp 2 _)
  have hsum := congrArg₂ (· + ·) (h 0) (h 1)
  dsimp only at hsum
  rw [← integral_add (i1 0) (i1 1), ← neg_add, ← integral_add (i2 0) (i2 1)] at hsum
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
  convert hsum using 1
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hd := hφ.differentiable (by simp) x
    simp only [laplacian_eq_sum_test hχ.contDiff, Fin.sum_univ_two, PiLp.inner_apply,
      Spaces.gradient_apply, RCLike.inner_apply, conj_trivial]
    rw [fderiv_fun_mul hd ((hχ.fderiv_apply _).differentiable x),
      fderiv_fun_mul hd ((hχ.fderiv_apply _).differentiable x)]
    simp
    ring
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Fin.sum_univ_two, PiLp.inner_apply, Spaces.gradient_apply, RCLike.inner_apply,
      conj_trivial]
    ring

end Weak

/-! ### Dynkin's formula for test functions -/

/-- A test function solves the equation with the right side `θφ - generator φ`. -/
theorem weakSol_test {U : Set Plane} (η θ : ℝ) {b : Plane → Plane} (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    IsWeakDriftSol U η b θ (fun x => θ * φ x - generator η b φ x) φ (∇ φ) := by
  intro ψ hψ
  have h1 := integral_inner_gradient (φ := fun _ => 1) (hψ.isH1 U subset_rfl) hφ contDiff_const
  have hg : ∀ x : Plane, ∇ (fun _ : Plane => (1 : ℝ)) x = 0 := fun x => by
    rw [gradient, fderiv_fun_const]; exact map_zero _
  simp only [hg, inner_zero_left, zero_add, one_mul] at h1
  have i1 : Integrable (fun x => (η * ⟪b x, ∇ φ x⟫ + θ * φ x) * ψ x) (volume.restrict U) :=
    ((memLp_drift hb hb1 (hφ.memLp_gradient 2 _) η).add
      ((hφ.memLp 2 _).const_mul θ)).integrable_mul (hψ.memLp 2 _)
  rw [integral_add (DirichletAux.integrable_inner (hφ.memLp_gradient 2 _)
      (hψ.memLp_gradient 2 _)) i1]
  simp only [real_inner_comm (∇ φ _)] at h1
  rw [h1, ← integral_neg, ← integral_add _ i1]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [generator]
    ring
  · exact ((hψ.memLp 2 _).integrable_mul (memLp_laplacian_test hφ 2 _)).neg

theorem memLp_dynkin {U : Set Plane} (η θ : ℝ) {b : Plane → Plane} (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {φ : Plane → ℝ} (hφ : IsTest U φ) (κ : Measure Plane)
    [IsFiniteMeasureOnCompacts κ] : MemLp (fun x => θ * φ x - generator η b φ x) 2 κ :=
  ((hφ.memLp 2 _).const_mul θ).sub ((memLp_laplacian_test hφ 2 _).sub
    (memLp_drift hb hb1 (hφ.memLp_gradient 2 _) η))

/-- `φ = (θ+𝓛)⁻¹(θ+𝓛)φ` in `U`, at every point, for a test function `φ` in `U`. -/
theorem killedSol_test (hS : Killed.Solves.Stmt) {U : Set Plane} {η θ : ℝ} {b : Plane → Plane}
    (hU : IsOpen U) (hθ : 0 < θ ∨ (0 ≤ θ ∧ Bornology.IsBounded U)) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) {φ : Plane → ℝ} (hφ : IsTest U φ) (x : Plane) :
    killedSol U η b θ (fun y => θ * φ y - generator η b φ y) x = φ x := by
  obtain ⟨-, h0, hc, p, -, -, huniq⟩ :=
    hS U η θ b hU hθ hb hb1 _ (memLp_dynkin η θ hb hb1 hφ (volume.restrict U))
  by_cases hx : x ∈ U
  · have h1 := huniq φ (∇ φ) hφ.isH10 (weakSol_test η θ hb hb1 hφ)
    exact (Measure.eqOn_open_of_ae_eq h1 hU hφ.continuous.continuousOn hc hx).symm
  · rw [h0 x hx, hφ.eq_zero_of_notMem hx]

end PlanarDrift.KilledB
