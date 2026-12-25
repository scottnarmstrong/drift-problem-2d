module

public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Proofs.Good.AssemblyDirichlet
public import PlanarDrift.Proofs.Sharp.Rate.Dyadic
public import PlanarDrift.Statements.Flow.Main
public import PlanarDrift.Statements.Good.DirichletLarge

/-! Assembly of `Sharp.Bounds`, §13.3: the bounds of `u_R - x₁` for all large `R`, from the random
length of `Drift.GoodAbove` and the three forms of Proposition 4.6, with `f = 0` and `h = x₁`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

/-- The gradient of `x ↦ x₁`. -/
theorem gradient_coord_zero : ∇ (fun x : Plane => x 0) = fun _ => EuclideanSpace.single 0 1 := by
  funext x
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt (fun x : Plane => x 0) (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).hasFDerivAt
  convert h using 1
  ext y
  simp [EuclideanSpace.inner_single_left]

theorem isH1_coord_zero {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    IsH1 U (fun x => x 0) fun _ => EuclideanSpace.single 0 1 := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hc : Continuous fun x : Plane => x 0 := by fun_prop
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have h1 : MemLp (fun x : Plane => x 0) 2 (volume.restrict U) := by
    refine MemLp.of_bound hc.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact (PiLp.norm_apply_le x 0).trans (hM x hx)
  have := Bg.H1OfContDiff.proof U hU (fun x => x 0) (by fun_prop) h1
    (by rw [gradient_coord_zero]; exact memLp_const _)
  rwa [gradient_coord_zero] at this

theorem isH2_coord_zero {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    IsH2 U (fun x => x 0) (fun _ => EuclideanSpace.single 0 1) 0 := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  exact ⟨isH1_coord_zero hU hb, fun i => IsH1.const _⟩

/-- `ū = x₁` for every diffusivity. -/
theorem solves_coord_zero {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U) (σ : ℝ) :
    SolvesDirichlet U σ 0 0 (fun x => x 0) fun x => x 0 := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  refine ⟨_, 0, isH1_coord_zero hU hb, ?_, fun φ hφ => ?_⟩
  · have h0 : (fun x : Plane => x 0 - x 0) = 0 := by funext x; simp
    rw [h0]
    exact IsH10.zero
  · have h1 := (IsH1.const (U := U) (1 : ℝ)).weakGrad φ hφ 0
    simp only [one_mul, Pi.zero_apply, PiLp.zero_apply, zero_mul, integral_zero, neg_zero] at h1
    have h2 : ∀ x, ⟪(EuclideanSpace.single 0 1 : Plane), ∇ φ x⟫ =
        fderiv ℝ φ x (EuclideanSpace.single 0 1) := fun x => by
      rw [real_inner_comm, inner_gradient_left]
    simp [h2, h1]

theorem isHomogeneousSol_of_solves {U : Set Plane} {β : Plane → Plane} {h u : Plane → ℝ}
    (hu : SolvesDirichlet U 1 β 0 h u) : ∃ p, IsHomogeneousSol U β u p := by
  obtain ⟨p, q, h1, -, h3⟩ := hu
  exact ⟨p, h1, fun φ hφ => by simpa using h3 φ hφ⟩

theorem tendsto_rateSize : Tendsto rateSize atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 := (h1.comp Real.tendsto_log_atTop).sqrt
  rwa [Real.sqrt_zero] at h2

/-- The diffusivities are in `[1/2, 2]` for small `η`, by p.flow. -/
theorem exists_eta_diffusivity (hF : Flow.Running.Stmt) (μ : Measure Drift) [IsProbabilityMeasure μ]
    (Q : ℝ) (hQ : IsDriftLaw μ Q) : ∃ P₀ : ℝ, ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, (∀ R : ℝ, 1 ≤ R → Induction μ Q η Cst P R) →
        ∀ r : ℝ, 1 ≤ r → runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2 := by
  have hQ0 := hQ.nondegenerate
  obtain ⟨C, P₀, hF⟩ := hF μ Q hQ
  refine ⟨P₀, fun Cst P hC hP => ?_⟩
  obtain ⟨η₁, hη₁, hF⟩ := hF Cst P hC hP
  have h1 : Tendsto (fun g : ℝ => C * g ^ (3 / 5 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun g : ℝ => C * g ^ (3 / 5 : ℝ)) 0 :=
      (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).const_mul C
    have h2 := this.tendsto
    rw [Real.zero_rpow (by norm_num), mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ g : ℝ in 𝓝[>] 0, C * g ^ (3 / 5 : ℝ) < 1 / 2 ∧ g ≤ 1 :=
    (h1.eventually_lt_const (by norm_num)).and
      ((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds)
  obtain ⟨η₂, hη₂, hst⟩ := exists_eta_of_eventually h2 hQ0
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη hind r hr => ?_⟩
  have hst := hst η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  have h3 := (hF η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ r hr (hind r hr) r r hr le_rfl
    (le_mul_of_one_le_left (by linarith) (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (coupling_pos hη.1 hQ0 r) (hst r).2 (by norm_num)))).2.2.2
  have h4 := abs_le.1 (h3.trans (hst 1).1.le)
  constructor <;> linarith [h4.1, h4.2]

theorem ae_ne_top_of_tail {μ : Measure Drift} {X : Drift → ℝ≥0∞} {C₀ : ℝ}
    (h : ∀ R : ℝ, 4 ≤ R →
      μ {b | ENNReal.ofReal R < X b} ≤ ENNReal.ofReal (C₀ / Real.log R ^ 100)) :
    ∀ᵐ b ∂μ, X b ≠ ∞ := by
  have h1 : Tendsto (fun R : ℝ => ENNReal.ofReal (C₀ / Real.log R ^ 100)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num)).comp Real.tendsto_log_atTop))
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto h1 ?_) bot_le
  filter_upwards [eventually_ge_atTop 4] with R hR
  refine (measure_mono fun b hb => ?_).trans (h R hR)
  have : X b = ∞ := by simpa using hb
  simp [this]

theorem Sharp.Bounds.proof_of (hF : Flow.Running.Stmt) (hG : Drift.GoodAbove.Stmt)
    (hL : Good.DirichletLarge.Stmt) (hW : Good.DirichletWeighted.Stmt)
    (hC : Good.DirichletCompact.Stmt) : Sharp.Bounds.Stmt := by
  intro μ hμ Q hQ
  obtain ⟨P₁, hF⟩ := exists_eta_diffusivity hF μ Q hQ
  obtain ⟨P₂, hG⟩ := hG μ Q hQ
  refine ⟨max P₁ P₂, fun Cst P hCst hP => ?_⟩
  obtain ⟨η₁, hη₁, hF⟩ := hF Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨C, C₀, η₂, hC0, hη₂, hG⟩ := hG Cst P hCst ((le_max_right _ _).trans hP)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη hind U hU hU1 => ?_⟩
  have hσ := hF η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ hind
  obtain ⟨X, -, -, hX, hG⟩ := hG η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ hind
  have hXf := ae_ne_top_of_tail hX
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hL⟩ := hL U hU hU1
  obtain ⟨δ₂, C₂, hδ₂, hC₂, hW⟩ := hW U hU hU1
  obtain ⟨δ₃, hδ₃, hC⟩ := hC U hU hU1
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.isBounded.measure_lt_top.ne
  have hh := isH2_coord_zero hU.isOpen hU.isBounded
  have hf : IsH1 U 0 0 := IsH1.zero
  -- the norm of the data
  obtain ⟨D, hD0, hD, -, -⟩ := data_le hf hh
  -- the good length
  have hgood : ∀ δ₀ : ℝ, 0 < δ₀ → ∀ᵐ b : Drift ∂μ, ∀ᶠ R : ℝ in atTop, ∃ r : ℝ, 1 ≤ r ∧ r ≤ R ∧
      0 < C * rateSize R ∧ C * rateSize R ≤ δ₀ ∧ IsGoodAt μ η r (C * rateSize R) 0 R b := by
    intro δ₀ hδ₀
    filter_upwards [hXf] with b hb
    have h1 : Tendsto (fun R => C * rateSize R) atTop (𝓝 0) := by
      simpa using tendsto_rateSize.const_mul C
    filter_upwards [eventually_rateSize_pos, h1.eventually_lt_const hδ₀,
      h1.eventually_lt_const one_pos, eventually_ge_atTop (X b).toReal] with R a1 a2 a3 a4
    obtain ⟨n, b1, b2, -, b3⟩ := hG b R (by
      rw [← ENNReal.ofReal_toReal hb]; exact ENNReal.ofReal_le_ofReal a4)
    exact ⟨2 ^ n, by linarith, b2, by positivity, a2.le, b3 _ (by positivity) a3.le le_rfl⟩
  have hv := fun σ => solves_coord_zero hU.isOpen hU.isBounded σ
  refine ⟨max C₁ C₂ * C * (D + 1), by positivity, ?_, fun ε hε => ?_⟩
  · filter_upwards [hgood (min δ₁ δ₂) (lt_min hδ₁ hδ₂)] with b hb
    filter_upwards [hb] with R ⟨r, a1, a2, a3, a4, a5⟩ u hu
    have key : ∀ C' : ℝ, 0 < C' → C' ≤ max C₁ C₂ → ENNReal.ofReal (C' * (C * rateSize R)) *
        (h1Norm U 0 0 + h2Norm U (fun x => x 0) (fun _ => EuclideanSpace.single 0 1) 0) ≤
        ENNReal.ofReal (max C₁ C₂ * C * (D + 1) * rateSize R) := fun C' h0 h1 => by
      rw [← hD, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have b1 := mul_le_mul_of_nonneg_right h1 a3.le
      have b2 := mul_le_mul b1 (show D ≤ D + 1 by linarith) hD0 (by positivity)
      linarith
    exact ⟨(hL μ η r R _ b hη.1 a1 a2 (hσ r a1) a3 (a4.trans (min_le_left _ _)) a5 0 _ u _ 0 _ 0 hf
      hh hu (hv _)).trans (key C₁ hC₁ (le_max_left _ _)),
      (hW μ η r R _ b hη.1 a1 a2 (hσ r a1) a3 (a4.trans (min_le_right _ _)) a5 0 _ u _ 0 _ 0 hf
      hh hu (hv _)).trans (key C₂ hC₂ (le_max_right _ _))⟩
  · obtain ⟨m, E, hE, hEd, hC⟩ := hC (ε / (C * (D + 1))) (by positivity)
    refine ⟨m, E, hE, hEd, ?_⟩
    filter_upwards [hgood δ₃ hδ₃] with b hb
    filter_upwards [hb] with R ⟨r, a1, a2, a3, a4, a5⟩ u hu
    refine (hC μ η r R _ b hη.1 a1 a2 (hσ r a1) a3 a4 a5 0 _ u _ 0 _ 0 hf hh hu (hv _)).trans ?_
    rw [← hD, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ε / (C * (D + 1)) * (C * rateSize R) * (D + 1) = ε * rateSize R := by field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end PlanarDrift
