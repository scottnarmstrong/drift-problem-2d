module

public import PlanarDrift.Proofs.Density.Octave.Fields
public import PlanarDrift.Proofs.Density.Octave.KillBasic
public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Statements.Density.Octave
public import PlanarDrift.Statements.Flow.Main

/-! Target `Density.Kill.Stmt`, (9.7), §9.1, from the gauge identities, the killed
resolvents and Proposition p.displacement. -/

public section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensOctave

variable {η ℓ : ℝ}

/-! ### The pointwise bound -/

/-- `∫ g dP - ∫ g dP'` for `P' ≤ P`. -/
lemma abs_integral_sub_le {α : Type*} [MeasurableSpace α] {P P' : Measure α} [IsFiniteMeasure P]
    (h : P' ≤ P) {g : α → ℝ} (hg : Integrable g P) :
    |∫ y, g y ∂P - ∫ y, g y ∂P'| ≤ ∫ y, |g y| ∂P := by
  have hf : IsFiniteMeasure P' := isFiniteMeasure_of_le P h
  have h1 : P - P' + P' = P := Measure.sub_add_cancel_of_le h
  have h2 : P - P' ≤ P := Measure.sub_le
  have h3 : ∫ y, g y ∂P = ∫ y, g y ∂(P - P') + ∫ y, g y ∂P' := by
    conv_lhs => rw [← h1]
    exact integral_add_measure (hg.mono_measure h2) (hg.mono_measure h)
  rw [h3, add_sub_cancel_right]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono_measure h2 (.of_forall fun _ => abs_nonneg _) hg.abs

section pointwise

variable (hS : Killed.Solves.Stmt) (hO : Killed.Order.Stmt) (hL : Resolvent.Law.Stmt)
  (hη : 0 ≤ η) (hℓ : 0 < ℓ) (b : Drift) {f : Plane → ℝ} (hf : IsTest univ f)
  (hf1 : ∀ x, |f x| ≤ 1)

include hL hη hℓ in
lemma isProb_law (x : Plane) : IsProbabilityMeasure (resolventLaw η b ℓ x) := by
  obtain ⟨C, c, -, h⟩ := hL (η * ℓ)
  exact ((h η ℓ b hη hℓ le_rfl b.measurable_coe b.norm_value_le).2 x).1

include hf hf1 in
lemma integrable_test (P : Measure Plane) [IsFiniteMeasure P] : Integrable f P :=
  Integrable.of_bound hf.continuous.aestronglyMeasurable 1 (.of_forall hf1)

include hS hO hL hη hℓ hf hf1 in
/-- `P f(x) - f(x) - (P^U f(x) - f(x) P^U 1(x))` is at most twice the probability to leave `U`, and
twice the probability to leave a disk in which `f` is constant. -/
lemma abs_increment_le {U : Set Plane} (hU : IsOpen U) (x : Plane) :
    |resolventMean η b ℓ f x - f x - (killedMean U η b ℓ f x -
        f x * (killedLaw U η b ℓ x).real univ)| ≤ 2 * exitProb U η b ℓ x ∧
    ∀ d : ℝ, (∀ y ∈ ball x d, f y = f x) →
      |resolventMean η b ℓ f x - f x - (killedMean U η b ℓ f x -
        f x * (killedLaw U η b ℓ x).real univ)| ≤ 2 * exitProb (ball x d) η b ℓ x := by
  have hP := isProb_law hL hη hℓ b x
  have hle : killedLaw U η b ℓ x ≤ resolventLaw η b ℓ x := killedLaw_le_resolventLaw U ℓ x
  have hPU : IsFiniteMeasure (killedLaw U η b ℓ x) := isFiniteMeasure_of_le _ hle
  set g : Plane → ℝ := fun y => f y - f x with hg
  have hgc : Continuous g := hf.continuous.sub continuous_const
  have hg2 (y : Plane) : |g y| ≤ 2 := (abs_sub _ _).trans (by linarith [hf1 y, hf1 x])
  have e : resolventMean η b ℓ f x - f x - (killedMean U η b ℓ f x -
      f x * (killedLaw U η b ℓ x).real univ) =
      ∫ y, g y ∂(resolventLaw η b ℓ x) - ∫ y, g y ∂(killedLaw U η b ℓ x) := by
    rw [hg, integral_sub (integrable_test hf hf1 _) (integrable_const _),
      integral_sub (integrable_test hf hf1 _) (integrable_const _), integral_const, integral_const,
      probReal_univ (μ := resolventLaw η b ℓ x), one_smul, smul_eq_mul, resolventMean, killedMean]
    ring
  rw [e]
  constructor
  · have h := (hO U univ η ℓ b hU isOpen_univ (subset_univ _) hℓ b.measurable_coe
      b.norm_value_le).2.2.1 g 2 hgc.aestronglyMeasurable (.of_forall hg2) x
    rwa [killedMean, killedMean, killedLaw_univ_eq hO hℓ] at h
  · intro d hd
    have hi : Integrable g (resolventLaw η b ℓ x) :=
      Integrable.of_bound hgc.aestronglyMeasurable 2 (.of_forall hg2)
    refine (abs_integral_sub_le hle hi).trans ?_
    have h := (hO (ball x d) univ η ℓ b isOpen_ball isOpen_univ (subset_univ _) hℓ b.measurable_coe
      b.norm_value_le).2.2.1 (fun y => |g y|) 2 hgc.abs.aestronglyMeasurable
      (.of_forall fun y => by rw [abs_abs]; exact hg2 y) x
    rw [killedMean, killedMean, killedLaw_univ_eq hO hℓ] at h
    have h0 := killedMean_sub_eq_zero hS b.measurable_coe b.norm_value_le isOpen_ball
      isBounded_ball hℓ (η := η) (U := ball x d) (f := fun y => |g y|) (c := 0)
      (fun y hy => by simp [hg, hd y hy]) x
    rw [zero_mul, sub_zero, killedMean] at h0
    rw [h0, sub_zero] at h
    exact (le_abs_self _).trans h
where
  killedLaw_univ_eq (hO : Killed.Order.Stmt) (hℓ : 0 < ℓ) :
      killedLaw univ η b ℓ x = resolventLaw η b ℓ x :=
    (hO univ univ η ℓ b isOpen_univ isOpen_univ subset_rfl hℓ b.measurable_coe
      b.norm_value_le).1 x

include hS hO hL hη hℓ hf hf1 in
/-- The difference of `P f(x) - f(x)` and `f⁽ⁿ⁾(x)` is at most twice the probability to leave the
disk with the radius `max(n ℓ, dist(x, supp ∇f))`. -/
lemma abs_sub_localIncrement_le {n : ℝ} (x : Plane) :
    |resolventMean η b ℓ f x - f x - localIncrement η b ℓ n f x| ≤
      2 * exitProb (ball x (max n (infDist x (tsupport (∇ f)) / ℓ) * ℓ)) η b ℓ x := by
  have h := abs_increment_le hS hO hL hη hℓ b hf hf1
    (Spaces.isOpen_openSquare (cellCentre ℓ x) ((2 * n + 1) * ℓ)) x
  rcases le_total (infDist x (tsupport (∇ f)) / ℓ) n with hn | hn
  · rw [max_eq_left hn]
    refine h.1.trans ?_
    gcongr
    exact ((hO _ _ η ℓ b isOpen_ball (Spaces.isOpen_openSquare _ _) (ball_subset_square hℓ n x) hℓ
      b.measurable_coe b.norm_value_le).2.1 x).2.2.1
  · rw [max_eq_right hn, div_mul_cancel₀ _ hℓ.ne']
    refine h.2 _ fun y hy => ?_
    refine eq_of_disjoint_gradient hf.differentiable isOpen_ball
      (convex_ball x _).isPreconnected (fun z hz hz' => ?_) hy
      (mem_ball_self (pos_of_mem_ball hy))
    exact absurd (infDist_le_dist_of_mem (x := x) hz') (not_le.2 (by rwa [mem_ball'] at hz))

end pointwise

/-! ### Integration over the plane -/

section integral

variable (hS : Killed.Solves.Stmt) (hO : Killed.Order.Stmt) (hM : Model.Measurable.Stmt.{0})
  (hU : Gauge.Duality.Stmt) (hD : Gauge.Divergence.Stmt) (hη : 0 ≤ η) (hℓ : 0 < ℓ) (b : Drift)
  {f : Plane → ℝ} (hf : IsTest univ f) (n : ℝ)

include hf in
lemma integrable_of_isTest : Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport hf.compact

include hS hO hM hU hη hℓ hf in
lemma integrable_localIncrement : Integrable (localIncrement η b ℓ n f) := by
  have hi := integrable_of_isTest hf
  obtain ⟨h1, h2, -⟩ := (hU η ℓ b hη hℓ b.measurable_coe b.norm_value_le).2 (fun x => |f x|) hi.abs
  have hm : Measurable (localIncrement η b ℓ n f) :=
    (measurable_localIncrement hM hS hO hℓ n hf.continuous.measurable).of_uncurry_left
      (f := fun (b : Drift) x => localIncrement η b ℓ n f x)
  refine (h2.add hi.abs).mono' hm.aestronglyMeasurable ?_
  filter_upwards [h1] with x hx
  set U := openSquare (cellCentre ℓ x) ((2 * n + 1) * ℓ)
  have hle : killedLaw U η b ℓ x ≤ resolventLaw η b ℓ x := killedLaw_le_resolventLaw U ℓ x
  have hmass : (killedLaw U η b ℓ x).real univ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one]
      exact killedLaw_le_one hS b.measurable_coe b.norm_value_le (Spaces.isOpen_openSquare _ _)
        (Spaces.isBounded_openSquare _ _) hℓ hO x)
  rw [localIncrement, Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [killedMean, resolventMean]
    refine abs_integral_le_integral_abs.trans ?_
    exact integral_mono_measure hle (.of_forall fun _ => abs_nonneg _) hx
  · rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _) hmass

include hS hO hM hU hD hη hℓ hf in
/-- (9.6), §9.1. -/
lemma sub_integral_localIncrement :
    -(∫ x, ⟪residual η b ℓ x, ∇ f x⟫) - (ℓ ^ 2)⁻¹ * ∫ x, localIncrement η b ℓ n f x =
      (ℓ ^ 2)⁻¹ * ∫ x, (resolventMean η b ℓ f x - f x - localIncrement η b ℓ n f x) := by
  have hi := integrable_of_isTest hf
  obtain ⟨-, h2, h3⟩ := (hU η ℓ b hη hℓ b.measurable_coe b.norm_value_le).2 f hi
  have h4 := integral_residual_gradient hD hη hℓ b hf
  have h5 : Integrable fun x => density η b ℓ x * f x := by
    have hc : Continuous (density η b ℓ) := by
      obtain ⟨h1, h2⟩ := hD η ℓ b hη hℓ b.measurable_coe b.norm_value_le
      have h3 : density η b ℓ = fun x => ℓ ^ 2 * divergence (residual η b ℓ) x + 1 := by
        funext x; rw [h2]; ring
      have hc' : Continuous (fderiv ℝ (residual η b ℓ)) := h1.continuous_fderiv (by norm_num)
      have hdc (i j : Fin 2) : Continuous fun x =>
          fderiv ℝ (residual η b ℓ) x (EuclideanSpace.single j 1) i :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hc'.clm_apply continuous_const)
      rw [h3]
      exact (continuous_const.mul ((hdc 0 0).add (hdc 1 1))).add continuous_const
    exact (hc.mul hf.continuous).integrable_of_hasCompactSupport hf.compact.mul_left
  have h6 : ∫ x, (density η b ℓ x - 1) * f x =
      (∫ x, density η b ℓ x * f x) - ∫ x, f x := by
    refine Eq.trans ?_ (integral_sub h5 hi)
    exact integral_congr_ae (.of_forall fun x => by ring)
  have h7 : Integrable fun x => resolventMean η b ℓ f x - f x := h2.sub hi
  rw [integral_sub h7 (integrable_localIncrement hS hO hM hU hη hℓ b hf n),
    integral_sub h2 hi, h3, ← h6, h4]
  field_simp

end integral

/-- `Density.Kill.Stmt`, the estimate, for one length. -/
lemma eLpNorm_kill_le (hS : Killed.Solves.Stmt) (hO : Killed.Order.Stmt)
    (hM : Model.Measurable.Stmt.{0}) (hU : Gauge.Duality.Stmt) (hD : Gauge.Divergence.Stmt)
    (hL : Resolvent.Law.Stmt) (hC : Model.Continuous.Stmt) {μ : Measure Drift}
    [IsProbabilityMeasure μ] {C c : ℝ} (hη : 0 ≤ η) (hℓ : 0 < ℓ)
    (hF : ∀ n : ℝ, 1 ≤ n → ∀ x : Plane, ∃ F : Drift → ℝ≥0∞, Measurable F ∧ (∀ b, F b ≤ 1) ∧
      (∀ b : Drift, ∀ y ∈ openSquare x ℓ,
        ENNReal.ofReal (exitProb (Metric.ball y (n * ℓ)) η b ℓ y) ≤ F b) ∧
      ∫⁻ b, F b ∂μ ≤ ENNReal.ofReal (C * Real.exp (-(c * n)))) {n : ℝ} (hn : 1 ≤ n)
    {f : Plane → ℝ} (hf : IsTest univ f) (hf1 : ∀ x, |f x| ≤ 1) :
    eLpNorm (fun b : Drift => -(∫ x, ⟪residual η b ℓ x, ∇ f x⟫) -
        (ℓ ^ 2)⁻¹ * ∫ x, localIncrement η b ℓ n f x) 2 μ ≤
      ENNReal.ofReal (2 * √|C| * (ℓ ^ 2)⁻¹) *
        ∫⁻ x, ENNReal.ofReal
          (Real.exp (-(c / 2 * max n (infDist x (tsupport (∇ f)) / ℓ)))) := by
  simp only [sub_integral_localIncrement hS hO hM hU hD hη hℓ _ hf n]
  set H : Drift → Plane → ℝ := fun b x =>
    resolventMean η b ℓ f x - f x - localIncrement η b ℓ n f x with hH
  have hHm : StronglyMeasurable (Function.uncurry H) := by
    have h1 : Continuous fun q : Drift × Plane => resolventMean η q.1 ℓ f q.2 :=
      ((hC η ℓ hη hℓ).2.2.2.2 (fun _ => f) 1 (fun b => ⟨hf.continuous.aestronglyMeasurable,
        .of_forall hf1⟩) fun _ _ _ => .of_forall fun _ => tendsto_const_nhds).1
    exact ((h1.sub (hf.continuous.comp continuous_snd)).measurable.sub
      (measurable_localIncrement hM hS hO hℓ n hf.continuous.measurable)).stronglyMeasurable
  have e : eLpNorm (fun b : Drift => (ℓ ^ 2)⁻¹ * ∫ x, H b x) 2 μ =
      ENNReal.ofReal (ℓ ^ 2)⁻¹ * eLpNorm (fun b : Drift => ∫ x, H b x) 2 μ := by
    have := eLpNorm_const_smul (ℓ ^ 2)⁻¹ (fun b : Drift => ∫ x, H b x) 2 μ
    rw [Real.enorm_eq_ofReal (by positivity)] at this
    exact this
  rw [e, mul_comm (2 * √|C|), ENNReal.ofReal_mul (by positivity), mul_assoc]
  gcongr
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine eLpNorm_integral_le hHm (.of_forall fun x => ?_)
  set m := max n (infDist x (tsupport (∇ f)) / ℓ) with hm
  obtain ⟨F, hF1, hF2, hF3, hF4⟩ := hF m (hn.trans (le_max_left _ _)) x
  have hx : x ∈ openSquare x ℓ := fun i => by simpa using half_pos hℓ
  calc ∫⁻ b, ‖H b x‖ₑ ^ 2 ∂μ ≤ ∫⁻ b, 2 ^ 2 * F b ∂μ := lintegral_mono fun b => by
        have h1 : ‖H b x‖ₑ ≤ 2 * F b := by
          calc ‖H b x‖ₑ ≤ ENNReal.ofReal (2 * exitProb (ball x (m * ℓ)) η b ℓ x) := by
                rw [Real.enorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal
                  (abs_sub_localIncrement_le hS hO hL hη hℓ b hf hf1 x)
            _ ≤ _ := by
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
                gcongr
                exact hF3 b x hx
        calc _ ≤ (2 * F b) ^ 2 := by gcongr
          _ = 2 ^ 2 * (F b * F b) := by ring
          _ ≤ _ := by gcongr; exact mul_le_of_le_one_left' (hF2 b)
    _ = 2 ^ 2 * ∫⁻ b, F b ∂μ := lintegral_const_mul _ hF1
    _ ≤ 2 ^ 2 * ENNReal.ofReal (|C| * Real.exp (-(c * m))) := by
        gcongr
        refine hF4.trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
        exact le_abs_self C
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg C),
          ← Real.exp_nat_mul]
        congr 1
        rw [mul_assoc]
        congr 3
        push_cast
        ring

/-- `Density.Kill.Stmt` (ii): `∫ f⁽ⁿ⁾` is determined by the drift in `U`. -/
lemma measurable_integral_localIncrement (hS : Killed.Solves.Stmt) (hO : Killed.Order.Stmt)
    (hM : Model.Measurable.Stmt.{0}) (hLoc : Killed.Local.Stmt) {n : ℝ} {f : Plane → ℝ}
    {U : Set Plane} (hℓ : 0 < ℓ) (hn : 1 ≤ n) (hf : IsTest univ f) (hU : IsOpen U)
    (h : ∀ x, (openSquare (cellCentre ℓ x) ((2 * n + 1) * ℓ) ∩ tsupport (∇ f)).Nonempty →
      openSquare (cellCentre ℓ x) ((2 * n + 1) * ℓ) ⊆ U) :
    Measurable[Drift.sigma U] fun b : Drift => ∫ x, localIncrement η b ℓ n f x := by
  refine Drift.measurable_sigma ?_ fun b => ?_
  · exact ((measurable_localIncrement hM hS hO hℓ n
      hf.continuous.measurable).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure Plane))).measurable
  · refine integral_congr_ae (.of_forall fun x => ?_)
    set D := openSquare (cellCentre ℓ x) ((2 * n + 1) * ℓ) with hD
    have hDo : IsOpen D := Spaces.isOpen_openSquare _ _
    by_cases hx : (D ∩ tsupport (∇ f)).Nonempty
    · have h1 : ∀ᵐ y ∂volume.restrict D, Drift.cut U b y = b y := by
        rw [ae_restrict_iff' hDo.measurableSet]
        filter_upwards [Drift.cut_ae_eq b hU.measurableSet] with y hy hyD
        rw [hy, indicator_of_mem (h x hx hyD)]
      have h2 := (hLoc D η (ℓ ^ 2)⁻¹ (Drift.cut U b) b hDo (.inl (by positivity))
        (Drift.cut U b).measurable_coe (Drift.cut U b).norm_value_le b.measurable_coe
        b.norm_value_le h1).1 x
      simp only [localIncrement, killedMean, killedLaw, ← hD, h2]
    · have h0 (b : Drift) : localIncrement η b ℓ n f x = 0 := by
        have hxD : x ∈ D := ball_subset_square hℓ n x (mem_ball_self (by positivity))
        exact killedMean_sub_eq_zero hS b.measurable_coe b.norm_value_le hDo
          (Spaces.isBounded_openSquare _ _) hℓ (fun y hy => eq_of_disjoint_gradient
            hf.differentiable hDo (isPreconnected_openSquare _ _)
            (fun w hw hw' => hx ⟨w, hw, hw'⟩) hy hxD) x
      rw [h0, h0]

/-- **(9.7)**, §9.1. -/
theorem _root_.PlanarDrift.Density.Kill.proof_of (hS : Killed.Solves.Stmt)
    (hO : Killed.Order.Stmt) (hM : Model.Measurable.Stmt.{0}) (hLoc : Killed.Local.Stmt)
    (hU : Gauge.Duality.Stmt) (hD : Gauge.Divergence.Stmt) (hL : Resolvent.Law.Stmt)
    (hC : Model.Continuous.Stmt) (hF : Flow.Displacement.Stmt) : Density.Kill.Stmt := by
  refine ⟨fun μ _ Q hμ => ?_, fun η ℓ n f U hℓ hn hf hUo h =>
    measurable_integral_localIncrement hS hO hM hLoc hℓ hn hf hUo h⟩
  obtain ⟨C, c, P₀, hc, h⟩ := hF μ Q hμ
  refine ⟨2 * √|C|, c / 2, P₀, by positivity, fun Cst P hCst hP => ?_⟩
  obtain ⟨η₀, hη₀, h1⟩ := h Cst P hCst hP
  refine ⟨η₀, hη₀, fun η hη R hR hI ℓ hℓ n hn f hf hf1 => ?_⟩
  exact eLpNorm_kill_le hS hO hM hU hD hL hC hη.1.le (zero_lt_one.trans_le hℓ.1)
    (h1 η hη R hR hI ℓ hℓ) hn hf hf1

end PlanarDrift.DensOctave
