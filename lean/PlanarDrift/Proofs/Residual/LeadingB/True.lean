module

public import PlanarDrift.Proofs.Residual.LeadingB.Cell
public import PlanarDrift.Proofs.Residual.LeadingB.Numbers
public import PlanarDrift.Proofs.Residual.AssemblyShift
public import PlanarDrift.Statements.Model.Continuity

/-! The field `ẽ = r₀ 𝐞_{r₀}(r₀ ·)` of §11.4 for `u.CU.mean`, §11.4: it is continuous in the
drift and the point and bounded, its expectation is periodic by (P1), odd by (P3) and at most
`(C_* g_{r₀})^{1/2}` by clause (R). -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.LeadingB

variable {S : Scales}

lemma continuous_trueField (h : Model.Continuous.Stmt) (hη : 0 ≤ S.η) (hr : 0 < S.r₀) :
    Continuous fun q : Drift × Plane => S.trueField q.1 q.2 := by
  have h1 := (h S.η S.r₀ hη hr).2.1
  have h0 : Continuous fun q : Drift × Plane => (q.1, 0 + S.r₀ • q.2) := by fun_prop
  have h2 := (h1.comp h0).const_smul S.r₀
  exact h2

lemma exists_trueField_le (h : Gauge.Residual.Stmt) (hη : 0 ≤ S.η) (hr : 0 < S.r₀) :
    ∃ M : ℝ, ∀ (b : Drift) y, ‖S.trueField b y‖ ≤ M := by
  obtain ⟨C, hC⟩ := h (S.η * S.r₀)
  refine ⟨S.r₀ * (C * S.η), fun b y => ?_⟩
  have := ((hC S.η S.r₀ b hη hr le_rfl b.measurable_coe b.norm_value_le).2.1
    (0 + S.r₀ • y)).1
  change ‖S.r₀ • residual S.η b S.r₀ (0 + S.r₀ • y)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_left this hr.le

/-- What is used about the field `ẽ`. -/
structure TrueFacts (S : Scales) (M : ℝ) : Prop where
  sigma : S.σ ∈ Icc (1 / 2 : ℝ) 2
  cont : Continuous fun q : Drift × Plane => S.trueField q.1 q.2
  bound : ∀ (b : Drift) y, ‖S.trueField b y‖ ≤ M

lemma exists_trueFacts (h : Model.Continuous.Stmt) (h' : Gauge.Residual.Stmt)
    (hη : 0 ≤ S.η) (hr : 0 < S.r₀) (hσ : S.σ ∈ Icc (1 / 2 : ℝ) 2) : ∃ M, TrueFacts S M := by
  obtain ⟨M, hM⟩ := exists_trueField_le h' hη hr
  exact ⟨M, hσ, continuous_trueField h hη hr, hM⟩

/-- The expectation of `ẽ`. -/
noncomputable def meanField (S : Scales) (y : Plane) : Plane := ∫ b : Drift, S.trueField b y ∂S.μ

variable {M : ℝ}

lemma continuous_slices {e : Drift → Plane → Plane}
    (h : Continuous fun q : Drift × Plane => e q.1 q.2) :
    (∀ y, Continuous fun b => e b y) ∧ ∀ b, Continuous (e b) :=
  ⟨fun _ => h.comp (continuous_id.prodMk continuous_const),
    fun _ => h.comp (continuous_const.prodMk continuous_id)⟩

lemma TrueFacts.cont_drift (F : TrueFacts S M) (y : Plane) :
    Continuous fun b : Drift => S.trueField b y :=
  (continuous_slices (e := fun b : Drift => S.trueField b) F.cont).1 y

lemma TrueFacts.cont_slice (F : TrueFacts S M) (b : Drift) : Continuous (S.trueField b) :=
  (continuous_slices (e := fun b : Drift => S.trueField b) F.cont).2 b

lemma TrueFacts.integrable_drift (F : TrueFacts S M) (y : Plane) :
    Integrable (fun b : Drift => S.trueField b y) S.μ :=
  Integrable.of_bound (F.cont_drift y).aestronglyMeasurable M
    (.of_forall fun b : Drift => F.bound b y)

lemma TrueFacts.continuous_meanField (F : TrueFacts S M) : Continuous (meanField S) :=
  continuous_of_dominated (bound := fun _ => M)
    (fun y => (F.integrable_drift y).aestronglyMeasurable)
    (fun y => .of_forall fun b : Drift => F.bound b y) (integrable_const _)
    (.of_forall fun b : Drift => F.cont_slice b)

/-- `𝔼 ∫ ẽ·𝓑φ = ∫ 𝔼[ẽ]·𝓑φ`, and the integral is a bounded function of the drift. -/
lemma TrueFacts.integral_trueInt (F : TrueFacts S M) {φ : Plane → Plane} (h : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    Integrable (S.trueInt φ) S.μ ∧
      ∫ b, S.trueInt φ b ∂S.μ = ∫ y, ⟪meanField S y, resolventOp S.σ φ y⟫ := by
  have h1 := continuous_resolventOp h F.sigma
  have h2 := hasCompactSupport_resolventOp h hc S.σ
  have hi : Integrable (Function.uncurry fun (b : Drift) y =>
      ⟪S.trueField b y, resolventOp S.σ φ y⟫) (S.μ.prod volume) := by
    have h3 : Integrable (fun q : Drift × Plane => M * ‖resolventOp S.σ φ q.2‖)
        (S.μ.prod volume) :=
      ((h1.integrable_of_hasCompactSupport h2).norm.const_mul M).comp_snd S.μ
    refine h3.mono' (F.cont.inner (h1.comp continuous_snd)).aestronglyMeasurable
      (.of_forall fun q => ?_)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (F.bound _ _) (norm_nonneg _))
  refine ⟨hi.integral_prod_left, ?_⟩
  unfold Scales.trueInt
  rw [integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [meanField]
  rw [real_inner_comm, ← integral_inner (F.integrable_drift y)]
  exact integral_congr_ae (.of_forall fun b => real_inner_comm _ _)

/-! ### Periodic, odd, and small -/

lemma residual_neg (hA : Gauge.Affine.Stmt) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (b : Drift)
    (y : Plane) : residual η (Drift.conj (LinearIsometryEquiv.neg ℝ) b) r y =
      -residual η b r (-y) := by
  have h := (hA η r 1 1 b _ (LinearIsometryEquiv.neg ℝ) 0 hη hr one_pos
    b.measurable_coe b.norm_value_le rfl (fun p => by
      ext i; fin_cases i <;> simp [rot]) y).2.1
  have e : (Drift.conj (LinearIsometryEquiv.neg ℝ) b : Plane → Plane) =ᵐ[volume]
      fun y => (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane).symm
        (b (0 + (1 : ℝ) • (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane) y)) := by
    filter_upwards [Drift.conj_ae_eq b (LinearIsometryEquiv.neg ℝ)] with x hx
    rw [hx, one_smul, zero_add]
  rw [residual_congr e]
  simp only [one_mul, div_one, one_smul, zero_add] at h ⊢
  rw [h]
  simp

lemma neg_image_openSquare :
    (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane) '' openSquare 0 2 = openSquare 0 2 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simpa using hy i
  · intro hx
    exact ⟨-x, fun i => by simpa using hx i, by simp⟩

/-- `r₀` is an integer. -/
lemma r₀_smul_latticePoint (S : Scales) (k : Fin 2 → ℤ) : ∃ k' : Fin 2 → ℤ,
    S.r₀ • latticePoint k = latticePoint k' :=
  ⟨fun i => (⌊S.g ^ (1 / 10 : ℝ) * S.r⌋₊ : ℤ) * k i, by
    ext i; simp [latticePoint, Scales.r₀]⟩

lemma meanField_periodic (hA : Gauge.Affine.Stmt) (hμ : IsDriftLaw S.μ S.Q) (F : TrueFacts S M)
    (hη : 0 ≤ S.η) (hr : 0 < S.r₀) (k : Fin 2 → ℤ) (y : Plane) :
    meanField S (y + latticePoint k) = meanField S y := by
  obtain ⟨k', hk'⟩ := r₀_smul_latticePoint S k
  have e (b : Drift) : S.trueField b (y + latticePoint k) =
      S.trueField (Drift.shift (latticePoint k') b) y := by
    simp only [Scales.trueField, rescale, Pi.smul_apply]
    rw [residual_shift hA hη hr, smul_add, hk', add_assoc]
  unfold meanField
  simp only [e]
  have h := integral_map (μ := S.μ) (Drift.continuous_shift (latticePoint k')).aemeasurable
    (f := fun b : Drift => S.trueField b y)
    (F.cont_drift y).aestronglyMeasurable
  rw [hμ.stationary k'] at h
  exact h.symm

lemma meanField_neg (hA : Gauge.Affine.Stmt) (hμ : IsDriftLaw S.μ S.Q) (F : TrueFacts S M)
    (hη : 0 ≤ S.η) (hr : 0 < S.r₀) (y : Plane) : meanField S (-y) = -meanField S y := by
  have e (b : Drift) : S.trueField (Drift.conj (LinearIsometryEquiv.neg ℝ) b) y =
      -S.trueField b (-y) := by
    simp only [Scales.trueField, rescale, Pi.smul_apply, zero_add]
    rw [residual_neg hA hη hr, smul_neg, smul_neg]
  have h := integral_map (μ := S.μ)
    (Drift.continuous_conj (LinearIsometryEquiv.neg ℝ)).aemeasurable
    (f := fun b : Drift => S.trueField b y)
    (F.cont_drift y).aestronglyMeasurable
  rw [hμ.isotropic _ neg_image_openSquare] at h
  simp only [e, integral_neg] at h
  unfold meanField
  rw [h, neg_neg]

/-- Clause (R) at the length `r₀`: `|𝔼 ẽ| ≤ (C_* g_{r₀})^{1/2}`, §11.4. -/
lemma norm_meanField_le (F : TrueFacts S M) (hr : 1 ≤ S.r₀)
    (hI : InductionAt S.μ S.Q S.η S.Cst S.P S.r₀) (y : Plane) :
    ‖meanField S y‖ ≤ √(S.Cst * coupling S.η S.Q S.r₀) := by
  have hr0 : 0 < S.r₀ := by linarith
  set x := S.r₀ • y with hx
  have h1 (b : Drift) : ‖S.trueField b y‖ₑ ≤ residualNorm S.η S.r₀ x b := by
    have hmem : x ∈ openSquare x S.r₀ := fun i => by simpa using hr0
    have h2 : ‖S.r₀ • residual S.η b S.r₀ x‖ₑ ≤
        ⨆ y ∈ openSquare x S.r₀, ‖S.r₀ • residual S.η b S.r₀ y‖ₑ :=
      le_iSup₂ (f := fun y (_ : y ∈ openSquare x S.r₀) => ‖S.r₀ • residual S.η b S.r₀ y‖ₑ) x hmem
    have e : S.trueField b y = S.r₀ • residual S.η b S.r₀ x := by
      simp [Scales.trueField, rescale, hx]
    rw [e]
    exact h2.trans le_self_add
  have hm : AEStronglyMeasurable (fun b : Drift => S.trueField b y) S.μ :=
    (F.integrable_drift y).aestronglyMeasurable
  have h2 : eLpNorm (fun b : Drift => S.trueField b y) 2 S.μ ^ 2 ≤
      ENNReal.ofReal (S.Cst * coupling S.η S.Q S.r₀) := by
    have e := eLpNorm_nnreal_pow_eq_lintegral (μ := S.μ) (f := fun b : Drift => S.trueField b y)
      (p := 2) two_ne_zero hm
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] at e
    rw [e]
    exact (lintegral_mono fun b => by gcongr; exact h1 b).trans (hI.residual_moment x)
  have h3 : ‖meanField S y‖ₑ ≤ eLpNorm (fun b : Drift => S.trueField b y) 2 S.μ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hm]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have h4 : ENNReal.ofReal (‖meanField S y‖ ^ 2) ≤
      ENNReal.ofReal (S.Cst * coupling S.η S.Q S.r₀) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact (pow_le_pow_left' h3 2).trans h2
  by_cases h0 : 0 ≤ S.Cst * coupling S.η S.Q S.r₀
  · exact Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_ofReal_iff h0).1 h4)
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 h0).le, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at h4
    have : ‖meanField S y‖ = 0 := by nlinarith [norm_nonneg (meanField S y)]
    rw [this]; positivity

end PlanarDrift.LeadingB
