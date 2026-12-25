module

public import PlanarDrift.Proofs.Residual.Large.Pieces
public import PlanarDrift.Proofs.Residual.Params.FewBad
public import PlanarDrift.Proofs.Residual.Params.Linear
public import PlanarDrift.Statements.Model.Continuity
import PlanarDrift.Proofs.Bg.Basic.Disk

/-! One square `□_z` in Step 5 of Lemma 11.10, §11.5: the change of units, the average of a
comparison over the completions, and the decomposition of `∫ (𝐟 - f̂)·φ`. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace PlanarDrift.ResLarge

variable {S : Scales}

/-! ### Units -/

/-- The integral of `𝐟` against a piece, in units of `r₀` with the origin at the centre of `□_z`. -/
lemma rhs_unscale (hr : 0 < S.r) (hh : 0 < S.h) (b : Plane → Plane) (z : Plane)
    {χ : Plane → Plane} (hχ : Differentiable ℝ χ) :
    S.rhs b (fun w => χ (S.h⁻¹ • w)) =
      S.h * rhsPair S.η b S.r S.σ (S.r₀ • z) S.r₀ fun u => χ (z + u) := by
  have e1 : S.h * S.r = S.r₀ := div_mul_cancel₀ _ hr.ne'
  have h1 := Comparison.rhsPair_scale S.η S.r S.σ hh b (S.h • z)
    (φ := fun w => χ (S.h⁻¹ • w))
    (hχ.comp (differentiable_id.const_smul S.h⁻¹ : Differentiable ℝ fun w : Plane => S.h⁻¹ • w))
  rw [Scales.rhs, h1, e1, smul_smul, mul_comm S.r, e1]
  congr 2
  funext u
  rw [← smul_add, inv_smul_smul₀ hh.ne']

lemma trueInt_eq (S : Scales) (d : Drift) (z : Plane) {χ : Plane → Plane}
    (hχ : ContDiff ℝ 2 χ) : S.trueInt χ d =
      ∫ y, ⟪rescale (S.r₀ • z) S.r₀ (S.r₀ • residual S.η d S.r₀) y,
        resolventOp S.σ (fun u => χ (z + u)) y⟫ := by
  rw [Scales.trueInt, ← integral_add_left_eq_self (μ := volume) _ z]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [resolventOp_translate hχ, Scales.trueField, rescale, zero_add, smul_add]

lemma measurable_trueInt (hC : Model.Continuous.Stmt) (hη : 0 < S.η) (hr : 0 < S.r₀)
    {χ : Plane → Plane} (hχ : ContDiff ℝ 2 χ) : Measurable fun d : Drift => S.trueInt χ d := by
  have h0 : Continuous fun q : Drift × Plane => S.trueField q.1 q.2 := by
    have h1 := (hC S.η S.r₀ hη.le hr).2.1
    have h2 : Continuous fun q : Drift × Plane => (q.1, (0 : Plane) + S.r₀ • q.2) := by fun_prop
    exact (h1.comp h2).const_smul S.r₀
  have h : Measurable fun q : Drift × Plane => ⟪S.trueField q.1 q.2, resolventOp S.σ χ q.2⟫ :=
    Measurable.inner h0.measurable
      ((LeadingLocal.continuous_op hχ S.σ).measurable.comp measurable_snd)
  exact (StronglyMeasurable.integral_prod_right (ν := volume) h.stronglyMeasurable).measurable

lemma localInt_const_smul (S : Scales) (z : Fin 2 → ℤ) {χ : Plane → Plane} (hχ : ContDiff ℝ 2 χ)
    (c : ℝ) (b : Drift) : S.localInt z (fun y => c • χ y) b = c * S.localInt z χ b := by
  rw [Scales.localInt, Scales.localInt, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [resolventOp_const_smul hχ, inner_smul_right]

/-! ### The average over the completions -/

/-- If `F` is close to the number `Φ` for each completion, then so is the local mean of `F`. -/
lemma average_compare (hCA : Residual.CompletionAverage.Stmt) {μ : Measure Drift}
    [IsProbabilityMeasure μ] {U : Set Plane} {b : Drift} {G : Set Drift} {F : Drift → ℝ}
    {Φ ε Ψ v : ℝ} (hag : ∀ᵐ d ∂Drift.condLaw μ U (Drift.cut U b), Drift.AgreeOn U b d)
    (hG : MeasurableSet G) (hF : Measurable F) (hv0 : 0 ≤ v) (hv1 : v < 1) (hε : 0 ≤ ε)
    (hloc : ENNReal.ofReal (1 - v) ≤ Drift.condLaw μ U (Drift.cut U b) G)
    (h1 : ∀ d ∈ G, Drift.AgreeOn U b d → |Φ - F d| ≤ ε)
    (h2 : ∀ d ∈ G, Drift.AgreeOn U b d → |Φ| ≤ Ψ) :
    |Φ - Drift.localMean μ U G F b| ≤ ε + v * Ψ := by
  have : IsMarkovKernel (Drift.condLaw μ U) :=
    inferInstanceAs (IsMarkovKernel (condDistrib id (Drift.cut U) μ))
  have h3 := hCA μ U b hag G F Φ ε hG hF h1
  set κ := Drift.condLaw μ U (Drift.cut U b) with hκ
  have hp1 : κ.real G ≤ 1 := measureReal_le_one
  have hp2 : 1 - v ≤ κ.real G := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hloc
  have hex : ∃ d ∈ G, Drift.AgreeOn U b d := by
    by_contra hno
    push Not at hno
    have h4 : κ G = 0 := measure_mono_null (fun d hd => hno d hd) (ae_iff.1 hag)
    have h5 : κ.real G = 0 := by rw [measureReal_def, h4]; rfl
    linarith
  obtain ⟨d, hd, hbd⟩ := hex
  have hΦ := h2 d hd hbd
  have e : Φ - Drift.localMean μ U G F b =
      (κ.real G * Φ - Drift.localMean μ U G F b) + (1 - κ.real G) * Φ := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add (h3.trans (mul_le_of_le_one_right hε hp1)) ?_)
  rw [abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_mul (by linarith) hΦ (abs_nonneg _) hv0

/-! ### The decomposition -/

lemma norm_floor_sub_le {a : ℝ} (ha : 0 < a) (x : Plane) :
    ‖a • latticePoint (fun i => ⌊x i / a⌋) - x‖ ≤ 2 * a := by
  set v := a • latticePoint (fun i => ⌊x i / a⌋) - x with hv
  have h1 : ∀ i : Fin 2, |v i| ≤ a := fun i => by
    have e : v i = a * (⌊x i / a⌋ - x i / a) := by
      simp [hv, latticePoint]; field_simp
    rw [e, abs_mul, abs_of_pos ha]
    refine mul_le_of_le_one_right ha.le (abs_le.2 ⟨?_, ?_⟩)
    · linarith [Int.lt_floor_add_one (x i / a)]
    · linarith [Int.floor_le (x i / a)]
  have h4 := norm_le_abs_add v
  have := h1 0
  have := h1 1
  linarith

/-- The points `z` with `|h z - x| < R`. -/
@[expose] noncomputable def cells (h : ℝ) (x : Plane) (R : ℝ) : Finset (Fin 2 → ℤ) :=
  (ResParams.box (fun i => ⌊x i / h⌋) ⌈(R + 2 * h) / h⌉₊).filter
    fun z => ‖h • latticePoint z - x‖ < R

lemma mem_cells {h : ℝ} (hh : 0 < h) {x : Plane} {R : ℝ} {z : Fin 2 → ℤ} :
    z ∈ cells h x R ↔ ‖h • latticePoint z - x‖ < R := by
  rw [cells, Finset.mem_filter, and_iff_right_iff_imp]
  intro hz
  refine ResParams.mem_box_of_norm (R := R + 2 * h) hh ?_ ?_
  · have h1 := norm_floor_sub_le hh x
    have := norm_sub_le_norm_sub_add_norm_sub (h • latticePoint z) x
      (h • latticePoint fun i => ⌊x i / h⌋)
    rw [norm_sub_rev x] at this
    linarith
  · have := Nat.le_ceil ((R + 2 * h) / h)
    rwa [div_le_iff₀' hh] at this

lemma card_cells_le {h : ℝ} (hh : 0 < h) (hh1 : 4 * h ≤ 1) (x : Plane) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R ≤ 2) : ((cells h x R).card : ℝ) ≤ 121 / h ^ 2 := by
  have h1 : (cells h x R).card ≤ (2 * ⌈(R + 2 * h) / h⌉₊ + 1) ^ 2 :=
    (Finset.card_filter_le _ _).trans (ResParams.card_box _ _).le
  have h2 : ((cells h x R).card : ℝ) ≤ (2 * (⌈(R + 2 * h) / h⌉₊ : ℝ) + 1) ^ 2 := by
    exact_mod_cast h1
  have h3 := (Nat.ceil_lt_add_one (show 0 ≤ (R + 2 * h) / h by positivity)).le
  have h4 : 2 * (⌈(R + 2 * h) / h⌉₊ : ℝ) + 1 ≤ 11 / h := by
    rw [le_div_iff₀ hh]
    have h5 := mul_le_mul_of_nonneg_right h3 hh.le
    rw [add_mul, div_mul_cancel₀ _ hh.ne'] at h5
    linarith
  refine h2.trans ((pow_le_pow_left₀ (by positivity) h4 2).trans_eq ?_)
  rw [div_pow]; norm_num

lemma hasCompactSupport_of_test {l : ℝ} {x : Plane} {φ : Plane → Plane} (h : IsTestAt l x φ) :
    HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x l)
    ((subset_tsupport φ).trans (h.support.trans Metric.ball_subset_closedBall))

lemma contDiff_two_piece {ω : Plane → ℝ} (hω : ContDiff ℝ (⊤ : ℕ∞) ω) (h : ℝ) (z : Fin 2 → ℤ)
    {φ : Plane → Plane} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ 2 (piece ω h z φ) :=
  (contDiff_piece hω h z hφ).of_le
    (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)

/-- Only the squares with `|h z - x| < 2t` meet the support of `φ(h ·)`. -/
lemma mem_cells_of_ne_zero {ω : Plane → ℝ} (hω : IsLatticeProfile ω) {h t : ℝ} (hh : 0 < h)
    (ht : 2 * h ≤ t) {x : Plane} {φ : Plane → Plane} (hφ : IsTestAt t x φ) {z : Fin 2 → ℤ}
    {y : Plane} (h1 : ω (y - latticePoint z) ≠ 0) (h2 : φ (h • y) ≠ 0) :
    z ∈ cells h x (2 * t) := by
  rw [mem_cells hh]
  have h3 := norm_lt_of_piece_ne_zero hω.test.support h1
  have h4 := hφ.support (subset_tsupport φ h2)
  rw [mem_ball_iff_norm] at h4
  have h5 : ‖h • latticePoint z - h • y‖ < h * 2 := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hh.le, norm_sub_rev]
    exact mul_lt_mul_of_pos_left h3 hh
  have := norm_sub_le_norm_sub_add_norm_sub (h • latticePoint z) (h • y) x
  linarith

lemma piece_unscale (ω : Plane → ℝ) {h : ℝ} (hh : 0 < h) (z : Fin 2 → ℤ) (φ : Plane → Plane)
    (w : Plane) : piece ω h z φ (h⁻¹ • w) = ω (h⁻¹ • w - latticePoint z) • φ w := by
  rw [piece, smul_inv_smul₀ hh.ne']

lemma sum_piece {ω : Plane → ℝ} (hω : IsLatticeProfile ω) {h t : ℝ} (hh : 0 < h)
    (ht : 2 * h ≤ t) {x : Plane} {φ : Plane → Plane} (hφ : IsTestAt t x φ) (w : Plane) :
    φ w = ∑ z ∈ cells h x (2 * t), piece ω h z φ (h⁻¹ • w) := by
  simp only [piece_unscale ω hh]
  rw [← Finset.sum_smul]
  rcases eq_or_ne (φ w) 0 with h0 | h0
  · rw [h0, smul_zero]
  have h1 : ∑ z ∈ cells h x (2 * t), ω (h⁻¹ • w - latticePoint z) = 1 := by
    rw [← hω.sum_eq_one (h⁻¹ • w)]
    exact (finsum_eq_sum_of_support_subset _ fun z hz =>
      mem_cells_of_ne_zero hω hh ht hφ hz (by rwa [smul_inv_smul₀ hh.ne'])).symm
  rw [h1, one_smul]

lemma test_piece {ω : Plane → ℝ} (hω : IsLatticeProfile ω) {h t : ℝ} (hh : 0 < h) {x : Plane}
    {φ : Plane → Plane} (hφ : IsTestAt t x φ) (z : Fin 2 → ℤ) :
    ContDiff ℝ 1 (fun w => piece ω h z φ (h⁻¹ • w)) ∧
      HasCompactSupport fun w => piece ω h z φ (h⁻¹ • w) := by
  have hs : ContDiff ℝ 2 fun w : Plane => h⁻¹ • w := contDiff_id.const_smul h⁻¹
  refine ⟨((contDiff_two_piece hω.test.contDiff h z hφ.contDiff).comp hs).of_le (by norm_num), ?_⟩
  refine (hasCompactSupport_of_test hφ).mono fun w hw h0 => hw ?_
  change piece ω h z φ (h⁻¹ • w) = 0
  rw [piece_unscale ω hh, h0, smul_zero]

lemma leading_eq {ω : Plane → ℝ} (hω : IsLatticeProfile ω) (b : Drift) (hh : 0 < S.h) {t : ℝ}
    (ht : 2 * S.h ≤ t) {x : Plane} {φ : Plane → Plane} (hφ : IsTestAt t x φ) :
    S.leading ω b φ =
      S.h * ∑ z ∈ cells S.h x (2 * t), S.localInt z (piece ω S.h z φ) b := by
  have h1 : ∀ z ∉ cells S.h x (2 * t), S.localInt z (piece ω S.h z φ) b = 0 := fun z hz => by
    have h0 : piece ω S.h z φ = fun y => (0 : ℝ) • piece ω S.h z φ y := by
      funext y
      rw [zero_smul]
      by_contra h1
      exact hz (mem_cells_of_ne_zero (y := y) hω hh ht hφ
        (fun h => h1 (by rw [piece, h, zero_smul]))
        fun h => h1 (by rw [piece, h, smul_zero]))
    rw [h0, localInt_const_smul S z (contDiff_two_piece hω.test.contDiff _ z hφ.contDiff), zero_mul]
  have h2 : S.leading ω b φ = S.h * ∑ᶠ z, S.localInt z (piece ω S.h z φ) b := rfl
  rw [h2, finsum_eq_sum_of_support_subset _ fun z hz => ?_]
  by_contra hno
  exact hz (h1 z hno)

/-- §11.5: `∫ (𝐟 - f̂)·φ` is a sum over the squares `□_z` with `|h z - x| < 2t`, of the
normalized pieces; `c` is the constant of the normalization. -/
lemma rhs_sub_leading {ω : Plane → ℝ} (hω : IsLatticeProfile ω) {b : Drift}
    (hρ : Continuous (density S.η b S.r)) (hh : 0 < S.h) {t : ℝ} (ht : 2 * S.h ≤ t) {x : Plane}
    {φ : Plane → Plane} (hφ : IsTestAt t x φ) {c : ℝ} (hc : c ≠ 0) :
    S.rhs b φ - S.leading ω b φ = ∑ z ∈ cells S.h x (2 * t),
      c * (S.rhs b (fun w => c⁻¹ • piece ω S.h z φ (S.h⁻¹ • w)) -
        S.h * S.localInt z (fun y => c⁻¹ • piece ω S.h z φ y) b) := by
  have e1 := ResParams.rhs_sum hρ (cells S.h x (2 * t))
    (fun z w => piece ω S.h z φ (S.h⁻¹ • w)) φ (fun z _ => test_piece hω hh hφ z)
    (funext (sum_piece hω hh ht hφ))
  rw [e1, leading_eq hω b hh ht hφ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ResParams.rhs_smul ((test_piece hω hh hφ z).1.differentiable one_ne_zero),
    localInt_const_smul S z (contDiff_two_piece hω.test.contDiff _ z hφ.contDiff)]
  field_simp

end PlanarDrift.ResLarge
