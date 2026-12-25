module

public import PlanarDrift.Proofs.Bg.FracNorms.Divergence
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Averages
public import PlanarDrift.Proofs.Excess.Transfer.Pairing
public import PlanarDrift.Proofs.Excess.Transfer.Parts

/-! The radial weight `ϑ` of §12.3 in a square, and the averages against it of the functions
`∇·F - f t² ∇·G` as in (12.14), §12.3 and §12.3. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.TransferPf

open Spaces

/-- The profile of the weight, as a function of the norm. -/
noncomputable def radial (a : ℝ) : ℝ := Real.smoothTransition (2 - 16 * a ^ 2)

/-- The weight in the square with centre `y` and side `t`. -/
noncomputable def weight (y : Plane) (t : ℝ) (x : Plane) : ℝ := radial (‖x - y‖ / t)

variable {y : Plane} {t : ℝ}

lemma weight_apply (y : Plane) (t : ℝ) (x : Plane) : weight y t x = radial (‖x - y‖ / t) := by
  rw [weight]

lemma radial_nonneg (a : ℝ) : 0 ≤ radial a := Real.smoothTransition.nonneg _

lemma radial_le_one (a : ℝ) : radial a ≤ 1 := Real.smoothTransition.le_one _

lemma abs_weight_le (y : Plane) (t : ℝ) (x : Plane) : |weight y t x| ≤ 1 :=
  (abs_of_nonneg (radial_nonneg _)).trans_le (radial_le_one _)

lemma radial_eq_zero {a : ℝ} (h : 2 / 5 ≤ a) : radial a = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

lemma contDiff_weight (y : Plane) (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (weight y t) := by
  have h : weight y t = fun x => Real.smoothTransition (2 - 16 * (‖x - y‖ ^ 2 / t ^ 2)) := by
    funext x; rw [weight, radial, div_pow]
  rw [h]
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul
      (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)))

lemma closedBall_subset (ht : 0 < t) : Metric.closedBall y (2 / 5 * t) ⊆ openSquare y t :=
  fun x hx i => by
    rw [mem_closedBall_iff_norm] at hx
    have h := (PiLp.norm_apply_le (x - y) i).trans hx
    rw [Real.norm_eq_abs] at h
    change |x i - y i| ≤ _ at h
    linarith

lemma weight_eq_zero (ht : 0 < t) {x : Plane} (hx : 2 / 5 * t ≤ ‖x - y‖) : weight y t x = 0 :=
  radial_eq_zero ((le_div_iff₀ ht).2 hx)

lemma isTest_weight (ht : 0 < t) : IsTest (openSquare y t) (weight y t) := by
  have hs : tsupport (weight y t) ⊆ Metric.closedBall y (2 / 5 * t) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_closedBall_iff_norm]
    by_contra! h
    exact hx (weight_eq_zero ht h.le)
  exact ⟨contDiff_weight y t, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall y _) (subset_closure.trans hs), hs.trans (closedBall_subset ht)⟩

lemma weight_aff (ht : 0 < t) (x : Plane) : weight y t (y + t • x) = weight 0 1 x := by
  rw [weight, weight, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, sub_zero, div_one,
    mul_div_cancel_left₀ _ ht.ne']

/-- The gradient of the weight, and the Lipschitz constant in units of the side. -/
lemma exists_lipschitz : ∃ K : ℝ, 1 ≤ K ∧ ∀ (y : Plane) (t : ℝ), 0 < t →
    (∀ x x', |weight y t x - weight y t x'| ≤ K * (‖x - x'‖ / t)) ∧
      ∀ x, ‖∇ (weight y t) x‖ ≤ K / t := by
  have h0 := isTest_weight (y := 0) one_pos
  obtain ⟨K, hK⟩ := (h0.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (h0.compact.fderiv ℝ)
  have hL : ∀ x x', |weight 0 1 x - weight 0 1 x'| ≤ max 1 K * ‖x - x'‖ := fun x x' =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ => h0.differentiable w) (fun w _ => (hK w).trans (le_max_right 1 K))
      (mem_univ x') (mem_univ x)
  refine ⟨max 1 K, le_max_left _ _, fun y t ht => ?_⟩
  have h1 : ∀ x x', |weight y t x - weight y t x'| ≤ max 1 K * (‖x - x'‖ / t) := fun x x' => by
    have e : ∀ w, weight y t w = weight 0 1 (t⁻¹ • (w - y)) := fun w => by
      rw [← weight_aff (y := y) ht, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
        add_sub_cancel]
    rw [e, e]
    refine (hL _ _).trans (le_of_eq ?_)
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  refine ⟨h1, fun x => ?_⟩
  rw [gradient, LinearIsometryEquiv.norm_map]
  refine norm_fderiv_le_of_lip' ℝ (by positivity) (.of_forall fun x' => ?_)
  rw [Real.norm_eq_abs]
  exact (h1 x' x).trans (le_of_eq (by ring))

/-- The mass of the weight is a multiple of the area. -/
lemma exists_mass : ∃ m : ℝ, 0 < m ∧ ∀ (y : Plane) (t : ℝ), 0 < t →
    ∫ x in openSquare y t, weight y t x = m * t ^ 2 := by
  have h0 := isTest_weight (y := 0) one_pos
  refine ⟨∫ x in openSquare (0 : Plane) 1, weight 0 1 x, ?_, fun y t ht => ?_⟩
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0.eq_zero_of_notMem hx]
    refine h0.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero h0.compact
      (fun x => radial_nonneg _) (x := 0) ?_
    simp [weight, radial, Real.smoothTransition.one_of_one_le]
  · have h := setIntegral_affine y ht.ne' (openSquare y t) (weight y t)
    rw [preimage_openSquare y ht] at h
    simp only [weight_aff ht] at h
    rw [h]
    field_simp

/-- §12.3: the averages against `ϑ` of `∇·F - f t² ∇·G`, where `F` is bounded by `a t`, `t G`
by `b` in `C^{9/10}`, and `f` by `N` in `H^{9/10}`. -/
theorem exists_weight_bound : ∃ C : ℝ, 0 < C ∧ ∀ (y : Plane) (t a b N : ℝ) (V : Set Plane)
    (F G Df : Plane → Plane) (f : Plane → ℝ), 0 < t → 0 ≤ a → 0 ≤ b → 0 ≤ N → IsOpen V →
    closure (openSquare y t) ⊆ V → ContDiffOn ℝ 1 F V → ContDiffOn ℝ 1 G V →
    IsH1 (openSquare y t) f Df → (∀ x ∈ openSquare y t, ‖F x‖ ≤ a * t) →
    holderNorm (9 / 10) y t (fun x => t • G x) ≤ ENNReal.ofReal b →
    funNorm (1 / 10) y t f Df ≤ ENNReal.ofReal N →
    |∫ x in openSquare y t, weight y t x * (divergence F x - f x * (t ^ 2 * divergence G x))| ≤
      C * t ^ 2 * (a + b * N) := by
  obtain ⟨K, hK, hw⟩ := exists_lipschitz
  obtain ⟨C₁, h₁, H₁⟩ := exists_product (s := 1 / 10) (α := 1) (by norm_num) (by norm_num)
    (by norm_num) le_rfl
  obtain ⟨C₂, h₂, H₂⟩ := TK.PosOfDecay.proof (1 / 10) (9 / 10) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨K + C₂ * (C₁ * (2 * K) + K), by positivity, ?_⟩
  intro y t a b N V F G Df f ht ha hb hN hV hc hF hG hf hFa hGb hfN
  obtain ⟨hwL, hwG⟩ := hw y t ht
  have hT := isTest_weight (y := y) ht
  have hO := isOpen_openSquare y t
  have hm := hO.measurableSet
  have hfin := isFiniteMeasure_openSquare y t
  have hw1 := abs_weight_le y t
  -- the two integrations by parts
  have p1 := integral_divergence_mul hV hc hF hT.isH10
  have hprod := Bg.H1Cutoff.proof _ hO f Df _ hf hT
  have p2 := integral_divergence_mul hV hc hG hprod
  have m1 : MemLp (divergence F) 2 (volume.restrict (openSquare y t)) :=
    memLp_of_continuousOn hc (continuousOn_divergence hV hF) 2
  have m2 : MemLp (divergence G) 2 (volume.restrict (openSquare y t)) :=
    memLp_of_continuousOn hc (continuousOn_divergence hV hG) 2
  have i1 : Integrable (fun x => divergence F x * weight y t x)
      (volume.restrict (openSquare y t)) := m1.integrable_mul (hT.memLp 2 _)
  have i2 : Integrable (fun x => t ^ 2 * (divergence G x * (weight y t x * f x)))
      (volume.restrict (openSquare y t)) := (m2.integrable_mul hprod.memLp).const_mul _
  have e : ∫ x in openSquare y t,
      weight y t x * (divergence F x - f x * (t ^ 2 * divergence G x)) =
      -(∫ x in openSquare y t, ⟪F x, ∇ (weight y t) x⟫) + t ^ 2 * ∫ x in openSquare y t,
        ⟪G x, weight y t x • Df x + f x • ∇ (weight y t) x⟫ := by
    rw [← p1, ← neg_neg (∫ x in openSquare y t, ⟪G x, _⟫), ← p2, mul_neg, ← integral_const_mul,
      ← sub_eq_add_neg, ← integral_sub i1 i2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    ring
  -- the first integral
  have b1 : |∫ x in openSquare y t, ⟪F x, ∇ (weight y t) x⟫| ≤ K * a * t ^ 2 := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := openSquare y t)
      (f := fun x => ⟪F x, ∇ (weight y t) x⟫) (C := a * t * (K / t))
      (volume_openSquare_ne_top y t).lt_top fun x hx => (norm_inner_le_norm _ _).trans
        (mul_le_mul (hFa x hx) (hwG x) (norm_nonneg _) (by positivity))
    rw [FracNorms.volume_real_square ht, Real.norm_eq_abs] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  -- the second integral
  have hA : holderNorm 1 y t (weight y t) ≤ ENNReal.ofReal (2 * K) :=
    holder_of_bounds one_pos ht (by positivity) (fun x _ => (hw1 x).trans hK) fun x _ x' _ => by
      rw [Real.rpow_one]; exact hwL x x'
  set r : Plane → Plane := fun x => weight y t x • Df x + f x • ∇ (weight y t) x with hr
  have hnf : avgNorm 2 y t f ≤ ENNReal.ofReal N := le_self_add.trans hfN
  have hnD : ENNReal.ofReal t * negNorm (1 / 10) y t Df ≤ ENNReal.ofReal N := le_add_self.trans hfN
  have mw : AEStronglyMeasurable (weight y t) (volume.restrict (openSquare y t)) :=
    hT.continuous.aestronglyMeasurable
  have mr1 : MemLp (fun x => weight y t x • Df x) 2 (volume.restrict (openSquare y t)) :=
    Norms.memLp_mul_of_bound mw (.of_forall hw1) hf.gradMemLp
  have hfg : ∀ x, ‖f x • ∇ (weight y t) x‖ ≤ K / t * ‖f x‖ := fun x => by
    rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hwG x) (norm_nonneg _)
  have mr2 : MemLp (fun x => f x • ∇ (weight y t) x) 2 (volume.restrict (openSquare y t)) :=
    hf.memLp.of_le_mul (hf.memLp.aestronglyMeasurable.smul
      hT.continuous_gradient.aestronglyMeasurable) (.of_forall hfg)
  have hnr : negNorm (1 / 10) y t (fun x => t • r x) ≤ ENNReal.ofReal ((C₁ * (2 * K) + K) * N) := by
    have n1 := Norms.negNorm_add_le (1 / 10) mr1 mr2
    have n2 := (H₁ y t (2 * K) ht).1 _ hA Df
    have n3 : avgNorm 2 y t (fun x => f x • ∇ (weight y t) x) ≤
        ENNReal.ofReal (K / t) * avgNorm 2 y t f := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (NormsGrid.aesm_squareMeasure
        mr2.aestronglyMeasurable) (.of_forall hfg) 2
    refine (Norms.negNorm_const_smul_le ht (1 / 10) t r).trans ?_
    rw [Real.enorm_eq_ofReal ht.le]
    calc ENNReal.ofReal t * negNorm (1 / 10) y t r
        ≤ ENNReal.ofReal t * (ENNReal.ofReal (C₁ * (2 * K)) * negNorm (1 / 10) y t Df +
            ENNReal.ofReal (K / t) * avgNorm 2 y t f) := by
          gcongr
          exact n1.trans (add_le_add n2 ((Norms.negNorm_le_avgNorm ht _ mr2).trans n3))
      _ = ENNReal.ofReal (C₁ * (2 * K)) * (ENNReal.ofReal t * negNorm (1 / 10) y t Df) +
            ENNReal.ofReal K * avgNorm 2 y t f := by
          rw [mul_add, mul_left_comm, ← mul_assoc (ENNReal.ofReal t) (ENNReal.ofReal (K / t)),
            ← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne']
      _ ≤ ENNReal.ofReal (C₁ * (2 * K)) * ENNReal.ofReal N +
            ENNReal.ofReal K * ENNReal.ofReal N := by gcongr
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hpG : posNorm (1 / 10) y t (fun x => t • G x) ≤ ENNReal.ofReal (C₂ * b) := by
    rw [ENNReal.ofReal_mul h₂.le]
    exact ((H₂ Plane y t ht _).2).trans (by gcongr)
  have b2 := pairing_abs ht (by positivity) (by positivity) hnr hpG
  have e2 : t ^ 2 * ∫ x in openSquare y t, ⟪G x, r x⟫ =
      t ^ 2 * ⨍ x in openSquare y t, ⟪t • r x, t • G x⟫ := by
    have h : ∀ x, ⟪t • r x, t • G x⟫ = t ^ 2 * ⟪G x, r x⟫ := fun x => by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]; ring
    simp only [h]
    rw [setAverage_eq, integral_const_mul, FracNorms.volume_real_square ht, smul_eq_mul]
    field_simp
  rw [e, e2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t)]
  have b3 := mul_le_mul_of_nonneg_left b2 (sq_nonneg t)
  have q1 : 0 ≤ C₂ * (C₁ * (2 * K) + K) * (t ^ 2 * a) := by positivity
  have q2 : 0 ≤ K * (t ^ 2 * (b * N)) := by positivity
  nlinarith [b1, b3, q1, q2]

end PlanarDrift.TransferPf
