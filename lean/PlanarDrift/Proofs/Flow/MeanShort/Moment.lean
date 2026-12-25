module

public import PlanarDrift.Proofs.Flow.Bonds.FreeBond
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Flow.MeanShort.Stmt`, the kernel (§7.3, `docs/mean-resolvent.md`, second part): the
convolution of a source with integral zero with the kernel of the free bond is, at a distance, a
linear function up to an error which contains the third derivatives of the kernel. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowMeanShort

open FlowBonds

/-- The second difference of a function, by its second derivative. -/
theorem second_difference {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {a h k : E} {r B : ℝ}
    (hr : ‖h‖ + ‖k‖ ≤ r) (d1 : ∀ w ∈ Metric.closedBall a r, DifferentiableAt ℝ g w)
    (d2 : ∀ w ∈ Metric.closedBall a r, DifferentiableAt ℝ (fderiv ℝ g) w)
    (hB : ∀ w ∈ Metric.closedBall a r, ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ B) :
    ‖g (a + h + k) - g (a + h) - (g (a + k) - g a)‖ ≤ B * ‖k‖ * ‖h‖ := by
  have hk := norm_nonneg k
  have hh := norm_nonneg h
  have m0 : ∀ w ∈ Metric.closedBall a ‖h‖, w ∈ Metric.closedBall a r := fun w hw =>
    Metric.closedBall_subset_closedBall (by linarith) hw
  have m1 : ∀ w ∈ Metric.closedBall a ‖h‖, w + k ∈ Metric.closedBall a r := fun w hw => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    have := norm_add_le (w - a) k
    rw [show w + k - a = w - a + k by abel]
    linarith
  have hd : ∀ w ∈ Metric.closedBall a ‖h‖,
      HasFDerivWithinAt (fun p => g (p + k) - g p) (fderiv ℝ g (w + k) - fderiv ℝ g w)
        (Metric.closedBall a ‖h‖) w := fun w hw => by
    have h1 := (hasFDerivAt_comp_add_right k).2 (d1 _ (m1 w hw)).hasFDerivAt
    exact (h1.sub (d1 _ (m0 w hw)).hasFDerivAt).hasFDerivWithinAt
  have hb : ∀ w ∈ Metric.closedBall a ‖h‖, ‖fderiv ℝ g (w + k) - fderiv ℝ g w‖ ≤ B * ‖k‖ :=
    fun w hw => by
      have h1 := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) d2 hB
        (m0 w hw) (m1 w hw)
      simpa using h1
  have h1 := (convex_closedBall a ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    (Metric.mem_closedBall_self hh) (y := a + h) (by simp)
  simpa using h1

/-- The gradient of the convolution of `yukawa θ` with a source. -/
@[expose] noncomputable def sec (θ : ℝ) (u : SourceSpace) (p : Plane) : Plane :=
  ∫ y', u.fn y' • ∇ (yukawa θ) (p - y')

theorem integrable_sec {θ : ℝ} (hθ : 0 < θ) (u : SourceSpace) {p : Plane} (hp : 2 ≤ ‖p‖) :
    Integrable fun y' => u.fn y' • ∇ (yukawa θ) (p - y') := by
  obtain ⟨α, hα, hb⟩ := exists_crude hθ
  have hi := (isLocalFun_source u).integrable
  refine (hi.norm.mul_const (α + α * 2)).mono' (hi.aestronglyMeasurable.smul
    ((Kernels.integrable_gradient_yukawa hθ).comp_sub_left p).aestronglyMeasurable)
    (.of_forall fun y => ?_)
  rw [norm_smul]
  by_cases hy : y ∈ openSquare 0 2
  · have h1 := norm_square_le hy
    rw [sub_zero] at h1
    have h2 := norm_sub_norm_le p y
    have h3 : 1 / 2 ≤ ‖p - y‖ := by linarith
    have h4 : p - y ≠ 0 := norm_pos_iff.1 (by linarith)
    have h5 : ‖p - y‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    gcongr
    exact (hb _ h4).2.trans (by gcongr)
  · rw [source_outside u hy]; simp

/-- The gradient for an odd source is even. -/
theorem sec_neg {θ : ℝ} {u : SourceSpace} (hu : u.IsOdd) (p : Plane) :
    sec θ u (-p) = sec θ u p := by
  rw [sec, sec, ← integral_neg_eq_self]
  refine integral_congr_ae ?_
  filter_upwards [hu] with y hy
  rw [hy, show -p - -y = -(p - y) by abel, gradient_even (Kernels.yukawa_neg θ)]
  simp

section field

variable {θ θ' b b' B₂ B₃ : ℝ} {ℓ : ℕ} {a : Plane} {u : SourceSpace}

/-- The bounds of the field `b ∇Y_θ + b' ∇Y_θ'` near the point `a`. -/
structure FieldBound (θ θ' b b' B₂ B₃ : ℝ) (ℓ : ℕ) (a : Plane) : Prop where
  pos : 0 < θ
  pos' : 0 < θ'
  three_le : 3 ≤ ℓ
  far : 4 * (ℓ : ℝ) < ‖a‖
  diff : ∀ w ∈ Metric.closedBall a (3 * ℓ),
    DifferentiableAt ℝ (fun z => b • ∇ (yukawa θ) z + b' • ∇ (yukawa θ') z) w
  diff₂ : ∀ w ∈ Metric.closedBall a (3 * ℓ),
    DifferentiableAt ℝ (fderiv ℝ fun z => b • ∇ (yukawa θ) z + b' • ∇ (yukawa θ') z) w
  le₂ : ∀ w ∈ Metric.closedBall a (3 * ℓ),
    ‖fderiv ℝ (fun z => b • ∇ (yukawa θ) z + b' • ∇ (yukawa θ') z) w‖ ≤ B₂
  le₃ : ∀ w ∈ Metric.closedBall a (3 * ℓ),
    ‖fderiv ℝ (fderiv ℝ fun z => b • ∇ (yukawa θ) z + b' • ∇ (yukawa θ') z) w‖ ≤ B₃

theorem integral_source_bound (u : SourceSpace) {f : Plane → Plane} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ y ∈ openSquare 0 2, ‖f y‖ ≤ c) : ‖∫ y, u.fn y • f y‖ ≤ 9 * c * ‖u‖ := by
  have hi := (isLocalFun_source u).integrable
  calc _ ≤ ∫ y, |u.fn y| * c := by
        refine norm_integral_le_of_norm_le (hi.abs.mul_const c) (.of_forall fun y => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        by_cases hy : y ∈ openSquare 0 2
        · exact mul_le_mul_of_nonneg_left (hf y hy) (abs_nonneg _)
        · rw [source_outside u hy]; simp
    _ ≤ 9 * ‖u‖ * c := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (integral_abs_source_le u) hc
    _ = _ := by ring

namespace FieldBound

variable (h : FieldBound θ θ' b b' B₂ B₃ ℓ a)
include h

theorem side_ge : (3 : ℝ) ≤ ℓ := by exact_mod_cast h.three_le

theorem self_mem : a ∈ Metric.closedBall a (3 * ℓ) :=
  Metric.mem_closedBall_self (by have := h.side_ge; linarith)

theorem B₂_nonneg : 0 ≤ B₂ := (norm_nonneg _).trans (h.le₂ a h.self_mem)

theorem B₃_nonneg : 0 ≤ B₃ := 
  (norm_nonneg (E := Plane →L[ℝ] Plane →L[ℝ] Plane) _).trans (h.le₃ a h.self_mem)

/-- The combination as one integral; a constant field may be subtracted. -/
theorem combine (hu : u.integral = 0) {p : Plane} (hp : 2 ≤ ‖p‖) (v : Plane) :
    b • sec θ u p + b' • sec θ' u p =
      ∫ y, u.fn y • (b • ∇ (yukawa θ) (p - y) + b' • ∇ (yukawa θ') (p - y) - v) ∧
    Integrable fun y => u.fn y • (b • ∇ (yukawa θ) (p - y) + b' • ∇ (yukawa θ') (p - y) - v) := by
  have hi := (isLocalFun_source u).integrable
  have i1 : Integrable fun y => b • u.fn y • ∇ (yukawa θ) (p - y) :=
    (integrable_sec h.pos u hp).smul b
  have i2 : Integrable fun y => b' • u.fn y • ∇ (yukawa θ') (p - y) :=
    (integrable_sec h.pos' u hp).smul b'
  have i4 : Integrable fun y => b • u.fn y • ∇ (yukawa θ) (p - y) +
    b' • u.fn y • ∇ (yukawa θ') (p - y) := i1.add i2
  have i3 : Integrable fun y => u.fn y • v := hi.smul_const v
  have e : (fun y => u.fn y • (b • ∇ (yukawa θ) (p - y) + b' • ∇ (yukawa θ') (p - y) - v)) =
      fun y => (b • u.fn y • ∇ (yukawa θ) (p - y) + b' • u.fn y • ∇ (yukawa θ') (p - y)) -
        u.fn y • v := by
    ext1 y; module
  have hz : ∫ y, u.fn y = 0 := hu
  rw [e]
  refine ⟨?_, i4.sub i3⟩
  rw [integral_sub i4 i3, integral_add i1 i2, integral_smul, integral_smul,
    integral_smul_const, hz, zero_smul, sub_zero]
  rfl

/-- The slope of the convolution. -/
theorem sec_le (hu : u.integral = 0) :
    ‖b • sec θ u a + b' • sec θ' u a‖ ≤ 14 * B₂ * ‖u‖ := by
  have hℓ := h.side_ge
  have hB := h.B₂_nonneg
  rw [(h.combine hu (by linarith [h.far]) (b • ∇ (yukawa θ) a + b' • ∇ (yukawa θ') a)).1]
  refine (integral_source_bound u (c := B₂ * (3 / 2)) (by positivity) fun y hy => ?_).trans
    (by nlinarith [mul_nonneg hB (norm_nonneg u)])
  have h1 := norm_square_le hy
  rw [sub_zero] at h1
  have h2 := (convex_closedBall a (3 * (ℓ : ℝ))).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    h.diff h.le₂ h.self_mem (y := a - y) (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith)
  refine h2.trans ?_
  rw [sub_sub_cancel_left, norm_neg]
  gcongr
  linarith

/-- The change of the slope. -/
theorem sec_sub_le (hu : u.integral = 0) {k : Plane} (hk : ‖k‖ ≤ 2 * ℓ) :
    ‖(b • sec θ u (a + k) + b' • sec θ' u (a + k)) - (b • sec θ u a + b' • sec θ' u a)‖ ≤
      14 * B₃ * ‖k‖ * ‖u‖ := by
  have hℓ := h.side_ge
  have hB := h.B₃_nonneg
  have hf := h.far
  have h3 : 2 ≤ ‖a + k‖ := by
    have := norm_sub_norm_le a (-k)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  obtain ⟨e1, i1⟩ := h.combine hu h3 (b • ∇ (yukawa θ) (a + k) + b' • ∇ (yukawa θ') (a + k))
  obtain ⟨e2, i2⟩ := h.combine hu (by linarith : 2 ≤ ‖a‖)
    (b • ∇ (yukawa θ) a + b' • ∇ (yukawa θ') a)
  rw [e1, e2, ← integral_sub i1 i2]
  simp only [← smul_sub]
  refine (integral_source_bound u (c := B₃ * (3 / 2) * ‖k‖) (by positivity) fun y hy => ?_).trans ?_
  · have h1 := norm_square_le hy
    rw [sub_zero] at h1
    have h2 := second_difference (a := a) (h := k) (k := -y) (r := 3 * (ℓ : ℝ)) (by
      rw [norm_neg]; linarith) h.diff h.diff₂ h.le₃
    simp only [← sub_eq_add_neg, norm_neg] at h2
    refine h2.trans ?_
    gcongr
    linarith
  · have : 0 ≤ B₃ * ‖k‖ * ‖u‖ := by positivity
    linarith

/-- The convolution is a linear function, up to the third derivatives of the kernel. -/
theorem osc_le {c : ℝ} (hc : 0 < c) (ho : ∀ (l : ℝ), 1 ≤ l → ∀ (f : Plane → ℝ)
      (p : Plane → Plane) (h : IsH1 (openSquare 0 l) f p),
      (LocalSpace.ofH1 h).osc ≤ c * l * l2 l p)
    (hB : Flow.SpaceBasic.Stmt) (hu : u.integral = 0) {w : LocalSpace ℓ}
    (hw : ∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) →
      w.fn y = b * yconv θ u.fn a y + b' * yconv θ' u.fn a y) :
    (w - ∑ j, (b • sec θ u a + b' • sec θ' u a) j • LocalSpace.coord ℓ j).osc ≤
      14 * c * B₃ * (ℓ : ℝ) ^ 3 * ‖u‖ := by
  have hℓ := h.three_le
  have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith [h.side_ge]
  have hB3 := h.B₃_nonneg
  have hn := norm_nonneg u
  have hl := isLocalFun_source u
  set v := b • sec θ u a + b' • sec θ' u a with hv
  have h1 := isH1_yconv h.pos hl a hℓ1
  have h1' := isH1_yconv h.pos' hl a hℓ1
  have h2 := LocalSpace.isH1_of_contDiff (f := fun y : Plane => ⟪v, y⟫)
    (contDiff_const.inner ℝ contDiff_id) 0 ℓ
  have h3 := LocalSpace.isH1_add (LocalSpace.isH1_smul b h1) (LocalSpace.isH1_smul b' h1')
  have h4 := LocalSpace.isH1_add h3 (LocalSpace.isH1_smul (-1) h2)
  have e : w - ∑ j, v j • LocalSpace.coord ℓ j = LocalSpace.ofH1 h4 := by
    have e1 : w = LocalSpace.ofH1 h3 := by
      refine data_ext hB hℓ ?_
      filter_upwards [hw, fn_ofH1 h3] with y hy1 hy2 hy
      rw [hy1 hy, hy2, indicator_of_mem hy]
      rfl
    rw [sum_coord hB hℓ, ofH1_add h3 (LocalSpace.isH1_smul (-1) h2), ofH1_smul _ h2,
      ← e1, neg_smul, one_smul, ← sub_eq_add_neg]
    rfl
  rw [e]
  refine (ho ℓ hℓ1 _ _ h4).trans ?_
  have h5 : l2 (ℓ : ℝ) (b • yconvGrad θ u.fn a + b' • yconvGrad θ' u.fn a +
      (-1 : ℝ) • ∇ fun y : Plane => ⟪v, y⟫) ≤ ℓ * (14 * B₃ * ℓ * ‖u‖) := by
    refine l2_le (by positivity) ?_
    refine (eLpNorm_le_of_ae_bound (C := 14 * B₃ * ℓ * ‖u‖)
      h4.gradMemLp.aestronglyMeasurable ?_).trans ?_
    · refine (ae_restrict_iff' (measurableSet_square 0 _)).2 (.of_forall fun y hy => ?_)
      have h6 := norm_square_le hy
      rw [sub_zero] at h6
      have h7 := h.sec_sub_le hu (k := y) (by linarith)
      have e2 : (b • yconvGrad θ u.fn a + b' • yconvGrad θ' u.fn a +
          (-1 : ℝ) • ∇ fun y : Plane => ⟪v, y⟫) y =
          (b • sec θ u (a + y) + b' • sec θ' u (a + y)) - v := by
        simp only [Pi.add_apply, Pi.smul_apply, FluxDefect.gradient_inner_left,
          yconvGrad, sec, neg_smul, one_smul,
          add_comm a y, sub_eq_add_neg]
        rfl
      rw [e2]
      refine h7.trans ?_
      gcongr
      linarith
    · rw [Measure.restrict_apply_univ, Hoelder.volume_openSquare,
        ENNReal.ofReal_mul (p := (ℓ : ℝ)) (by simp)]
      gcongr
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
  calc _ ≤ c * ℓ * (ℓ * (14 * B₃ * ℓ * ‖u‖)) := by gcongr
    _ = _ := by ring

end FieldBound

end field

end PlanarDrift.FlowMeanShort
