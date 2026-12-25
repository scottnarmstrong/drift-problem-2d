module

public import PlanarDrift.Proofs.Elliptic.Norms.Product
public import PlanarDrift.Proofs.Flow.Space.Basic
public import PlanarDrift.Proofs.Closing.Background
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Multiplication by a function of class `C¹` in the square of side three, for the norm of
`H^{9/10}` (`b.s7.localspace`, §7.2): `TK.Product.Stmt` for `χ∇f`, and `f∇χ ∈ L²`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FlowSpace

/-- The multiplication by `χ` on pairs of a function and its gradient. -/
@[expose] noncomputable def mulPair (χ : Plane → ℝ) :
    ((Plane → ℝ) × (Plane → Plane)) →ₗ[ℝ] ((Plane → ℝ) × (Plane → Plane)) where
  toFun v := (fun y => χ y * v.1 y, fun y => χ y • v.2 y + v.1 y • ∇ χ y)
  map_add' v w := by
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · simp only [Prod.fst_add, Pi.add_apply]; ring
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; module
  map_smul' c v := by
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      module

variable {χ : Plane → ℝ} {B : ℝ}

theorem isH1_mulPair {l : ℝ} (hχ : ContDiff ℝ 1 χ) (hB : ∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B)
    {f : Plane → ℝ} {p : Plane → Plane} (h : IsH1 (openSquare 0 l) f p) :
    IsH1 (openSquare 0 l) (mulPair χ (f, p)).1 (mulPair χ (f, p)).2 := by
  have h1 := LocalSpace.isH1_of_contDiff hχ 0 l
  have h2 := (Bg.H1Mul.proof _ (LocalSpace.isOpen_square 0 l) χ f (∇ χ) p h1 h).2 ?_ ?_
  · exact h2
  · refine h.memLp.of_le_mul (c := B) (hχ.continuous.aestronglyMeasurable.mul
      h.memLp.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x).1 (norm_nonneg _)
  · refine MemLp.add ?_ ?_
    · refine h.gradMemLp.of_le_mul (c := B) (hχ.continuous.aestronglyMeasurable.smul
        h.gradMemLp.aestronglyMeasurable) (.of_forall fun x => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hB x).1 (norm_nonneg _)
    · refine h.memLp.of_le_mul (c := B) (h.memLp.aestronglyMeasurable.smul
        (Basic.continuous_gradient hχ).aestronglyMeasurable) (.of_forall fun x => ?_)
      rw [norm_smul, mul_comm, Basic.norm_gradient_eq]
      exact mul_le_mul_of_nonneg_right (hB x).2 (norm_nonneg _)

private theorem holderNorm_smul_id_le (hB0 : 0 ≤ B) (hχ : ContDiff ℝ 1 χ)
    (hB : ∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B) :
    holderNorm 1 0 3 (fun x => χ x • ContinuousLinearMap.id ℝ Plane) ≤
      ENNReal.ofReal (4 * B) := by
  have hid : ‖ContinuousLinearMap.id ℝ Plane‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h1 (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ Plane‖ ≤ |c| := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hid
  have h2 (x y : Plane) : |χ x - χ y| ≤ B * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hχ.differentiable (by simp) x) (fun x _ => (hB x).2) (mem_univ y) (mem_univ x)
  rw [show 4 * B = B + 3 * B by ring, ENNReal.ofReal_add hB0 (by positivity),
    ENNReal.ofReal_mul (by norm_num), holderNorm, Real.rpow_one]
  refine add_le_add (iSup₂_le fun x _ => ?_) (mul_le_mul_right (iSup₂_le fun x _ =>
    iSup₂_le fun y _ => ?_) _)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((h1 _).trans (hB x).1)
  · rw [ENNReal.rpow_one]
    refine ENNReal.div_le_of_le_mul ?_
    have e : χ x • ContinuousLinearMap.id ℝ Plane - χ y • ContinuousLinearMap.id ℝ Plane =
        (χ x - χ y) • ContinuousLinearMap.id ℝ Plane := (sub_smul _ _ _).symm
    rw [e, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hB0]
    exact ENNReal.ofReal_le_ofReal ((h1 _).trans (h2 x y))

/-- The multiplication is bounded for the norm of `H^{9/10}` in the square of side three. -/
theorem exists_funNorm_mulPair_le : ∃ C : ℝ, 0 < C ∧ ∀ (χ : Plane → ℝ) (B : ℝ), ContDiff ℝ 1 χ →
    (∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B) → ∀ (f : Plane → ℝ) (p : Plane → Plane),
    IsH1 (openSquare 0 3) f p →
    funNorm (1 / 10) 0 3 (mulPair χ (f, p)).1 (mulPair χ (f, p)).2 ≤
      ENNReal.ofReal (C * B) * funNorm (1 / 10) 0 3 f p := by
  obtain ⟨C₀, hC₀, hP⟩ := TK.Product.proof (1 / 10) 1 (by norm_num) (by norm_num) (by norm_num)
    le_rfl
  refine ⟨4 + 4 * C₀, by positivity, fun χ B hχ hB f p h => ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  have hm := isH1_mulPair hχ hB h
  have m2 : MemLp (fun y => f y • ∇ χ y) 2 (volume.restrict (openSquare 0 3)) := by
    refine h.memLp.of_le_mul (c := B) (h.memLp.aestronglyMeasurable.smul
      (Basic.continuous_gradient hχ).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_smul, mul_comm, Basic.norm_gradient_eq]
    exact mul_le_mul_of_nonneg_right (hB x).2 (norm_nonneg _)
  have m1 : MemLp (fun y => χ y • p y) 2 (volume.restrict (openSquare 0 3)) := by
    refine h.gradMemLp.of_le_mul (c := B) (hχ.continuous.aestronglyMeasurable.smul
      h.gradMemLp.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB x).1 (norm_nonneg _)
  have hae {E : Type} [NormedAddCommGroup E] {g : Plane → E}
      (hg : MemLp g 2 (volume.restrict (openSquare 0 3))) :
      AEStronglyMeasurable g (squareMeasure 0 3) :=
    ((Norms.memLp_squareMeasure_iff (by norm_num)).2 hg).aestronglyMeasurable
  have h1 : avgNorm 2 0 3 (fun y => χ y * f y) ≤ ENNReal.ofReal B * avgNorm 2 0 3 f := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hae hm.memLp) (.of_forall fun x => ?_) 2
    change ‖χ x * f x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x).1 (norm_nonneg _)
  have h2 : avgNorm 2 0 3 (fun y => f y • ∇ χ y) ≤ ENNReal.ofReal B * avgNorm 2 0 3 f := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hae m2) (.of_forall fun x => ?_) 2
    rw [norm_smul, mul_comm, Basic.norm_gradient_eq]
    exact mul_le_mul_of_nonneg_right (hB x).2 (norm_nonneg _)
  have h3 := (hP Plane Plane 0 3 (4 * B) (by norm_num) _ (holderNorm_smul_id_le hB0 hχ hB) p).2
  simp only [smul_apply, ContinuousLinearMap.id_apply] at h3
  have h4 : negNorm (1 / 10) 0 3 (fun y => χ y • p y + f y • ∇ χ y) ≤
      ENNReal.ofReal (C₀ * (4 * B)) * negNorm (1 / 10) 0 3 p +
        ENNReal.ofReal B * avgNorm 2 0 3 f :=
    (Norms.negNorm_add_le _ m1 m2).trans (add_le_add h3
      ((Norms.negNorm_le_avgNorm (by norm_num) _ m2).trans h2))
  change avgNorm 2 0 3 (fun y => χ y * f y) +
    ENNReal.ofReal 3 * negNorm (1 / 10) 0 3 (fun y => χ y • p y + f y • ∇ χ y) ≤ _
  calc _ ≤ ENNReal.ofReal B * avgNorm 2 0 3 f + ENNReal.ofReal 3 *
        (ENNReal.ofReal (C₀ * (4 * B)) * negNorm (1 / 10) 0 3 p +
          ENNReal.ofReal B * avgNorm 2 0 3 f) := by gcongr
    _ = ENNReal.ofReal (4 * B) * avgNorm 2 0 3 f +
        ENNReal.ofReal (C₀ * (4 * B)) * (ENNReal.ofReal 3 * negNorm (1 / 10) 0 3 p) := by
      rw [show 4 * B = B + 3 * B by ring, ENNReal.ofReal_add hB0 (by positivity),
        ENNReal.ofReal_mul (p := 3) (by norm_num)]
      ring
    _ ≤ ENNReal.ofReal ((4 + 4 * C₀) * B) * avgNorm 2 0 3 f +
        ENNReal.ofReal ((4 + 4 * C₀) * B) * (ENNReal.ofReal 3 * negNorm (1 / 10) 0 3 p) := by
      have h5 := mul_nonneg hC₀.le hB0
      exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith)) _)
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith)) _)
    _ = _ := by rw [funNorm, mul_add]

/-- The multiplication by a bounded continuous function on `L²(ℝ²)`. -/
theorem exists_mulL2 (hχ : Continuous χ) (hB : ∀ x, |χ x| ≤ B) :
    ∃ T : Lp ℝ 2 (volume : Measure Plane) →L[ℝ] Lp ℝ 2 (volume : Measure Plane),
      ∀ g, T g =ᵐ[volume] fun x => χ x * g x := by
  have hle (g : Lp ℝ 2 (volume : Measure Plane)) : ∀ᵐ x, ‖χ x * g x‖ ≤ B * ‖g x‖ :=
    .of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  have hm (g : Lp ℝ 2 (volume : Measure Plane)) : MemLp (fun x => χ x * g x) 2 volume :=
    (Lp.memLp g).of_le_mul (c := B) (hχ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (hle g)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun g => (hm g).toLp _
      map_add' := fun g g' => ?_
      map_smul' := fun c g => ?_ } B fun g => ?_, fun g => (hm g).coeFn_toLp⟩
  · rw [← MemLp.toLp_add]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 ?_
    filter_upwards [Lp.coeFn_add g g'] with x hx
    rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
  · rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine (MemLp.toLp_eq_toLp_iff _ _).2 ?_
    filter_upwards [Lp.coeFn_smul c g] with x hx
    rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(hm g).coeFn_toLp, hle g] with x h1 h2
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [h1]
    exact h2

end PlanarDrift.FlowSpace
