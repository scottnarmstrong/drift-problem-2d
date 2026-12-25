module

public import PlanarDrift.Defs.FlowSpace
public import PlanarDrift.Defs.Running
public import PlanarDrift.Proofs.Bg.Kernels.YukawaConv
public import PlanarDrift.Statements.Model.Resolvent
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! For `Flow.LengthOne.Stmt` (`u.s7.lengthone`, §7.8), for one drift: at the length one the
function `V = 𝖯_1 b₀`, `b₀` the first component of the drift, is the convolution of the kernel of
`(1-Δ)⁻¹` with the source `b₀ - η b·∇V`. -/

public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.FlowOne

/-- `𝖯_1 b₀`, the first component of `𝖯_1 b`. -/
@[expose] noncomputable def mean (η : ℝ) (b : Plane → Plane) : Plane → ℝ :=
  resolventMean η b 1 fun y => b y 0

/-- `b·∇(𝖯_1 b₀)`. -/
@[expose] noncomputable def transport (η : ℝ) (b : Plane → Plane) (y : Plane) : ℝ :=
  ⟪b y, ∇ (mean η b) y⟫

/-- `F = b₀ - η b·∇(𝖯_1 b₀)`. -/
@[expose] noncomputable def source (η : ℝ) (b : Plane → Plane) (y : Plane) : ℝ :=
  b y 0 - η * transport η b y

/-- The bounds of `𝖯_1 b₀` and its gradient from `Resolvent.Solves`, for `η ≤ 1`. -/
@[expose] def MeanBounds (C : ℝ) : Prop :=
  ∀ (η : ℝ) (b : Plane → Plane), 0 ≤ η → η ≤ 1 → Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    ContDiff ℝ 1 (mean η b) ∧ (∀ x, |mean η b x| ≤ C ∧ ‖∇ (mean η b) x‖ ≤ C) ∧
    ∀ φ, IsTest univ φ → ∫ x, (⟪∇ (mean η b) x, ∇ φ x⟫ +
      (η * transport η b x + mean η b x) * φ x) = ∫ x, b x 0 * φ x

theorem exists_meanBounds (h : Resolvent.Solves.Stmt) : ∃ C : ℝ, 0 ≤ C ∧ MeanBounds C := by
  obtain ⟨C, c, hc, h⟩ := h 1
  have key (η : ℝ) (b : Plane → Plane) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hb : Measurable b)
      (hb1 : ∀ x, ‖b x‖ ≤ 1) (z : Plane) :=
    h η 1 b h0 one_pos (by linarith) hb hb1 (fun y => b y 0) z 1
      ((by fun_prop : Continuous fun v : Plane => v 0).measurable.comp hb).aestronglyMeasurable
      (.of_forall fun x => by
        have h2 := (PiLp.norm_apply_le (b x) 0).trans (hb1 x)
        have h3 : 1 ≤ Real.exp (c * ‖x - z‖ / 1) := Real.one_le_exp (by positivity)
        rw [Real.norm_eq_abs] at h2
        linarith)
  have hC : 0 ≤ C := by
    have h2 := ((key 0 (fun _ => 0) le_rfl zero_le_one measurable_const (by simp) 0).2.2.1 0).1
    simpa using (abs_nonneg _).trans h2
  refine ⟨C, hC, fun η b h0 h1 hb hb1 =>
    ⟨(key η b h0 h1 hb hb1 0).2.1, fun x => ?_, fun φ hφ => ?_⟩⟩
  · simpa [mean] using (key η b h0 h1 hb hb1 x).2.2.1 x
  · have h2 := (key η b h0 h1 hb hb1 0).2.2.2 φ hφ
    simpa [mean, transport] using h2

section one

variable {C η : ℝ} {b : Plane → Plane}

theorem measurable_transport (h : MeanBounds C) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) : Measurable (transport η b) := by
  have h2 : Continuous (∇ (mean η b)) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    ((h η b h0 h1 hb hb1).1.continuous_fderiv (by simp))
  exact (continuous_inner (𝕜 := ℝ) (E := Plane)).measurable.comp (hb.prodMk h2.measurable)

theorem abs_transport_le (h : MeanBounds C) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (y : Plane) : |transport η b y| ≤ C :=
  (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hb1 y) ((h η b h0 h1 hb hb1).2.1 y).2
    (norm_nonneg _) zero_le_one).trans_eq (one_mul C))

theorem abs_coord_le (hb1 : ∀ x, ‖b x‖ ≤ 1) (y : Plane) : |b y 0| ≤ 1 :=
  (PiLp.norm_apply_le (b y) 0).trans (hb1 y)

theorem measurable_coord (hb : Measurable b) : Measurable fun y => b y 0 :=
  (by fun_prop : Continuous fun v : Plane => v 0).measurable.comp hb

theorem measurable_source (h : MeanBounds C) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) : Measurable (source η b) :=
  (measurable_coord hb).sub ((measurable_transport h h0 h1 hb hb1).const_mul η)

theorem abs_source_le (h : MeanBounds C) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hb : Measurable b)
    (hb1 : ∀ x, ‖b x‖ ≤ 1) (y : Plane) : |source η b y| ≤ 1 + C := by
  have h2 := abs_transport_le h h0 h1 hb hb1 y
  have h3 : |η * transport η b y| ≤ C := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
  exact (abs_sub _ _).trans (add_le_add (abs_coord_le hb1 y) h3)

private theorem integrable_mul_test {f φ : Plane → ℝ} {B : ℝ} (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hφ : IsTest univ φ) : Integrable fun x => f x * φ x :=
  (hφ.contDiff.continuous.integrable_of_hasCompactSupport hφ.compact).bdd_mul
    hf.aestronglyMeasurable (.of_forall hB)

private theorem integrable_inner_test {u φ : Plane → ℝ} (hu : ContDiff ℝ 1 u)
    (hφ : IsTest univ φ) : Integrable fun x => ⟪∇ u x, ∇ φ x⟫ := by
  have h1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by exact_mod_cast le_top)
  refine ((Basic.continuous_gradient hu).inner
    (Basic.continuous_gradient h1)).integrable_of_hasCompactSupport ?_
  refine hφ.compact.mono' fun x hx => ?_
  by_contra h2
  refine hx ?_
  simp only [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) h2, map_zero, inner_zero_right]

private theorem gradient_sub {u v : Plane → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (x : Plane) : ∇ (fun y => u y - v y) x = ∇ u x - ∇ v x := by
  simp only [gradient]
  rw [fderiv_fun_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x), map_sub]

/-- `𝖯_1 b₀ = (1-Δ)⁻¹(b₀ - η b·∇𝖯_1 b₀)`, §7.8, at every point. -/
theorem mean_eq (h : MeanBounds C) (hU : Resolvent.Unique.Stmt) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (x : Plane) :
    mean η b x = ∫ y, yukawa 1 (x - y) * source η b y := by
  obtain ⟨v1, v2, v3⟩ := h η b h0 h1 hb hb1
  have mF := measurable_source h h0 h1 hb hb1
  have bF := abs_source_le h h0 h1 hb hb1
  set U : Plane → ℝ := fun x => ∫ y, yukawa 1 (x - y) * source η b y with hUdef
  obtain ⟨u1, u2, -, u3, u4⟩ := (Bg.YukawaConv.proof 1 one_pos).1 (source η b) U (1 + C)
    mF.aestronglyMeasurable (.of_forall bF) fun _ => rfl
  obtain ⟨c, hc, hU⟩ := hU 0
  have w1 : ContDiff ℝ 1 fun x => mean η b x - U x := v1.sub u1
  have key := hU 0 1 b le_rfl one_pos (by simp) hb hb1 (fun x => mean η b x - U x)
    (∇ fun x => mean η b x - U x) 0 (C + (1 + C))
    (fun z l _ => LocalSpace.isH1_of_contDiff w1 z l)
    (.of_forall fun x => by
      have e1 := (v2 x).1
      have e2 := u2 x
      rw [div_one] at e2
      have e3 : 1 ≤ Real.exp (c * ‖x - 0‖ / 1) := Real.one_le_exp (by positivity)
      have e4 : 0 ≤ C + (1 + C) := (abs_nonneg _).trans ((abs_sub _ _).trans (add_le_add e1 e2))
      calc |mean η b x - U x| ≤ C + (1 + C) := (abs_sub _ _).trans (add_le_add e1 e2)
        _ ≤ _ := le_mul_of_one_le_right e4 e3)
    (Or.inl fun φ hφ => by
      have a1 := v3 φ hφ
      have a2 := u4 φ hφ
      have i1 := integrable_inner_test v1 hφ
      have i2 := integrable_inner_test u1 hφ
      have i3 := integrable_mul_test (measurable_transport h h0 h1 hb hb1)
        (abs_transport_le h h0 h1 hb hb1) hφ
      have i4 := integrable_mul_test v1.continuous.measurable (fun x => (v2 x).1) hφ
      have i5 := integrable_mul_test u1.continuous.measurable u2 hφ
      have i6 := integrable_mul_test (measurable_coord hb) (abs_coord_le hb1) hφ
      have b1 : ∫ x, (⟪∇ (mean η b) x, ∇ φ x⟫ + (η * transport η b x + mean η b x) * φ x) =
          (∫ x, ⟪∇ (mean η b) x, ∇ φ x⟫) + (η * ∫ x, transport η b x * φ x) +
            ∫ x, mean η b x * φ x := by
        have i7 : Integrable fun x => ⟪∇ (mean η b) x, ∇ φ x⟫ + η * (transport η b x * φ x) :=
          i1.add (i3.const_mul η)
        rw [← integral_const_mul, ← integral_add i1 (i3.const_mul η), ← integral_add i7 i4]
        refine integral_congr_ae (.of_forall fun x => ?_)
        ring
      have b2 : ∫ x, (1 * (U x * φ x) + ⟪∇ U x, ∇ φ x⟫) =
          (∫ x, U x * φ x) + ∫ x, ⟪∇ U x, ∇ φ x⟫ := by
        simp only [one_mul]
        exact integral_add i5 i2
      have b3 : ∫ x, source η b x * φ x =
          (∫ x, b x 0 * φ x) - η * ∫ x, transport η b x * φ x := by
        rw [← integral_const_mul, ← integral_sub i6 (i3.const_mul η)]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [source]
        ring
      have b4 : ∫ x, (⟪∇ (mean η b) x - ∇ U x, ∇ φ x⟫ + (mean η b x - U x) * φ x) =
          (∫ x, ⟪∇ (mean η b) x, ∇ φ x⟫) - (∫ x, ⟪∇ U x, ∇ φ x⟫) +
            ((∫ x, mean η b x * φ x) - ∫ x, U x * φ x) := by
        have i7 : Integrable fun x => ⟪∇ (mean η b) x, ∇ φ x⟫ - ⟪∇ U x, ∇ φ x⟫ := i1.sub i2
        have i8 : Integrable fun x => mean η b x * φ x - U x * φ x := i4.sub i5
        rw [← integral_sub i1 i2, ← integral_sub i4 i5, ← integral_add i7 i8]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [inner_sub_left]
        ring
      simp only [Measure.restrict_univ, gradient_sub v1 u1, zero_mul, zero_add, one_pow, inv_one,
        one_mul, Pi.zero_apply, integral_zero]
      rw [b4]
      rw [b1] at a1
      rw [b2, b3] at a2
      linarith)
  have e := Continuous.ae_eq_iff_eq volume w1.continuous continuous_const |>.1 key
  exact sub_eq_zero.1 (congrFun e x)

end one

end PlanarDrift.FlowOne
