module

public import PlanarDrift.Defs.Gauge
public import PlanarDrift.Proofs.Bg.Products.Div
public import PlanarDrift.Proofs.Bg.Products.Mul
public import PlanarDrift.Proofs.Bg.SpacesNew.Chain
public import PlanarDrift.Proofs.Bg.SpacesNew.Sandwich
public import PlanarDrift.Proofs.Elliptic.Lines.Local
public import PlanarDrift.Proofs.Residual.Basic
import PlanarDrift.Proofs.Bg.Basic.Gradient
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! Tools for Section 11, §§11.1–11.3: integration by parts for functions in `H¹` and test functions
which are only of class `C¹`, and for fields of class `C¹` and functions in `H¹₀`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Comparison

open Spaces

/-! ### Closed forms of the background -/

lemma h1Mul : Bg.H1Mul.Stmt := Bg.H1Mul.proof_of Bg.H1Cutoff.proof

lemma h1Div : Bg.H1Div.Stmt :=
  Bg.H1Div.proof_of Bg.WeakGradUnique.proof Bg.H1Restrict.proof Bg.PositivePart.proof
    Bg.H10Sandwich.proof Bg.H1Chain.proof h1Mul

variable {V : Set Plane}

lemma finite_of_bounded (hb : Bornology.IsBounded V) : IsFiniteMeasure (volume.restrict V) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩

lemma exists_bound (hb : Bornology.IsBounded V) {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} (hf : Continuous f) : ∃ M : ℝ, ∀ x ∈ V, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M, fun x hx => hM x (subset_closure hx)⟩

lemma memLp_of_continuous (hV : IsOpen V) (hb : Bornology.IsBounded V) {E : Type*}
    [NormedAddCommGroup E] {f : Plane → E} (hf : Continuous f)
    [SecondCountableTopologyEither Plane E] (q : ℝ≥0∞) :
    MemLp f q (volume.restrict V) := by
  have := finite_of_bounded hb
  obtain ⟨M, hM⟩ := exists_bound hb hf
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem hV.measurableSet] with x hx using hM x hx

lemma integrable_inner {f g : Plane → Plane} (hf : MemLp f 2 (volume.restrict V))
    (hg : MemLp g 2 (volume.restrict V)) :
    Integrable (fun x => ⟪f x, g x⟫) (volume.restrict V) := by
  have h : ∀ i, Integrable (fun x => f x i * g x i) (volume.restrict V) := fun i =>
    (memLp_apply hf i).integrable_mul (memLp_apply hg i)
  refine ((h 0).add (h 1)).congr (.of_forall fun x => ?_)
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma integrable_mul {f g : Plane → ℝ} (hf : MemLp f 2 (volume.restrict V))
    (hg : MemLp g 2 (volume.restrict V)) :
    Integrable (fun x => f x * g x) (volume.restrict V) := hf.integrable_mul hg

/-- The integral of a linear combination. -/
lemma integral_lin {μ : Measure Plane} {f g h : Plane → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) (a b : ℝ) :
    ∫ x, (f x + a * g x + b * h x) ∂μ = ∫ x, f x ∂μ + a * ∫ x, g x ∂μ + b * ∫ x, h x ∂μ := by
  have h1 : Integrable (fun x => f x + a * g x) μ := hf.add (hg.const_mul a)
  rw [integral_add h1 (hh.const_mul b), integral_add hf (hg.const_mul a), integral_const_mul,
    integral_const_mul]

/-! ### Components -/

lemma fderiv_apply_coord {φ : Plane → Plane} {x : Plane} (h : DifferentiableAt ℝ φ x) (v : Plane)
    (i : Fin 2) : fderiv ℝ (fun y => φ y i) x v = fderiv ℝ φ x v i := by
  have := ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp x h.hasFDerivAt).fderiv
  change fderiv ℝ ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ) ∘ φ) x v = _
  rw [this]; rfl

lemma contDiff_coord {n : WithTop ℕ∞} {φ : Plane → Plane} (h : ContDiff ℝ n φ) (i : Fin 2) :
    ContDiff ℝ n fun y => φ y i :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp h

lemma tsupport_coord (φ : Plane → Plane) (i : Fin 2) :
    tsupport (fun y => φ y i) ⊆ tsupport φ :=
  closure_mono fun x hx h => hx (by
    have : φ x = 0 := by simpa using h
    simp [this])

/-! ### Functions of class `C¹` with compact support -/

lemma isH10_of_contDiff (hV : IsOpen V) {ψ : Plane → ℝ} (h : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ V) : IsH10 V ψ (∇ ψ) := by
  have hg : HasCompactSupport (∇ ψ) := hc.mono' ((subset_tsupport _).trans
    Lines.tsupport_gradient_subset)
  refine Bg.H10OfCompact.proof V (tsupport ψ) hV hc hs ψ _ ?_
    fun x hx => image_eq_zero_of_notMem_tsupport hx
  exact Bg.H1OfContDiff.proof V hV ψ h.contDiffOn
    (h.continuous.memLp_of_hasCompactSupport hc)
    ((Basic.continuous_gradient h).memLp_of_hasCompactSupport hg)

/-- The product of a function in `H¹` and a function of class `C¹` with compact support. -/
lemma isH10_mul (hV : IsOpen V) {u ψ : Plane → ℝ} {p : Plane → Plane} (hu : IsH1 V u p)
    (h : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ V) :
    IsH10 V (fun x => u x * ψ x) fun x => u x • ∇ ψ x + ψ x • p x := by
  have hψ := (isH10_of_contDiff hV h hc hs).toIsH1
  have hg : HasCompactSupport (∇ ψ) := hc.mono' ((subset_tsupport _).trans
    Lines.tsupport_gradient_subset)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous h.continuous
  obtain ⟨M', hM'⟩ := hg.exists_bound_of_continuous (Basic.continuous_gradient h)
  refine Bg.H10OfCompact.proof V (tsupport ψ) hV hc hs _ _ ?_ fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  refine (h1Mul V hV u ψ p (∇ ψ) hu hψ).2 ?_ (MemLp.add ?_ ?_)
  · exact hu.memLp.of_le_mul (c := M) (hu.memLp.aestronglyMeasurable.mul
      h.continuous.aestronglyMeasurable) (.of_forall fun x => by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  · exact hu.memLp.of_le_mul (c := M') (hu.memLp.aestronglyMeasurable.smul
      (Basic.continuous_gradient h).aestronglyMeasurable) (.of_forall fun x => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM' x) (norm_nonneg _))
  · exact hu.gradMemLp.of_le_mul (c := M) (h.continuous.aestronglyMeasurable.smul
      hu.gradMemLp.aestronglyMeasurable) (.of_forall fun x => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

/-! ### Integration by parts -/

lemma isH1_coord (hV : IsOpen V) (hb : Bornology.IsBounded V) {e : Plane → Plane}
    (he : ContDiff ℝ 1 e) (i : Fin 2) : IsH1 V (fun x => e x i) (∇ fun x => e x i) :=
  Bg.H1OfContDiff.proof V hV _ (contDiff_coord he i).contDiffOn
    (memLp_of_continuous hV hb (contDiff_coord he i).continuous 2)
    (memLp_of_continuous hV hb (Basic.continuous_gradient (contDiff_coord he i)) 2)

/-- `∫ e·∇w = -∫ (∇·e) w` for `e ∈ C¹` and `w ∈ H¹₀`. -/
lemma integral_inner_grad (hV : IsOpen V) (hb : Bornology.IsBounded V) {e r : Plane → Plane}
    {w : Plane → ℝ} (he : ContDiff ℝ 1 e) (hw : IsH10 V w r) :
    ∫ x in V, ⟪e x, r x⟫ = -∫ x in V, divergence e x * w x := by
  have h1 := fun i => isH1_coord hV hb he i
  have h2 := fun i => Bg.H1Parts.proof V hV _ w _ r (h1 i) hw i
  have i1 : ∀ i, Integrable (fun x => e x i * r x i) (volume.restrict V) := fun i =>
    (h1 i).memLp.integrable_mul (memLp_apply hw.gradMemLp i)
  have i2 : ∀ i, Integrable (fun x => ∇ (fun y => e y i) x i * w x) (volume.restrict V) :=
    fun i => (memLp_apply (h1 i).gradMemLp i).integrable_mul hw.memLp
  have e1 : ∀ x, ⟪e x, r x⟫ = e x 0 * r x 0 + e x 1 * r x 1 := fun x => Basic.inner_eq_sum _ _
  have e2 : ∀ x, divergence e x * w x =
      ∇ (fun y => e y 0) x 0 * w x + ∇ (fun y => e y 1) x 1 * w x := fun x => by
    have hd : DifferentiableAt ℝ e x := he.differentiable one_ne_zero x
    rw [gradient_apply, gradient_apply, fderiv_apply_coord hd, fderiv_apply_coord hd, divergence]
    ring
  simp only [e1, e2]
  rw [integral_add (i1 0) (i1 1), integral_add (i2 0) (i2 1), h2 0, h2 1]
  ring

lemma contDiff_rot {n : WithTop ℕ∞} {φ : Plane → Plane} (h : ContDiff ℝ n φ) :
    ContDiff ℝ n fun x => rot (φ x) := by
  simp only [← rotL_apply]
  exact rotL.contDiff.comp h

lemma divergence_rot {φ : Plane → Plane} {x : Plane} (h : DifferentiableAt ℝ φ x) :
    divergence (fun y => rot (φ y)) x = -curl φ x := by
  have : fderiv ℝ (fun y => rot (φ y)) x = rotL.comp (fderiv ℝ φ x) := by
    simp only [← rotL_apply]
    exact (rotL.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  rw [divergence, curl, this]
  simp only [ContinuousLinearMap.comp_apply, rotL_apply, rot_apply_zero, rot_apply_one]
  ring

/-- `∫ p·φ = -∫ u ∇·φ` for `u ∈ H¹` with the gradient `p` and `φ ∈ C_c¹`. -/
lemma integral_grad_inner (hV : IsOpen V) {u : Plane → ℝ} {p φ : Plane → Plane}
    (hu : IsH1 V u p) (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) :
    ∫ x in V, ⟪p x, φ x⟫ = -∫ x in V, u x * divergence φ x := by
  have hci : ∀ i, HasCompactSupport fun x => φ x i := fun i =>
    hc.mono' ((subset_tsupport _).trans (tsupport_coord φ i))
  have h1 := fun i => isH10_of_contDiff hV (contDiff_coord h i) (hci i)
    ((tsupport_coord φ i).trans hs)
  have h2 := fun i => Bg.H1Parts.proof V hV u _ p _ hu (h1 i) i
  have i1 : ∀ i, Integrable (fun x => u x * ∇ (fun y => φ y i) x i) (volume.restrict V) :=
    fun i => hu.memLp.integrable_mul (memLp_apply (h1 i).gradMemLp i)
  have i2 : ∀ i, Integrable (fun x => p x i * φ x i) (volume.restrict V) := fun i =>
    (memLp_apply hu.gradMemLp i).integrable_mul (h1 i).memLp
  have e2 : ∀ x, u x * divergence φ x =
      u x * ∇ (fun y => φ y 0) x 0 + u x * ∇ (fun y => φ y 1) x 1 := fun x => by
    have hd : DifferentiableAt ℝ φ x := h.differentiable one_ne_zero x
    rw [gradient_apply, gradient_apply, fderiv_apply_coord hd, fderiv_apply_coord hd, divergence]
    ring
  simp only [Basic.inner_eq_sum, e2]
  rw [integral_add (i1 0) (i1 1), integral_add (i2 0) (i2 1), h2 0, h2 1]
  ring

/-- `∫ J p·φ = -∫ u curl φ` for `u ∈ H¹` with the gradient `p` and `φ ∈ C_c¹`. -/
lemma integral_rot_inner (hV : IsOpen V) {u : Plane → ℝ} {p φ : Plane → Plane}
    (hu : IsH1 V u p) (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) :
    ∫ x in V, ⟪rot (p x), φ x⟫ = -∫ x in V, u x * curl φ x := by
  have hsub : tsupport (fun x => rot (φ x)) ⊆ tsupport φ := closure_mono fun x hx h => hx (by
    have h' : φ x = 0 := by simpa using h
    simp only [h', rot_zero])
  have := integral_grad_inner hV hu (contDiff_rot h) (hc.mono' ((subset_tsupport _).trans hsub))
    (hsub.trans hs)
  have e1 : ∀ x, ⟪rot (p x), φ x⟫ = -⟪p x, rot (φ x)⟫ := fun x => by
    rw [inner_rot_comm, real_inner_comm]
  have e2 : ∀ x, u x * divergence (fun y => rot (φ y)) x = -(u x * curl φ x) := fun x => by
    rw [divergence_rot (h.differentiable one_ne_zero x)]; ring
  simp only [e1, integral_neg, this, e2, neg_neg]

lemma tsupport_divergence (φ : Plane → Plane) : tsupport (divergence φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
  by_contra h
  have : fderiv ℝ φ x = 0 := by
    by_contra h2
    exact h (support_fderiv_subset ℝ h2)
  exact hx (by simp [divergence, this])

lemma tsupport_curl (φ : Plane → Plane) : tsupport (curl φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
  by_contra h
  have : fderiv ℝ φ x = 0 := by
    by_contra h2
    exact h (support_fderiv_subset ℝ h2)
  exact hx (by simp [curl, this])

end PlanarDrift.Comparison
