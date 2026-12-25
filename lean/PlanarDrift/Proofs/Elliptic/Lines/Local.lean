module

public import PlanarDrift.Defs.Coarse
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Bg.SpacesNew.Local
import PlanarDrift.Proofs.Bg.Hoelder.InteriorHolder

/-! Tools for the equations of Subsection 6.1, §6.1: fields which are square integrable on the
compact subsets of an open set, and equations `∫ (A φ + G·∇φ) = 0` for all test functions. Such an
equation holds in an open set if it holds in the squares whose closure lies in the set. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Lines

variable {E : Type*} [NormedAddCommGroup E] {U : Set Plane}

/-- `f` is square integrable on the compact subsets of `U`. -/
@[expose] def L2Loc (U : Set Plane) (f : Plane → E) : Prop :=
  ∀ K, IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K)

/-- `∫_U (A φ + G·∇φ) = 0` for all test functions. -/
@[expose] def WeakEq (U : Set Plane) (A : Plane → ℝ) (G : Plane → Plane) : Prop :=
  ∀ φ, IsTest U φ → ∫ x in U, (A x * φ x + ⟪G x, ∇ φ x⟫) = 0

lemma isCompact_closure_square (z : Plane) (l : ℝ) : IsCompact (closure (openSquare z l)) :=
  (Spaces.isBounded_openSquare z l).isCompact_closure

lemma memLp_union {f : Plane → E} {K L : Set Plane} (hK : MemLp f 2 (volume.restrict K))
    (hL : MemLp f 2 (volume.restrict L)) : MemLp f 2 (volume.restrict (K ∪ L)) := by
  have hm : AEStronglyMeasurable f (volume.restrict (K ∪ L)) :=
    aestronglyMeasurable_union_iff.2 ⟨hK.aestronglyMeasurable, hL.aestronglyMeasurable⟩
  rw [memLp_two_iff_integrable_sq_norm hm]
  exact IntegrableOn.union ((memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK)
    ((memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL)

/-- Square integrable near each point means square integrable on compact sets. -/
lemma L2Loc.of_squares (hU : IsOpen U) {f : Plane → E}
    (h : ∀ z l, closure (openSquare z l) ⊆ U → MemLp f 2 (volume.restrict (openSquare z l))) :
    L2Loc U f := by
  intro K hK hKU
  refine hK.induction_on (p := fun s => MemLp f 2 (volume.restrict s)) (by simp)
    (fun s t hst ht => ht.mono_measure (Measure.restrict_mono hst le_rfl))
    (fun s t hs ht => memLp_union hs ht) fun x hx => ?_
  obtain ⟨l, hl, hlU⟩ := Hoelder.exists_closure_openSquare_subset hU (hKU hx)
  refine ⟨openSquare x l, mem_nhdsWithin_of_mem_nhds
    ((Spaces.isOpen_openSquare x l).mem_nhds fun i => by simpa using hl), h x l hlU⟩

lemma L2Loc.square {f : Plane → E} (h : L2Loc U f) {z : Plane} {l : ℝ}
    (hQ : closure (openSquare z l) ⊆ U) : MemLp f 2 (volume.restrict (openSquare z l)) :=
  (h _ (isCompact_closure_square z l) hQ).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)

lemma L2Loc.of_memLp {f : Plane → E} (h : MemLp f 2 (volume.restrict U)) : L2Loc U f :=
  fun _ _ hK => h.mono_measure (Measure.restrict_mono hK le_rfl)

lemma L2Loc.of_continuousOn {f : Plane → E} (h : ContinuousOn f U) : L2Loc U f := by
  intro K hK hKU
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h.mono hKU)
  exact MemLp.of_bound ((h.mono hKU).aestronglyMeasurable_of_isCompact hK hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono hC)

lemma L2Loc.add {f g : Plane → E} (hf : L2Loc U f) (hg : L2Loc U g) :
    L2Loc U fun x => f x + g x := fun K hK hKU => (hf K hK hKU).add (hg K hK hKU)

lemma L2Loc.sub {f g : Plane → E} (hf : L2Loc U f) (hg : L2Loc U g) :
    L2Loc U fun x => f x - g x := fun K hK hKU => (hf K hK hKU).sub (hg K hK hKU)

lemma L2Loc.const_smul [NormedSpace ℝ E] {f : Plane → E} (hf : L2Loc U f) (c : ℝ) :
    L2Loc U fun x => c • f x := fun K hK hKU => (hf K hK hKU).const_smul c

lemma L2Loc.const_mul {f : Plane → ℝ} (hf : L2Loc U f) (c : ℝ) :
    L2Loc U fun x => c * f x := fun K hK hKU => (hf K hK hKU).const_mul c

/-- The product with a function which is continuous in `U`. -/
lemma L2Loc.smul_continuousOn {f : Plane → ℝ} {e : Plane → Plane} (hf : L2Loc U f)
    (he : ContinuousOn e U) : L2Loc U fun x => f x • e x := by
  intro K hK hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (he.mono hKU)
  have hm := (he.mono hKU).aestronglyMeasurable_of_isCompact (μ := volume) hK hK.measurableSet
  refine (hf K hK hKU).of_le_mul (c := C) ((hf K hK hKU).aestronglyMeasurable.smul hm) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

/-- The scalar product with a field which is continuous in `U`. -/
lemma L2Loc.inner_continuousOn {p e : Plane → Plane} (hp : L2Loc U p)
    (he : ContinuousOn e U) : L2Loc U fun x => ⟪e x, p x⟫ := by
  intro K hK hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (he.mono hKU)
  have hm := (he.mono hKU).aestronglyMeasurable_of_isCompact (μ := volume) hK hK.measurableSet
  refine (hp K hK hKU).of_le_mul (c := C) (hm.inner (hp K hK hKU).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))

lemma _root_.PlanarDrift.IsH1Loc.l2Loc (hU : IsOpen U) {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1Loc U u p) : L2Loc U u ∧ L2Loc U p :=
  ⟨.of_squares hU fun z l hQ => (h z l hQ).memLp,
    .of_squares hU fun z l hQ => (h z l hQ).gradMemLp⟩

/-- A field in `L²_loc` against a continuous function with compact support is integrable. -/
lemma L2Loc.integrable_mul {A φ : Plane → ℝ} (hA : L2Loc U A) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun x => A x * φ x) (volume.restrict U) := by
  have h1 : IntegrableOn (fun x => A x * φ x) (tsupport φ) :=
    MemLp.integrable_mul (p := 2) (q := 2) (hA _ hc hs) (hφ.memLp_of_hasCompactSupport hc)
  refine Integrable.integrableOn ((integrableOn_iff_integrable_of_support_subset ?_).1 h1)
  exact (Function.support_mul_subset_right _ _).trans (subset_tsupport φ)

lemma L2Loc.integrable_inner {G Φ : Plane → Plane} (hG : L2Loc U G) (hφ : Continuous Φ)
    (hc : HasCompactSupport Φ) (hs : tsupport Φ ⊆ U) :
    Integrable (fun x => ⟪G x, Φ x⟫) (volume.restrict U) := by
  have h1 : IntegrableOn (fun x => ⟪G x, Φ x⟫) (tsupport Φ) := by
    have h2 := hG _ hc hs
    have h3 : MemLp Φ 2 (volume.restrict (tsupport Φ)) := hφ.memLp_of_hasCompactSupport hc
    refine (MemLp.integrable_mul h2.norm h3.norm).mono' (h2.aestronglyMeasurable.inner
      h3.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => norm_inner_le_norm _ _
  refine Integrable.integrableOn ((integrableOn_iff_integrable_of_support_subset ?_).1 h1)
  intro x hx
  refine subset_tsupport Φ fun h0 => hx ?_
  simp [h0]

lemma tsupport_gradient_subset {φ : Plane → ℝ} : tsupport (∇ φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
  refine support_fderiv_subset ℝ fun h0 => hx ?_
  simp [gradient, h0]

lemma integrable_test {A φ : Plane → ℝ} (hA : L2Loc U A) (hφ : IsTest U φ) :
    Integrable (fun x => A x * φ x) (volume.restrict U) :=
  hA.integrable_mul (IsTest.continuous hφ) hφ.compact hφ.support

lemma integrable_grad_test {G : Plane → Plane} {φ : Plane → ℝ} (hG : L2Loc U G)
    (hφ : IsTest U φ) : Integrable (fun x => ⟪G x, ∇ φ x⟫) (volume.restrict U) :=
  hG.integrable_inner (IsTest.continuous_gradient hφ)
    (IsTest.hasCompactSupport_gradient hφ) (tsupport_gradient_subset.trans hφ.support)

/-- A weak equation holds in `U` if it holds in the squares with closure in `U`. -/
theorem WeakEq.of_squares (hU : IsOpen U) {A : Plane → ℝ} {G : Plane → Plane}
    (hA : L2Loc U A) (hG : L2Loc U G)
    (h : ∀ z l, 0 < l → closure (openSquare z l) ⊆ U → WeakEq (openSquare z l) A G) :
    WeakEq U A G := by
  intro φ hφ
  obtain ⟨s, ψ, hψ, hsum⟩ := hφ.exists_sum
    (V := fun i : {i : Plane × ℝ // 0 < i.2 ∧ closure (openSquare i.1 i.2) ⊆ U} =>
      openSquare i.1.1 i.1.2) (fun i => Spaces.isOpen_openSquare _ _) fun x hx => by
        obtain ⟨l, hl, hlU⟩ := Hoelder.exists_closure_openSquare_subset hU hx
        exact mem_iUnion.2 ⟨⟨(x, l), hl, hlU⟩, fun i => by simpa using hl⟩
  have hgrad : ∀ x, ∇ φ x = ∑ i ∈ s, ∇ (ψ i) x := fun x => by
    have : φ = fun x => ∑ i ∈ s, ψ i x := funext hsum
    ext j
    simp only [this, WithLp.ofLp_sum, Finset.sum_apply, Spaces.gradient_apply]
    rw [fderiv_fun_sum fun i _ => (IsTest.differentiable (hψ i)).differentiableAt]
    simp
  have e : ∀ x, A x * φ x + ⟪G x, ∇ φ x⟫ = ∑ i ∈ s, (A x * ψ i x + ⟪G x, ∇ (ψ i) x⟫) := fun x => by
    rw [hsum x, hgrad x, inner_sum, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [e]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hi : IsTest (openSquare i.1.1 i.1.2) (ψ i) := (hψ i).mono inter_subset_right
    rw [← h _ _ i.2.1 i.2.2 _ hi]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet
      (subset_closure.trans i.2.2) fun x hx => ?_
    rw [IsTest.eq_zero_of_notMem hi hx.2,
      IsTest.gradient_eq_zero_of_notMem hi hx.2]
    simp
  · intro i _
    have hi : IsTest U (ψ i) := (hψ i).mono inter_subset_left
    exact (integrable_test hA hi).add (integrable_grad_test hG hi)

end PlanarDrift.Lines
