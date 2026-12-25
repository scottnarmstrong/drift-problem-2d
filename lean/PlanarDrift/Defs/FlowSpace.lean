module

public import PlanarDrift.Defs.Norms
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-! The local spaces of Section 7 (`b.s7.localspace`, §7.1, §7.2): `H^{9/10}(U)` for a
square `U` with centre `0`, and the sources at `0`.

`LocalSpace l` is the completion of `H¹(U)`, `U = openSquare 0 l`, for the norm `funNorm (1/10) 0 l`
of `Defs/Norms.lean`, which takes the place of the norm of `H^{9/10}(U)` (difference V6). An element
`w` is used through its function `w.fn`, which is in `L²(U)` and is set to zero outside `U`; it
determines `w` (`Flow.SpaceBasic.Stmt`). So operators on these spaces are described by the functions
which they give, and no operator is chosen in a definition. Functions on other squares are shifted
to the centre `0`.

`SourceSpace` is the closed subspace of `LocalSpace 3` of the functions which vanish outside
`(-1,1)²`: the paper's sources at `0`, §7.2. The square of side three contains a neighbourhood of
their support, so the norm is comparable with that of `H^{9/10}(ℝ²)`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### The norm of `H^{9/10}` is a seminorm on `H¹` -/

namespace LocalSpace

theorem volume_square_ne_top (z : Plane) (l : ℝ) : volume (openSquare z l) ≠ ∞ := by
  refine ((Metric.isBounded_closedBall (x := z) (r := √2 * |l|)).subset ?_).measure_lt_top.ne
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  have h0 := hx 0
  have h1 := hx 1
  have hl : 0 ≤ |l| := abs_nonneg l
  have hl' := le_abs_self l
  rw [show √2 * |l| = √(2 * |l| ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hl]]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0 - z 0), abs_nonneg (x 1 - z 1)]

theorem isOpen_square (z : Plane) (l : ℝ) : IsOpen (openSquare z l) := by
  have : openSquare z l = ⋂ i : Fin 2, {x : Plane | |x i - z i| < l / 2} := by
    ext x; simp [openSquare]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem isFiniteMeasure_restrict (z : Plane) (l : ℝ) :
    IsFiniteMeasure (volume.restrict (openSquare z l)) :=
  ⟨by simpa using (volume_square_ne_top z l).lt_top⟩

theorem squareMeasure_eq (z : Plane) (l : ℝ) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ squareMeasure z l = c • volume.restrict (openSquare z l) := by
  by_cases h : volume (openSquare z l) = 0
  · exact ⟨0, by simp, by simp [squareMeasure, Measure.restrict_eq_zero.2 h]⟩
  · exact ⟨_, ENNReal.inv_ne_top.2 h, rfl⟩

theorem setAverage_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : Plane) (l : ℝ) (f : Plane → E) :
    ⨍ x in openSquare z l, f x = ∫ x, f x ∂squareMeasure z l := by
  rw [average_eq', Measure.restrict_apply_univ]; rfl

section seminorm

variable {E : Type*} [NormedAddCommGroup E]

theorem memLp_squareMeasure {f : Plane → E} {p : ℝ≥0∞} {z : Plane} {l : ℝ}
    (hf : MemLp f p (volume.restrict (openSquare z l))) : MemLp f p (squareMeasure z l) := by
  obtain ⟨c, hc, h⟩ := squareMeasure_eq z l
  rw [h]
  exact hf.smul_measure hc

variable [InnerProductSpace ℝ E]

theorem avgNorm_le_posNorm (s : ℝ) (z : Plane) (l : ℝ) (Ψ : Plane → E) :
    avgNorm 2 z l Ψ ≤ posNorm s z l Ψ := by
  calc avgNorm 2 z l Ψ = (avgNorm 2 z l Ψ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow le_self_add (by norm_num)

theorem posNorm_neg (s : ℝ) (z : Plane) (l : ℝ) (Ψ : Plane → E) :
    posNorm s z l (fun x => -Ψ x) = posNorm s z l Ψ := by
  have h1 : ∀ i x, cellMean z l i (fun x => -Ψ x) x = -cellMean z l i Ψ x := by
    intro i x
    simp only [cellMean, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hx : x ∈ cell z l i k <;> simp [hx, average_eq, integral_neg]
  have h2 : ∀ f : Plane → E, avgNorm 2 z l (fun x => -f x) = avgNorm 2 z l f := fun f =>
    eLpNorm_neg f 2 _
  have h3 : ∀ i, (fun x => -Ψ x - cellMean z l i (fun x => -Ψ x) x) =
      fun x => -(Ψ x - cellMean z l i Ψ x) := fun i => by
    funext x; rw [h1]; abel
  simp only [posNorm, fracSq, h3, h2]

theorem integrable_inner {z : Plane} {l : ℝ} {G Ψ : Plane → E}
    (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hΨ : MemLp Ψ 2 (volume.restrict (openSquare z l))) :
    Integrable (fun x => ⟪G x, Ψ x⟫) (squareMeasure z l) :=
  memLp_one_iff_integrable.1 (MemLp.of_bilin (r := 1) (fun a b => ⟪a, b⟫) 1
    (memLp_squareMeasure hG) (memLp_squareMeasure hΨ) continuous_inner
    (.of_forall fun x => by simpa using nnnorm_inner_le_nnnorm (𝕜 := ℝ) (G x) (Ψ x)))

theorem pairing_le_avgNorm {s : ℝ} {z : Plane} {l : ℝ} {G Ψ : Plane → E}
    (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hΨ : MemLp Ψ 2 (volume.restrict (openSquare z l))) (h : posNorm s z l Ψ ≤ 1) :
    ENNReal.ofReal (⨍ x in openSquare z l, ⟪G x, Ψ x⟫) ≤ avgNorm 2 z l G := by
  rw [setAverage_eq]
  calc ENNReal.ofReal (∫ x, ⟪G x, Ψ x⟫ ∂squareMeasure z l)
      ≤ ‖∫ x, ⟪G x, Ψ x⟫ ∂squareMeasure z l‖ₑ := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ eLpNorm (fun x => ⟪G x, Ψ x⟫) 1 (squareMeasure z l) := by
        rw [eLpNorm_one_eq_lintegral_enorm (integrable_inner hG hΨ).aestronglyMeasurable]
        exact enorm_integral_le_lintegral_enorm _
    _ ≤ eLpNorm G 2 (squareMeasure z l) * eLpNorm Ψ 2 (squareMeasure z l) := by
        have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1)
          (fun a b : E => ⟪a, b⟫) 1 continuous_inner
          (memLp_squareMeasure hG).aestronglyMeasurable
          (memLp_squareMeasure hΨ).aestronglyMeasurable (.of_forall fun x => by
            simpa using nnnorm_inner_le_nnnorm (𝕜 := ℝ) (G x) (Ψ x))
        simpa using this
    _ ≤ avgNorm 2 z l G * 1 := by
        gcongr
        · exact le_rfl
        · exact (avgNorm_le_posNorm s z l Ψ).trans h
    _ = avgNorm 2 z l G := mul_one _

theorem negNorm_le_avgNorm {s : ℝ} {z : Plane} {l : ℝ} {G : Plane → E}
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) :
    negNorm s z l G ≤ avgNorm 2 z l G :=
  iSup_le fun _ => iSup_le fun hΨ => iSup_le fun h => pairing_le_avgNorm hG hΨ h

theorem negNorm_add_le {s : ℝ} {z : Plane} {l : ℝ} {G G' : Plane → E}
    (hG : MemLp G 2 (volume.restrict (openSquare z l)))
    (hG' : MemLp G' 2 (volume.restrict (openSquare z l))) :
    negNorm s z l (fun x => G x + G' x) ≤ negNorm s z l G + negNorm s z l G' := by
  refine iSup_le fun Ψ => iSup_le fun hΨ => iSup_le fun h => ?_
  have e : ⨍ x in openSquare z l, ⟪G x + G' x, Ψ x⟫ =
      (⨍ x in openSquare z l, ⟪G x, Ψ x⟫) + ⨍ x in openSquare z l, ⟪G' x, Ψ x⟫ := by
    simp only [setAverage_eq, inner_add_left]
    exact integral_add (integrable_inner hG hΨ) (integrable_inner hG' hΨ)
  rw [e]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · exact le_iSup_of_le Ψ (le_iSup_of_le hΨ (le_iSup_of_le h le_rfl))
  · exact le_iSup_of_le Ψ (le_iSup_of_le hΨ (le_iSup_of_le h le_rfl))

theorem negNorm_smul_le (s : ℝ) (z : Plane) (l : ℝ) (G : Plane → E) (c : ℝ) :
    negNorm s z l (fun x => c • G x) ≤ ENNReal.ofReal |c| * negNorm s z l G := by
  refine iSup_le fun Ψ => iSup_le fun hΨ => iSup_le fun h => ?_
  have e : ⨍ x in openSquare z l, ⟪c • G x, Ψ x⟫ = c * ⨍ x in openSquare z l, ⟪G x, Ψ x⟫ := by
    simp only [setAverage_eq, real_inner_smul_left]
    exact integral_const_mul _ _
  have key : ∀ Φ : Plane → E, MemLp Φ 2 (volume.restrict (openSquare z l)) →
      posNorm s z l Φ ≤ 1 → ENNReal.ofReal (|c| * ⨍ x in openSquare z l, ⟪G x, Φ x⟫) ≤
        ENNReal.ofReal |c| * negNorm s z l G := fun Φ h1 h2 => by
    rw [ENNReal.ofReal_mul (abs_nonneg c)]
    gcongr
    exact le_iSup_of_le Φ (le_iSup_of_le h1 (le_iSup_of_le h2 le_rfl))
  rw [e]
  rcases le_total 0 c with hc | hc
  · simpa [abs_of_nonneg hc] using key Ψ hΨ h
  · have h3 := key (fun x => -Ψ x) hΨ.neg (by rwa [posNorm_neg])
    have h4 : ⨍ x in openSquare z l, ⟪G x, -Ψ x⟫ = -⨍ x in openSquare z l, ⟪G x, Ψ x⟫ := by
      simp only [setAverage_eq, inner_neg_right, integral_neg]
    rw [h4, abs_of_nonpos hc] at h3
    simpa [abs_of_nonpos hc] using h3

end seminorm

theorem funNorm_ne_top {s : ℝ} {z : Plane} {l : ℝ} {f : Plane → ℝ} {p : Plane → Plane}
    (h : IsH1 (openSquare z l) f p) : funNorm s z l f p ≠ ∞ :=
  ENNReal.add_ne_top.2 ⟨(memLp_squareMeasure h.memLp).eLpNorm_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
      (memLp_squareMeasure h.gradMemLp).eLpNorm_ne_top (negNorm_le_avgNorm h.gradMemLp))⟩

theorem funNorm_add_le {s : ℝ} {z : Plane} {l : ℝ} {f f' : Plane → ℝ} {p p' : Plane → Plane}
    (h : IsH1 (openSquare z l) f p) (h' : IsH1 (openSquare z l) f' p') :
    funNorm s z l (f + f') (p + p') ≤ funNorm s z l f p + funNorm s z l f' p' := by
  have h1 : avgNorm 2 z l (f + f') ≤ avgNorm 2 z l f + avgNorm 2 z l f' :=
    eLpNorm_add_le (by norm_num)
  have h2 : negNorm s z l (p + p') ≤ negNorm s z l p + negNorm s z l p' :=
    negNorm_add_le h.gradMemLp h'.gradMemLp
  calc funNorm s z l (f + f') (p + p')
      ≤ (avgNorm 2 z l f + avgNorm 2 z l f') +
        ENNReal.ofReal l * (negNorm s z l p + negNorm s z l p') := by unfold funNorm; gcongr
    _ = funNorm s z l f p + funNorm s z l f' p' := by unfold funNorm; ring

theorem funNorm_smul_le (s : ℝ) (z : Plane) (l : ℝ) (f : Plane → ℝ) (p : Plane → Plane) (c : ℝ) :
    funNorm s z l (c • f) (c • p) ≤ ENNReal.ofReal |c| * funNorm s z l f p := by
  have h1 : avgNorm 2 z l (c • f) ≤ ENNReal.ofReal |c| * avgNorm 2 z l f := by
    refine (eLpNorm_const_smul_le (c := c) (f := f)).trans (le_of_eq ?_)
    rw [← ofReal_norm, Real.norm_eq_abs]; rfl
  have h2 : negNorm s z l (c • p) ≤ ENNReal.ofReal |c| * negNorm s z l p :=
    negNorm_smul_le s z l p c
  calc funNorm s z l (c • f) (c • p) ≤ ENNReal.ofReal |c| * avgNorm 2 z l f +
        ENNReal.ofReal l * (ENNReal.ofReal |c| * negNorm s z l p) := by unfold funNorm; gcongr
    _ = ENNReal.ofReal |c| * funNorm s z l f p := by unfold funNorm; ring

/-! ### `H¹` as a vector space of pairs -/

theorem isH1_zero (U : Set Plane) : IsH1 U 0 0 :=
  ⟨MemLp.zero, MemLp.zero, fun φ _ i => by simp⟩

theorem integrable_mul_test {U : Set Plane} {f g : Plane → ℝ} (hf : MemLp f 2 (volume.restrict U))
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => f x * g x) (volume.restrict U) :=
  hf.integrable_mul (q := 2) (hg.memLp_of_hasCompactSupport hc)

theorem continuous_partial {U : Set Plane} {φ : Plane → ℝ} (h : IsTest U φ) (i : Fin 2) :
    Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
  (h.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_partial {U : Set Plane} {φ : Plane → ℝ} (h : IsTest U φ) (i : Fin 2) :
    HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
  h.compact.fderiv_apply (𝕜 := ℝ) _

theorem memLp_coord {U : Set Plane} {p : Plane → Plane} (hp : MemLp p 2 (volume.restrict U))
    (i : Fin 2) : MemLp (fun x => p x i) 2 (volume.restrict U) :=
  hp.of_le ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
    hp.aestronglyMeasurable) (.of_forall fun x => PiLp.norm_apply_le (p x) i)

theorem isH1_add {U : Set Plane} {f f' : Plane → ℝ} {p p' : Plane → Plane} (h : IsH1 U f p)
    (h' : IsH1 U f' p') : IsH1 U (f + f') (p + p') := by
  refine ⟨h.memLp.add h'.memLp, h.gradMemLp.add h'.gradMemLp, fun φ hφ i => ?_⟩
  have c1 := continuous_partial hφ i
  have c2 := hasCompactSupport_partial hφ i
  have c3 := hφ.contDiff.continuous
  simp only [Pi.add_apply, PiLp.add_apply, add_mul]
  rw [integral_add (integrable_mul_test h.memLp c1 c2) (integrable_mul_test h'.memLp c1 c2),
    integral_add (integrable_mul_test (memLp_coord h.gradMemLp i) c3 hφ.compact)
      (integrable_mul_test (memLp_coord h'.gradMemLp i) c3 hφ.compact),
    h.weakGrad φ hφ i, h'.weakGrad φ hφ i]
  ring

theorem isH1_smul {U : Set Plane} {f : Plane → ℝ} {p : Plane → Plane} (c : ℝ) (h : IsH1 U f p) :
    IsH1 U (c • f) (c • p) := by
  refine ⟨h.memLp.const_smul c, h.gradMemLp.const_smul c, fun φ hφ i => ?_⟩
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul, h.weakGrad φ hφ i]
  ring

/-- A function of class `C¹` on the plane is in `H¹` of every square. -/
theorem isH1_of_contDiff {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (z : Plane) (l : ℝ) :
    IsH1 (openSquare z l) f (∇ f) := by
  have hfin := isFiniteMeasure_restrict z l
  have hK : IsCompact (closure (openSquare z l)) := by
    refine Bornology.IsBounded.isCompact_closure ?_
    refine (Metric.isBounded_ball (x := z) (r := |l| + 1)).subset fun x hx => ?_
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 := hx 0
    have h1 := hx 1
    have hl := le_abs_self l
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0 - z 0), abs_nonneg (x 1 - z 1), abs_nonneg l]
  have hgrad : Continuous (∇ f) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hf.continuous_fderiv (by simp))
  have bd : ∀ {E : Type} [NormedAddCommGroup E] (g : Plane → E), Continuous g →
      MemLp g 2 (volume.restrict (openSquare z l)) := by
    intro E _ g hg
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    have hS := (isOpen_square z l).measurableSet
    have : SecondCountableTopologyEither Plane E := inferInstance
    exact MemLp.of_bound hg.aestronglyMeasurable C
      ((ae_restrict_iff' hS).2 (.of_forall fun x hx => hC x (subset_closure hx)))
  refine ⟨bd f hf.continuous, bd _ hgrad, fun φ hφ i => ?_⟩
  have hφc := hφ.contDiff.continuous
  have e1 : ∀ g : Plane → ℝ, (∀ x ∉ tsupport φ, g x = 0) →
      ∫ x in openSquare z l, g x = ∫ x, g x := fun g hg =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hg x fun h => hx (hφ.support h)
  have hf1 : Continuous fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have e2 : ∀ x, (∇ f x) i = fderiv ℝ f x (EuclideanSpace.single i 1) := fun x => by
    have : fderiv ℝ f x (EuclideanSpace.single i 1) = ⟪∇ f x, EuclideanSpace.single i 1⟫ := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [this, EuclideanSpace.inner_single_right]; simp
  rw [e1 _ fun x hx => by
      rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]; simp,
    e1 _ fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]]
  simp only [e2]
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact (hf1.mul hφc).integrable_of_hasCompactSupport hφ.compact.mul_left
  · exact (hf.continuous.mul (continuous_partial hφ i)).integrable_of_hasCompactSupport
      (hasCompactSupport_partial hφ i).mul_left
  · exact (hf.continuous.mul hφc).integrable_of_hasCompactSupport hφ.compact.mul_left
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => hφ.contDiff.differentiable (by simp) x

end LocalSpace

/-- The pairs of a function in `H¹(U)` and its gradient, `U = openSquare 0 l`. -/
def h1Pairs (l : ℝ) : Submodule ℝ ((Plane → ℝ) × (Plane → Plane)) where
  carrier := {v | IsH1 (openSquare 0 l) v.1 v.2}
  zero_mem' := LocalSpace.isH1_zero _
  add_mem' := LocalSpace.isH1_add
  smul_mem' := fun c _ h => LocalSpace.isH1_smul c h

/-- `H¹(U)`, `U = openSquare 0 l`, with the norm `funNorm (1/10) 0 l` of `H^{9/10}(U)`. -/
def H1Data (l : ℝ) : Type := h1Pairs l

namespace H1Data

/-- A function in `H¹(U)` with its gradient. -/
def mk {l : ℝ} {f : Plane → ℝ} {p : Plane → Plane} (h : IsH1 (openSquare 0 l) f p) : H1Data l :=
  ⟨(f, p), h⟩

noncomputable instance instAddCommGroup (l : ℝ) : AddCommGroup (H1Data l) :=
  inferInstanceAs (AddCommGroup (h1Pairs l))

noncomputable instance (l : ℝ) : Module ℝ (H1Data l) := inferInstanceAs (Module ℝ (h1Pairs l))

/-- The norm of `H^{9/10}(U)`, in units of the side; it is finite (`LocalSpace.funNorm_ne_top`). -/
noncomputable instance (l : ℝ) : Norm (H1Data l) :=
  ⟨fun v => (funNorm (1 / 10) 0 l v.1.1 v.1.2).toReal⟩

theorem core (l : ℝ) : SeminormedSpace.Core ℝ (H1Data l) := by
  have hs : ∀ (c : ℝ) (v : H1Data l), ‖c • v‖ ≤ ‖c‖ * ‖v‖ := fun c v => by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (LocalSpace.funNorm_ne_top v.2)) (LocalSpace.funNorm_smul_le (1 / 10) 0 l v.1.1 v.1.2 c)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)] at h
  refine ⟨fun v => ENNReal.toReal_nonneg, fun c v => ?_, fun v w => ?_⟩
  · refine le_antisymm (hs c v) ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [norm_zero, zero_mul]; exact ENNReal.toReal_nonneg
    · have h := hs c⁻¹ (c • v)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
      rwa [← inv_mul_le_iff₀ (inv_pos.2 (norm_pos_iff.2 hc)), inv_inv] at h
  · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨LocalSpace.funNorm_ne_top v.2,
      LocalSpace.funNorm_ne_top w.2⟩) (LocalSpace.funNorm_add_le (s := 1 / 10) v.2 w.2)
    rwa [ENNReal.toReal_add (LocalSpace.funNorm_ne_top v.2) (LocalSpace.funNorm_ne_top w.2)] at h

noncomputable instance (l : ℝ) : SeminormedAddCommGroup (H1Data l) :=
  SeminormedAddCommGroup.ofCore (core l)

noncomputable instance (l : ℝ) : NormedSpace ℝ (H1Data l) :=
  ⟨fun c v => ((core l).norm_smul c v).le⟩

end H1Data

/-- The space `H^{9/10}(U)`, `U = openSquare 0 l`: the completion of `H¹(U)` for the norm
`funNorm (1/10) 0 l`. It is a Banach space. -/
abbrev LocalSpace (l : ℝ) : Type := UniformSpace.Completion (H1Data l)

namespace LocalSpace

variable {l : ℝ}

/-- A function in `H¹(U)` as an element of the space. These elements are dense, and their norm is
`funNorm (1/10) 0 l f p` (`LocalSpace.norm_ofH1`). -/
noncomputable def ofH1 {f : Plane → ℝ} {p : Plane → Plane} (h : IsH1 (openSquare 0 l) f p) :
    LocalSpace l :=
  (H1Data.mk h : UniformSpace.Completion (H1Data l))

theorem norm_ofH1 {f : Plane → ℝ} {p : Plane → Plane} (h : IsH1 (openSquare 0 l) f p) :
    ‖ofH1 h‖ = (funNorm (1 / 10) 0 l f p).toReal :=
  UniformSpace.Completion.norm_coe (H1Data.mk h)

/-- A function of class `C¹` on the plane, restricted to `U`. -/
noncomputable def ofContDiff (l : ℝ) (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) : LocalSpace l :=
  ofH1 (isH1_of_contDiff hf 0 l)

theorem norm_h1ToLp_le (v : H1Data l) :
    ‖(memLp_squareMeasure v.2.memLp).toLp v.1.1‖ ≤ 1 * ‖v‖ := by
  rw [one_mul, Lp.norm_toLp]
  exact ENNReal.toReal_mono (funNorm_ne_top v.2) le_self_add

/-- The map from `H¹(U)` to `L²(U)`, with the normalized norm of `L²(U)`. -/
noncomputable def preToLp (l : ℝ) : H1Data l →L[ℝ] Lp ℝ 2 (squareMeasure 0 l) :=
  LinearMap.mkContinuous
    { toFun := fun v => (memLp_squareMeasure v.2.memLp).toLp v.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 norm_h1ToLp_le

/-- The inclusion of the space in `L²(U)`, with the normalized norm of `L²(U)`. It is injective
(`Flow.SpaceBasic.Stmt`). -/
noncomputable def toLp (l : ℝ) : LocalSpace l →L[ℝ] Lp ℝ 2 (squareMeasure 0 l) :=
  (preToLp l).fromCompletion

theorem toLp_ofH1 {f : Plane → ℝ} {p : Plane → Plane} (h : IsH1 (openSquare 0 l) f p) :
    toLp l (ofH1 h) = (memLp_squareMeasure h.memLp).toLp f :=
  (preToLp l).fromCompletion_apply_coe (H1Data.mk h)

theorem norm_toLp_le (w : LocalSpace l) : ‖toLp l w‖ ≤ ‖w‖ := by
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (toLp l).continuous.norm continuous_norm
  | ih v =>
    rw [toLp, ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
    exact (norm_h1ToLp_le v).trans_eq (one_mul _)

/-- The function of an element of the space, set to zero outside `U`. It is determined almost
everywhere. -/
noncomputable def fn (w : LocalSpace l) : Plane → ℝ := (openSquare 0 l).indicator (toLp l w)

/-- The constant function `1` in `U`. -/
noncomputable def one (l : ℝ) : LocalSpace l := ofContDiff l (fun _ => 1) contDiff_const

/-- The number `|h|_z` of §7.2: the distance from the constant functions. -/
noncomputable def osc (w : LocalSpace l) : ℝ := ⨅ c : ℝ, ‖w - c • one l‖

end LocalSpace

/-- The restriction to the complement of `(-1,1)²`, as an element of `L²`. -/
noncomputable def outerPart : LocalSpace 3 →L[ℝ]
    Lp ℝ 2 ((squareMeasure 0 3).restrict (openSquare 0 2)ᶜ) :=
  (LpToLpRestrictCLM Plane ℝ ℝ (squareMeasure 0 3) 2 (openSquare 0 2)ᶜ).comp (LocalSpace.toLp 3)

/-- The sources at `0`, §7.2: the functions in `H^{9/10}` which vanish outside `(-1,1)²`. A source
at `z ∈ ℤ²` is `u(· - z)` for a source `u` at `0`. -/
def SourceSpace : Type := outerPart.toLinearMap.ker

namespace SourceSpace

noncomputable instance : NormedAddCommGroup SourceSpace :=
  inferInstanceAs (NormedAddCommGroup outerPart.toLinearMap.ker)

noncomputable instance : NormedSpace ℝ SourceSpace :=
  inferInstanceAs (NormedSpace ℝ outerPart.toLinearMap.ker)

instance : CompleteSpace SourceSpace := outerPart.isClosed_ker.completeSpace_coe

/-- A source as an element of `LocalSpace 3`. -/
noncomputable def incl : SourceSpace →L[ℝ] LocalSpace 3 := outerPart.toLinearMap.ker.subtypeL

theorem norm_incl (u : SourceSpace) : ‖incl u‖ = ‖u‖ := rfl

/-- An element of `LocalSpace 3` whose function vanishes outside `(-1,1)²` is a source. -/
noncomputable def ofLocal (w : LocalSpace 3) (h : outerPart w = 0) : SourceSpace := ⟨w, h⟩

/-- The function of a source, defined on the plane and zero outside `(-1,1)²`. -/
noncomputable def fn (u : SourceSpace) : Plane → ℝ :=
  (openSquare 0 2).indicator (LocalSpace.toLp 3 (incl u))

end SourceSpace

end PlanarDrift
