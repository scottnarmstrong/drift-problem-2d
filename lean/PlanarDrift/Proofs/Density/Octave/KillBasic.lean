module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Kernel.WithDensity
public import PlanarDrift.Proofs.Bg.Spaces.Basic
public import PlanarDrift.Proofs.Density.Octave.Ring
public import PlanarDrift.Proofs.Model.SetupResolvent
public import PlanarDrift.Proofs.Model.SetupSpace
public import PlanarDrift.Statements.Model.Continuity
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The localized increment `f⁽ⁿ⁾ = localIncrement η b ℓ n f` of §9.1: the killed law of a
bounded open set has mass at most one and lives in the set, `f⁽ⁿ⁾(x)` is measurable jointly in the
drift and the point, and it vanishes if `f` is constant in the square of `x`. -/

public section

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.DensOctave

variable {η ℓ : ℝ} {U : Set Plane}

section law

variable (hS : Killed.Solves.Stmt) {b : Plane → Plane} (hb : Measurable b)
  (hb1 : ∀ x, ‖b x‖ ≤ 1) (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hℓ : 0 < ℓ)
include hS hb hb1 hU hUb hℓ

lemma killedLaw_ne_top (x : Plane) : killedLaw U η b ℓ x univ ≠ ∞ := by
  have hf : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  have h := (hS U η (ℓ ^ 2)⁻¹ b hU (.inl (by positivity)) hb hb1 (fun _ => 1)
    (memLp_const 1)).1 x
  have h2 : IsFiniteMeasure (killedGreen U η b (ℓ ^ 2)⁻¹ x) :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h
  rw [killedLaw, Measure.smul_apply, smul_eq_mul]
  finiteness

lemma killedLaw_le_one (hO : Killed.Order.Stmt) (x : Plane) : killedLaw U η b ℓ x univ ≤ 1 := by
  have h := ((hO U U η ℓ b hU hU subset_rfl hℓ hb hb1).2.1 x).2.1
  have h1 := killedLaw_ne_top hS hb hb1 hU hUb hℓ (η := η) x
  rw [exitProb, sub_nonneg, measureReal_def] at h
  rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

/-- The killed law lives in the open set. -/
lemma killedLaw_compl (x : Plane) : killedLaw U η b ℓ x Uᶜ = 0 := by
  have hθ : 0 < (ℓ ^ 2)⁻¹ := by positivity
  have hae : (Uᶜ.indicator (fun _ => (1 : ℝ))) =ᵐ[volume.restrict U] 0 := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    simp [hy]
  obtain ⟨h1, h2, h3, p, -, -, h4⟩ := hS U η (ℓ ^ 2)⁻¹ b hU (.inl hθ) hb hb1
    (Uᶜ.indicator fun _ => (1 : ℝ)) ((memLp_congr_ae hae).2 MemLp.zero)
  have h5 := h4 0 0 IsH10.zero fun φ _ => by
    simp only [Pi.zero_apply, inner_zero_left, inner_zero_right, mul_zero, add_zero, zero_mul,
      integral_zero]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [hae] with y hy
    simp [hy]
  have h6 : EqOn (killedSol U η b (ℓ ^ 2)⁻¹ (Uᶜ.indicator fun _ => (1 : ℝ))) 0 U :=
    Measure.eqOn_open_of_ae_eq h5.symm hU h3 continuousOn_const
  have h7 : killedSol U η b (ℓ ^ 2)⁻¹ (Uᶜ.indicator fun _ => (1 : ℝ)) x = 0 := by
    by_cases hx : x ∈ U
    · exact h6 hx
    · exact h2 x hx
  rw [killedSol, integral_indicator_const _ hU.measurableSet.compl, smul_eq_mul, mul_one,
    measureReal_def,
    ENNReal.toReal_eq_zero_iff] at h7
  have h8 := killedLaw_ne_top hS hb hb1 hU hUb hℓ (η := η) x
  have h9 : ENNReal.ofReal (ℓ ^ 2)⁻¹ ≠ 0 := by simpa using hℓ.ne'
  rw [killedLaw, Measure.smul_apply, smul_eq_mul] at h8 ⊢
  rcases h7 with h7 | h7
  · rw [h7, mul_zero]
  · refine absurd (top_le_iff.1 ?_) h8
    calc ∞ = ENNReal.ofReal (ℓ ^ 2)⁻¹ * killedGreen U η b (ℓ ^ 2)⁻¹ x Uᶜ := by
          rw [h7, ENNReal.mul_top h9]
      _ ≤ _ := by gcongr; exact subset_univ _

/-- For a function which is constant in `U` the localized increment vanishes. -/
lemma killedMean_sub_eq_zero {f : Plane → ℝ} {c : ℝ} (hf : ∀ y ∈ U, f y = c) (x : Plane) :
    killedMean U η b ℓ f x - c * (killedLaw U η b ℓ x).real univ = 0 := by
  have h : f =ᵐ[killedLaw U η b ℓ x] fun _ => c := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (fun y hy hyU => hy (hf y hyU))
      (killedLaw_compl hS hb hb1 hU hUb hℓ x)
  rw [killedMean, integral_congr_ae h, integral_const, smul_eq_mul]
  ring

end law

/-! ### Measurability -/

lemma exists_kernel_of_density {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {g : α → β → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (h : ∀ a, ν.withDensity (g a) univ ≤ 1) :
    ∃ κ : Kernel α β, IsFiniteKernel κ ∧ ∀ a, κ a = ν.withDensity (g a) := by
  have he (a : α) : Kernel.withDensity (Kernel.const α ν) g a = ν.withDensity (g a) := by
    rw [Kernel.withDensity_apply _ hg, Kernel.const_apply]
  exact ⟨_, ⟨1, ENNReal.one_lt_top, fun a => by rw [he]; exact h a⟩, he⟩

lemma killedLaw_eq (b : Plane → Plane) (x : Plane) : killedLaw U η b ℓ x =
    volume.withDensity fun y => ENNReal.ofReal (ℓ ^ 2)⁻¹ * killedDensity U η b (ℓ ^ 2)⁻¹ x y := by
  rw [killedLaw, killedGreen, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  rfl

lemma measurable_assoc {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {g : α → β → γ → δ}
    (h : Measurable fun q : α × β × γ => g q.1 q.2.1 q.2.2) :
    Measurable fun p : (α × β) × γ => g p.1.1 p.1.2 p.2 :=
  h.comp (by fun_prop : Measurable fun p : (α × β) × γ => (p.1.1, p.1.2, p.2))

/-- A function which is given by a formula for each value of a discrete parameter. -/
lemma measurable_of_countable {α ι δ : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] [MeasurableSpace δ] {g : ι → α → δ} (h : ∀ i, Measurable (g i))
    {k : α → ι} (hk : Measurable k) : Measurable fun a => g (k a) a :=
  (measurable_from_prod_countable_left (f := fun p : α × ι => g p.2 p.1) h).comp
    (measurable_id.prodMk hk)

/-- The killed laws as a kernel. -/
lemma exists_killedKernel (hM : Model.Measurable.Stmt.{0}) (hS : Killed.Solves.Stmt)
    (hO : Killed.Order.Stmt) (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hℓ : 0 < ℓ) :
    ∃ κ : Kernel (Drift × Plane) Plane, IsFiniteKernel κ ∧
      ∀ q, κ q = killedLaw U η q.1 ℓ q.2 := by
  have hm := (hM Drift (fun b => b) η (ℓ ^ 2)⁻¹ Drift.measurable_value
    fun b x => b.norm_value_le x).2 U hU (.inl (by positivity))
  have hm' := measurable_assoc
    (g := fun (b : Drift) (x y : Plane) => killedDensity U η b (ℓ ^ 2)⁻¹ x y) hm
  obtain ⟨κ, h1, h2⟩ := exists_kernel_of_density (ν := (volume : Measure Plane))
    (g := fun (q : Drift × Plane) (y : Plane) =>
      ENNReal.ofReal (ℓ ^ 2)⁻¹ * killedDensity U η q.1 (ℓ ^ 2)⁻¹ q.2 y)
    (hm'.const_mul (ENNReal.ofReal (ℓ ^ 2)⁻¹)) fun q => by
      have h := killedLaw_le_one hS q.1.measurable_coe q.1.norm_value_le hU hUb hℓ hO (η := η) q.2
      rwa [killedLaw_eq] at h
  exact ⟨κ, h1, fun q => (h2 q).trans (killedLaw_eq _ _).symm⟩

/-- The increment for one square, jointly in the drift and the point. -/
lemma measurable_increment (hM : Model.Measurable.Stmt.{0}) (hS : Killed.Solves.Stmt)
    (hO : Killed.Order.Stmt) (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hℓ : 0 < ℓ)
    {f : Plane → ℝ} (hf : Measurable f) :
    Measurable fun q : Drift × Plane =>
      killedMean U η q.1 ℓ f q.2 - f q.2 * (killedLaw U η q.1 ℓ q.2).real univ := by
  obtain ⟨κ, h1, h2⟩ := exists_killedKernel (η := η) hM hS hO hU hUb hℓ
  simp only [killedMean, ← h2]
  exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable.sub
    ((hf.comp measurable_snd).mul (κ.measurable_coe .univ).ennreal_toReal)

/-- `f⁽ⁿ⁾(x)` is measurable jointly in the drift and the point. -/
lemma measurable_localIncrement (hM : Model.Measurable.Stmt.{0}) (hS : Killed.Solves.Stmt)
    (hO : Killed.Order.Stmt) (hℓ : 0 < ℓ) (n : ℝ) {f : Plane → ℝ} (hf : Measurable f) :
    Measurable fun q : Drift × Plane => localIncrement η q.1 ℓ n f q.2 := by
  have h2 : Measurable fun q : Drift × Plane => fun i => ⌊q.2 i / ℓ⌋ :=
    measurable_pi_iff.2 fun i => Measurable.floor
      (((by fun_prop : Continuous fun y : Plane => y i).measurable.comp
        measurable_snd).div_const ℓ)
  exact measurable_of_countable (g := fun (k : Fin 2 → ℤ) (q : Drift × Plane) =>
    killedMean (openSquare (WithLp.toLp 2 fun i => ℓ * (k i + 1 / 2)) ((2 * n + 1) * ℓ))
        η q.1 ℓ f q.2 - f q.2 * (killedLaw (openSquare (WithLp.toLp 2 fun i => ℓ * (k i + 1 / 2))
          ((2 * n + 1) * ℓ)) η q.1 ℓ q.2).real univ)
    (fun k => measurable_increment hM hS hO (Spaces.isOpen_openSquare _ _)
      (Spaces.isBounded_openSquare _ _) hℓ hf) h2

/-! ### The square of a point -/

lemma ball_subset_square (hℓ : 0 < ℓ) (n : ℝ) (x : Plane) :
    ball x (n * ℓ) ⊆ openSquare (cellCentre ℓ x) ((2 * n + 1) * ℓ) := by
  intro y hy i
  have h1 : |y i - x i| < n * ℓ := by
    have := PiLp.norm_apply_le (y - x) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    exact this.trans_lt (by rwa [← dist_eq_norm])
  have h2 : |x i - cellCentre ℓ x i| ≤ ℓ / 2 := by
    have h3 := Int.floor_le (x i / ℓ)
    have h4 := (Int.lt_floor_add_one (x i / ℓ)).le
    rw [le_div_iff₀ hℓ] at h3
    rw [div_le_iff₀ hℓ] at h4
    simp only [cellCentre]
    rw [abs_le]
    constructor <;> nlinarith
  calc _ = |(y i - x i) + (x i - cellCentre ℓ x i)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ < _ := by linarith

/-- A function is constant in a connected open set which does not meet the support of its
gradient. -/
lemma eq_of_disjoint_gradient {f : Plane → ℝ} (hf : Differentiable ℝ f) (hU : IsOpen U)
    (hc : IsPreconnected U) (hd : ∀ y ∈ U, y ∉ tsupport (∇ f)) {x y : Plane} (hx : x ∈ U)
    (hy : y ∈ U) : f x = f y := by
  refine hU.is_const_of_fderiv_eq_zero hc hf.differentiableOn (fun z hz => ?_) hx hy
  have h : ∇ f z = 0 := image_eq_zero_of_notMem_tsupport (hd z hz)
  rw [← norm_eq_zero, Basic.norm_gradient_eq, norm_eq_zero] at h
  exact h

lemma isPreconnected_openSquare (z : Plane) (l : ℝ) : IsPreconnected (openSquare z l) := by
  have h : openSquare z l = ⋂ i : Fin 2, (fun x : Plane => x i) ⁻¹' ball (z i) (l / 2) := by
    ext x
    simp only [openSquare, mem_iInter, mem_preimage, mem_ball, Real.dist_eq]
    rfl
  rw [h]
  exact (convex_iInter fun i => (convex_ball (z i) (l / 2)).linear_preimage
    (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).toLinearMap).isPreconnected

end PlanarDrift.DensOctave
