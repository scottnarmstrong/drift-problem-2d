module

public import PlanarDrift.Defs.Shell
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Prod
import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells

/-! Elementary facts for one shell (Proposition 9.7, Steps 3 and 4, §9.3): integrals against the
difference `ν` of two probability densities, averages over small squares, and the logarithms of
averages with a smooth weight. They are used in the proofs of `Density.ShellAgree.Stmt`,
`Density.ShellSecond.Stmt` and `Density.ShellOctaves.Stmt`. -/

public section

open MeasureTheory Set Metric

namespace PlanarDrift.DensShellB

/-! ### The difference of two probability densities -/

/-- `ν` is the difference of two continuous probability densities which vanish outside `A`. -/
structure IsWeight (ν : Plane → ℝ) (A : Set Plane) : Prop where
  exists_pair : ∃ ν₁ ν₂ : Plane → ℝ, (∀ a, ν a = ν₁ a - ν₂ a) ∧
    (Continuous ν₁ ∧ Continuous ν₂) ∧ (∀ a, 0 ≤ ν₁ a ∧ 0 ≤ ν₂ a) ∧
    (∫ a, ν₁ a = 1 ∧ ∫ a, ν₂ a = 1) ∧ ∀ a, a ∉ A → ν₁ a = 0 ∧ ν₂ a = 0

variable {ν : Plane → ℝ} {A : Set Plane}

/-- The function `ν₁ + ν₂` which bounds `|ν|`. -/
lemma IsWeight.exists_majorant (h : IsWeight ν A) : ∃ N : Plane → ℝ, Integrable N ∧
    ∫ a, N a = 2 ∧ Continuous N ∧ (∀ a, |ν a| ≤ N a) ∧ ∀ a, a ∉ A → N a = 0 := by
  obtain ⟨ν₁, ν₂, h1, h2, h3, h4, h5⟩ := h
  have i1 := integrable_of_integral_eq_one h4.1
  have i2 := integrable_of_integral_eq_one h4.2
  refine ⟨fun a => ν₁ a + ν₂ a, i1.add i2, ?_, h2.1.add h2.2, fun a => ?_, fun a ha => ?_⟩
  · rw [integral_add i1 i2, h4.1, h4.2]; norm_num
  · rw [h1, abs_le]; constructor <;> linarith [(h3 a).1, (h3 a).2]
  · simp only [(h5 a ha).1, (h5 a ha).2, add_zero]

lemma IsWeight.continuous (h : IsWeight ν A) : Continuous ν := by
  obtain ⟨ν₁, ν₂, h1, h2, -⟩ := h
  exact (funext h1 : ν = _) ▸ h2.1.sub h2.2

lemma IsWeight.eq_zero (h : IsWeight ν A) {a : Plane} (ha : a ∉ A) : ν a = 0 := by
  obtain ⟨ν₁, ν₂, h1, -, -, -, h5⟩ := h
  rw [h1, (h5 a ha).1, (h5 a ha).2, sub_zero]

lemma IsWeight.integral_eq_zero (h : IsWeight ν A) : ∫ a, ν a = 0 := by
  obtain ⟨ν₁, ν₂, h1, -, -, h4, -⟩ := h
  simp only [h1]
  rw [integral_sub (integrable_of_integral_eq_one h4.1) (integrable_of_integral_eq_one h4.2),
    h4.1, h4.2, sub_self]

lemma IsWeight.integrable_self (h : IsWeight ν A) : Integrable ν := by
  obtain ⟨N, h1, -, -, h2, -⟩ := h.exists_majorant
  exact h1.mono' h.continuous.aestronglyMeasurable (.of_forall h2)

/-- The integral of a function which is at most `M` in `A`. -/
lemma IsWeight.abs_integral_le (h : IsWeight ν A) {f : Plane → ℝ} {M : ℝ}
    (hf : ∀ a ∈ A, |f a| ≤ M) : |∫ a, ν a * f a| ≤ 2 * M := by
  obtain ⟨N, h1, h2, -, h3, h4⟩ := h.exists_majorant
  have h5 := norm_integral_le_of_norm_le (h1.mul_const M) (f := fun a => ν a * f a)
    (.of_forall fun a => ?_)
  · rwa [integral_mul_const, h2] at h5
  · by_cases ha : a ∈ A
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (h3 a) (hf a ha) (abs_nonneg _) ((abs_nonneg _).trans (h3 a))
    · rw [h.eq_zero ha, h4 a ha]; simp

/-- Integrability of `ν f`, if `f` is bounded in `A` and equal there to a measurable function. -/
lemma IsWeight.integrable (h : IsWeight ν A) {f F : Plane → ℝ} {M : ℝ} (hF : Measurable F)
    (hfF : ∀ a ∈ A, f a = F a) (hf : ∀ a ∈ A, |f a| ≤ M) : Integrable fun a => ν a * f a := by
  obtain ⟨N, h1, -, -, h3, h4⟩ := h.exists_majorant
  have e : (fun a => ν a * f a) = fun a => ν a * F a := by
    funext a
    by_cases ha : a ∈ A
    · rw [hfF a ha]
    · rw [h.eq_zero ha, zero_mul, zero_mul]
  refine (h1.mul_const M).mono' ?_ (.of_forall fun a => ?_)
  · rw [e]; exact (h.continuous.measurable.mul hF).aestronglyMeasurable
  · by_cases ha : a ∈ A
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (h3 a) (hf a ha) (abs_nonneg _) ((abs_nonneg _).trans (h3 a))
    · rw [h.eq_zero ha, h4 a ha]; simp

/-- Two integrands which differ in `A` by a constant up to `K`. -/
lemma IsWeight.abs_integral_sub_le (h : IsWeight ν A) {f f' : Plane → ℝ} {c K : ℝ}
    (hf : Integrable fun a => ν a * f a) (hf' : Integrable fun a => ν a * f' a)
    (hK : ∀ a ∈ A, |f a - f' a - c| ≤ K) :
    |(∫ a, ν a * f a) - ∫ a, ν a * f' a| ≤ 2 * K := by
  have e : (∫ a, ν a * f a) - ∫ a, ν a * f' a = ∫ a, ν a * (f a - f' a - c) := by
    have e1 : (fun a => ν a * (f a - f' a - c)) = fun a => ν a * f a - ν a * f' a - ν a * c := by
      funext a; ring
    have h1 := integral_sub (hf.sub hf') (h.integrable_self.mul_const c)
    simp only [Pi.sub_apply] at h1
    rw [e1, h1, integral_sub hf hf', integral_mul_const, h.integral_eq_zero]
    ring
  rw [e]
  exact h.abs_integral_le hK

/-! ### Averages over squares -/

lemma square_subset_closedBall (a : Plane) {h : ℝ} (hh : 0 < h) :
    openSquare a h ⊆ closedBall a h := fun x hx => by
  rw [mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_left hh.le, Fin.sum_univ_two]
  have h1 : ∀ i, dist (x i) (a i) ^ 2 ≤ (h / 2) ^ 2 := fun i => by
    rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i).le 2
  nlinarith [h1 0, h1 1]

lemma square_volume_pos (a : Plane) {h : ℝ} (hh : 0 < h) : 0 < volume (openSquare a h) := by
  have h1 : IsOpen (openSquare a h) := by
    have : openSquare a h = ⋂ i, {x : Plane | |x i - a i| < h / 2} := by
      ext x; simp [openSquare]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.measure_pos volume ⟨a, fun i => by simpa using hh⟩

lemma square_volume_ne_top (a : Plane) {h : ℝ} (hh : 0 < h) : volume (openSquare a h) ≠ ⊤ :=
  ((measure_mono (square_subset_closedBall a hh)).trans_lt measure_closedBall_lt_top).ne

/-- A function with values in `[c - K, c + K]` has its average there. -/
lemma abs_average_sub_le {a : Plane} {h c K : ℝ} (hh : 0 < h) {f : Plane → ℝ}
    (hf : IntegrableOn f (openSquare a h)) (hK : ∀ x ∈ closedBall a h, |f x - c| ≤ K) :
    |(⨍ x in openSquare a h, f x) - c| ≤ K := by
  have h1 := (convex_Icc (c - K) (c + K)).set_average_mem isClosed_Icc
    (square_volume_pos a hh).ne' (square_volume_ne_top a hh)
    ((ae_restrict_iff' (NormsGrid.measurableSet_openSquare a h)).2 (.of_forall fun x hx => by
      have := hK x (square_subset_closedBall a hh hx)
      rw [abs_le] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩)) hf
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

lemma integrableOn_square {a : Plane} {h : ℝ} (hh : 0 < h) {f : Plane → ℝ}
    (hf : ContinuousOn f (closedBall a h)) : IntegrableOn f (openSquare a h) :=
  (hf.integrableOn_compact (isCompact_closedBall a h)).mono_set (square_subset_closedBall a hh)

/-- The averages of two functions whose difference is a constant up to `K`. -/
lemma abs_average_sub_average_le {a : Plane} {h c K : ℝ} (hh : 0 < h) {f f' : Plane → ℝ}
    (hf : ContinuousOn f (closedBall a h)) (hf' : ContinuousOn f' (closedBall a h))
    (hK : ∀ x ∈ closedBall a h, |f x - f' x - c| ≤ K) :
    |(⨍ x in openSquare a h, f x) - (⨍ x in openSquare a h, f' x) - c| ≤ K := by
  have i := integrableOn_square hh hf
  have i' := integrableOn_square hh hf'
  have e : (⨍ x in openSquare a h, f x) - (⨍ x in openSquare a h, f' x) =
      ⨍ x in openSquare a h, (f x - f' x) := by
    rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_sub i i', smul_sub]
  rw [e]
  exact abs_average_sub_le hh (i.sub i') hK

/-- The average over the square with centre `a` is measurable in `a`. -/
lemma measurable_average {F : Plane → ℝ} (hF : Measurable F) (h : ℝ) :
    Measurable fun a : Plane => ⨍ x in openSquare a h, F x := by
  have hS : MeasurableSet {q : Plane × Plane | q.2 ∈ openSquare q.1 h} := by
    have : {q : Plane × Plane | q.2 ∈ openSquare q.1 h} =
        ⋂ i, {q : Plane × Plane | |q.2 i - q.1 i| < h / 2} := by ext x; simp [openSquare]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) (by fun_prop)
  have h1 : Measurable fun a : Plane => ∫ x in openSquare a h, F x := by
    have e : (fun a : Plane => ∫ x in openSquare a h, F x) = fun a =>
        ∫ x, {q : Plane × Plane | q.2 ∈ openSquare q.1 h}.indicator (fun q => F q.2) (a, x) := by
      funext a
      rw [← integral_indicator (NormsGrid.measurableSet_openSquare a h)]
      rfl
    rw [e]
    exact ((hF.comp
      measurable_snd).indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  have h2 : Measurable fun a : Plane => volume.real (openSquare a h) := by
    have := measurable_measure_prodMk_left (ν := (volume : Measure Plane)) hS
    exact this.ennreal_toReal
  simp only [setAverage_eq, smul_eq_mul]
  exact h2.inv.mul h1

/-- The averages `M_h(a; w)` are bounded for `a ∈ A`, and equal there to a measurable function, if
the squares with centres in `A` lie in a compact set in which `w` is continuous and positive. -/
lemma logMean_facts {K : Set Plane} (hK : IsCompact K) {h : ℝ} (hh : 0 < h)
    (hA : ∀ a ∈ A, closedBall a h ⊆ K) {w : Plane → ℝ} (hw : ContinuousOn w K)
    (hpos : ∀ x ∈ K, 0 < w x) : ∃ (F : Plane → ℝ) (M : ℝ), Measurable F ∧
      ∀ a ∈ A, logMean h a w = F a ∧ |logMean h a w| ≤ M := by
  have hl : ContinuousOn (fun x => Real.log (w x)) K := hw.log fun x hx => (hpos x hx).ne'
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hl
  refine ⟨fun a => ⨍ x in openSquare a h, K.indicator (fun x => Real.log (w x)) x, M,
    measurable_average ?_ h, fun a ha => ⟨?_, ?_⟩⟩
  · classical
    rw [← piecewise_eq_indicator]
    exact hl.measurable_piecewise continuousOn_const hK.measurableSet
  · refine setAverage_congr_fun (NormsGrid.measurableSet_openSquare a h) (.of_forall fun x hx => ?_)
    rw [indicator_of_mem (hA a ha (square_subset_closedBall a hh hx))]
  · have h1 := abs_average_sub_le (c := 0) (K := M) hh (integrableOn_square hh (hl.mono (hA a ha)))
      fun x hx => by rw [sub_zero]; exact hM x (hA a ha hx)
    rwa [sub_zero] at h1

/-! ### Logarithms of averages -/

/-- A weight `ψ ≥ 0` with integral one and support in the closed disk with centre `a` and radius
`s`. -/
structure IsAvg (ψ : Plane → ℝ) (a : Plane) (s : ℝ) : Prop where
  cont : Continuous ψ
  nonneg : ∀ x, 0 ≤ ψ x
  support : ∀ x, x ∉ closedBall a s → ψ x = 0
  integral : ∫ x, ψ x = 1

variable {ψ : Plane → ℝ} {a : Plane} {s : ℝ}

lemma IsAvg.integrable (h : IsAvg ψ a s) {u : Plane → ℝ} (hu : ContinuousOn u (closedBall a s)) :
    Integrable fun x => ψ x * u x := by
  have h1 : IntegrableOn (fun x => ψ x * u x) (closedBall a s) :=
    (h.cont.continuousOn.mul hu).integrableOn_compact (isCompact_closedBall a s)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  by_contra h2
  exact hx (by simp only [h.support x h2, zero_mul])

lemma IsAvg.mono (h : IsAvg ψ a s) {u v : Plane → ℝ} (hu : ContinuousOn u (closedBall a s))
    (hv : ContinuousOn v (closedBall a s)) (huv : ∀ x ∈ closedBall a s, u x ≤ v x) :
    ∫ x, ψ x * u x ≤ ∫ x, ψ x * v x := by
  refine integral_mono (h.integrable hu) (h.integrable hv) fun x => ?_
  by_cases hx : x ∈ closedBall a s
  · exact mul_le_mul_of_nonneg_left (huv x hx) (h.nonneg x)
  · simp only [h.support x hx, zero_mul, le_refl]

lemma IsAvg.pos (h : IsAvg ψ a s) (hs : 0 ≤ s) {u : Plane → ℝ}
    (hu : ContinuousOn u (closedBall a s)) (hpos : ∀ x ∈ closedBall a s, 0 < u x) :
    0 < ∫ x, ψ x * u x := by
  obtain ⟨x₀, hx₀, hm⟩ := (isCompact_closedBall a s).exists_isMinOn ⟨a, mem_closedBall_self hs⟩ hu
  have h1 := h.mono (u := fun _ => u x₀) continuousOn_const hu fun x hx => hm hx
  rw [integral_mul_const, h.integral, one_mul] at h1
  exact (hpos x₀ hx₀).trans_le h1

/-- If `log (u/v)` is at most `K`, then so is the difference of the logarithms of the averages. -/
lemma IsAvg.abs_log_sub_le (h : IsAvg ψ a s) (hs : 0 ≤ s) {u v : Plane → ℝ} {K : ℝ}
    (hu : ContinuousOn u (closedBall a s)) (hv : ContinuousOn v (closedBall a s))
    (hu0 : ∀ x ∈ closedBall a s, 0 < u x) (hv0 : ∀ x ∈ closedBall a s, 0 < v x)
    (hK : ∀ x ∈ closedBall a s, |Real.log (u x / v x)| ≤ K) :
    |Real.log (∫ x, ψ x * u x) - Real.log (∫ x, ψ x * v x)| ≤ K := by
  have key : ∀ {u v : Plane → ℝ}, ContinuousOn u (closedBall a s) →
      ContinuousOn v (closedBall a s) → (∀ x ∈ closedBall a s, 0 < u x) →
      (∀ x ∈ closedBall a s, 0 < v x) → (∀ x ∈ closedBall a s, Real.log (u x / v x) ≤ K) →
      Real.log (∫ x, ψ x * u x) - Real.log (∫ x, ψ x * v x) ≤ K := by
    intro u v hu hv hu0 hv0 hK
    have h1 := h.mono hu (hv.const_smul (Real.exp K)) fun x hx => by
      have h2 := (Real.log_le_iff_le_exp (div_pos (hu0 x hx) (hv0 x hx))).1 (hK x hx)
      rwa [div_le_iff₀ (hv0 x hx)] at h2
    have e : ∫ x, ψ x * (Real.exp K • v x) = Real.exp K * ∫ x, ψ x * v x := by
      rw [← integral_const_mul]; congr 1; funext x; simp only [smul_eq_mul]; ring
    have hV := h.pos hs hv hv0
    have h3 := Real.log_le_log (h.pos hs hu hu0) (h1.trans_eq e)
    rw [Real.log_mul (Real.exp_pos K).ne' hV.ne', Real.log_exp] at h3
    linarith
  rw [abs_le]
  refine ⟨?_, key hu hv hu0 hv0 fun x hx => (le_abs_self _).trans (hK x hx)⟩
  have h1 := key hv hu hv0 hu0 fun x hx => by
    have h2 := (neg_abs_le _).trans' (neg_le_neg (hK x hx))
    rw [← inv_div, Real.log_inv]
    linarith
  linarith

end PlanarDrift.DensShellB
