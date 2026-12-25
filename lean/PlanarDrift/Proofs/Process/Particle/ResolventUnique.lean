module

public import PlanarDrift.Proofs.Process.Particle.C0
public import PlanarDrift.Proofs.Process.Particle.Yukawa

/-! Proof of `Process.ResolventLawUnique.Stmt` from `Process.ResolventLaw.Stmt` and the statements
on the kernel of `(θ-Δ)⁻¹`. At short lengths the difference `D` of two solutions satisfies
`D(g) = -D(ηβ·∇u)` with `θu - Δu = g`, a contraction. At other lengths `D = (1-(s/r)²) D R_s` with
the resolvent `R_s` at a short length `s`. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Gradient RealInnerProductSpace Laplacian

namespace PlanarDrift

namespace Particle

variable {η r : ℝ} {β : Plane → Plane} {ν μ μ' : Measure Plane}

/-- The equation of the resolvent holds for smooth functions which are bounded with their gradient
and Laplacian. -/
theorem integral_of_smooth_bounded (hβ : Measurable β) (hβ1 : ∀ x, ‖β x‖ ≤ 1)
    [IsFiniteMeasure ν] (h : IsResolventLaw η r β ν μ) {u : Plane → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) {C : ℝ} (hC : ∀ x, |u x| ≤ C ∧ ‖∇ u x‖ ≤ C ∧ |Δ u x| ≤ C) :
    ∫ y, (u y - r ^ 2 * generator η β u y) ∂μ = ∫ y, u y ∂ν := by
  have := h.isFiniteMeasure
  obtain ⟨χ, hχ, h01, h1, -⟩ := exists_cutoff
  obtain ⟨A, hA0, hA⟩ := exists_generator_affine_bound hχ η
  obtain ⟨A', hA0', hA'⟩ := exists_bound hχ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
  let s : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hs1 : ∀ n, s n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  let c : ℕ → Plane → ℝ := fun n y => χ (s n • (y - 0))
  have hc : ∀ n, IsTest univ (c n) := fun n => isTest_comp hχ 0 (hs0 n).ne'
  have hcu : ∀ n, IsTest univ fun y => c n y * u y := fun n => (hc n).smooth_mul' hu
  have hc1 : ∀ n y, |c n y| ≤ 1 := fun n y => by
    rw [abs_of_nonneg (h01 _).1]; exact (h01 _).2
  have hcg : ∀ n y, ‖∇ (c n) y‖ ≤ A' := fun n y => by
    rw [gradient_comp_affine hχ.contDiff, norm_smul, Real.norm_of_nonneg (hs0 n).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hs1 n)).trans (hA' _).2.1
  have hcL : ∀ n y, |generator η β (c n) y| ≤ A * 2 := fun n y => by
    refine (hA β hβ1 0 (s n) y).trans (mul_le_mul_of_nonneg_left ?_ hA0)
    rw [abs_of_pos (hs0 n)]
    nlinarith [hs0 n, hs1 n]
  have hug : ∀ y, |generator η β u y| ≤ C + |η| * C := fun y => (abs_generator_le hβ1 y).trans
    (add_le_add (hC y).2.2 (mul_le_mul_of_nonneg_left (hC y).2.1 (abs_nonneg _)))
  set G : ℝ := (C + |η| * C) + 2 * (A' * C) + C * (A * 2) with hG
  have hgb : ∀ n y, |generator η β (fun y => c n y * u y) y| ≤ G := by
    intro n y
    rw [generator_mul (hc n).contDiff hu]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc1 n y)).trans (hug y)
    · rw [abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) zero_le_two
      exact mul_le_mul (hcg n y) (hC y).2.1 (norm_nonneg _) hA0'
    · rw [abs_mul]
      exact mul_le_mul (hC y).1 (hcL n y) (abs_nonneg _) hC0
  -- near a given point the cutoff is one for large `n`
  have hev : ∀ y, ∀ᶠ n in atTop, (fun y => c n y * u y) =ᶠ[𝓝 y] u := by
    intro y
    obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have h2 : ‖y‖ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h2] with z hz
    have h3 : c n z = 1 := h1 _ (by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (hs0 n).le]
      exact (inv_mul_le_one₀ (by positivity)).2 (le_of_lt hz))
    rw [h3, one_mul]
  have hum := hu.continuous.measurable
  have hbu : ∀ n y, |c n y * u y| ≤ C := fun n y => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hc1 n y)).trans (hC y).1
  have hl1 : Tendsto (fun n => ∫ y, (c n y * u y - r ^ 2 *
      generator η β (fun y => c n y * u y) y) ∂μ) atTop
      (𝓝 (∫ y, (u y - r ^ 2 * generator η β u y) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C + r ^ 2 * G) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun y => ?_) (.of_forall fun y => ?_)
    · exact ((hcu n).continuous.measurable.sub
        ((measurable_generator (hcu n).contDiff hβ).const_mul _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add (hbu n y) ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact mul_le_mul_of_nonneg_left (hgb n y) (sq_nonneg r)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev y] with n hn
      rw [generator_congr hn, hn.eq_of_nhds]
  have hl2 : Tendsto (fun n => ∫ y, c n y * u y ∂ν) atTop (𝓝 (∫ y, u y ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hcu n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall (hbu n)) (.of_forall fun y => tendsto_const_nhds.congr' ?_)
    filter_upwards [hev y] with n hn
    exact hn.eq_of_nhds.symm
  exact tendsto_nhds_unique (hl1.congr fun n => h.eq _ (hcu n)) hl2

/-- A bound of the difference of two finite measures by a contraction with an error. -/
theorem le_of_contraction [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {q e : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (he : 0 ≤ e) (h : ∀ M : ℝ, 0 ≤ M →
      (∀ f : Plane → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → |∫ x, f x ∂μ - ∫ x, f x ∂μ'| ≤ M) →
      ∀ f : Plane → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        |∫ x, f x ∂μ - ∫ x, f x ∂μ'| ≤ q * M + e) (f : Plane → ℝ) (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂μ - ∫ x, f x ∂μ'| ≤ e / (1 - q) := by
  set M : ℝ := μ.real univ + μ'.real univ with hM
  have hM0 : 0 ≤ M := by positivity
  have hq : 0 < 1 - q := sub_pos.2 hq1
  have h1 : ∀ n : ℕ, ∀ f : Plane → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      |∫ x, f x ∂μ - ∫ x, f x ∂μ'| ≤ q ^ n * M + e / (1 - q) := by
    intro n
    induction n with
    | zero =>
      intro f _ hf1
      have h2 : ∀ (m : Measure Plane) [IsFiniteMeasure m], |∫ x, f x ∂m| ≤ m.real univ :=
        fun m _ => by
          simpa using norm_integral_le_of_norm_le_const (μ := m) (f := f) (C := 1) (.of_forall hf1)
      rw [pow_zero, one_mul]
      exact ((abs_sub _ _).trans (add_le_add (h2 μ) (h2 μ'))).trans
        (le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      intro f hf hf1
      refine (h _ (by positivity) ih f hf hf1).trans_eq ?_
      field_simp
      ring
  have h3 : Tendsto (fun n : ℕ => q ^ n * M + e / (1 - q)) atTop (𝓝 (e / (1 - q))) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const M).add_const (e / (1 - q))
  exact ge_of_tendsto' h3 fun n => h1 n f hf hf1

private theorem eq_of_contraction [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (h : ∀ M : ℝ, 0 ≤ M →
      (∀ f : Plane → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → |∫ x, f x ∂μ - ∫ x, f x ∂μ'| ≤ M) →
      ∀ f : Plane → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        |∫ x, f x ∂μ - ∫ x, f x ∂μ'| ≤ q * M) : μ = μ' := by
  refine ext_of_bounded fun f hf hf1 => sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_
    (abs_nonneg _)))
  simpa using le_of_contraction hq0 hq1 le_rfl (fun M hM0 hM f hf hf1 => by
    simpa using h M hM0 hM f hf hf1) f hf hf1

/-- Comparison of two drifts at short lengths: the solutions differ by the mass of the set where the
drifts differ. -/
theorem compare_short (hB : Bg.YukawaBasic.Stmt) (hY : Bg.YukawaConv.Stmt) (hη : 0 < η)
    (hr : 0 < r) (hs : 2 * Real.pi * η * r ≤ 1) (hβ : Measurable β) (hβ1 : ∀ x, ‖β x‖ ≤ 1)
    {β' : Plane → Plane} (hβ' : Measurable β') (hβ1' : ∀ x, ‖β' x‖ ≤ 1)
    [IsFiniteMeasure ν] (h : IsResolventLaw η r β ν μ) (h' : IsResolventLaw η r β' ν μ')
    (f : Plane → ℝ) (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂μ'| ≤ 2 * μ'.real {y | β y ≠ β' y} := by
  have := h.isFiniteMeasure
  have := h'.isFiniteMeasure
  set e : ℝ := μ'.real {y | β y ≠ β' y} with he
  have hSm : MeasurableSet {y | β y ≠ β' y} := (measurableSet_eq_fun hβ hβ').compl
  refine (le_of_contraction (q := 1 / 2) (e := e) (by norm_num) (by norm_num) measureReal_nonneg
    (fun M hM0 hM f hf hf1 => ?_) f hf hf1).trans_eq (by ring)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, hg2, hgε⟩ := exists_test_approx (μ + μ') hf hf1 hε
  have hθ : (0 : ℝ) < (r ^ 2)⁻¹ := by positivity
  obtain ⟨u, hu, hue, hu0, hu1⟩ := exists_smooth_solution hB hY hθ hg hg2
  have hsq : √((r ^ 2)⁻¹) = r⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have hu1' : ∀ x, ‖∇ u x‖ ≤ Real.pi * r := fun x => (hu1 x).trans_eq (by
    rw [hsq]; field_simp)
  -- the functions `2ηβ·∇u` and `2ηβ'·∇u` are bounded by one
  let k : (Plane → Plane) → Plane → ℝ := fun β y => 2 * (η * ⟪β y, ∇ u y⟫)
  have hkm : ∀ β : Plane → Plane, Measurable β → Measurable (k β) := fun β hβ =>
    ((Measurable.inner hβ (continuous_gradient hu).measurable).const_mul η).const_mul 2
  have hk1 : ∀ β : Plane → Plane, (∀ x, ‖β x‖ ≤ 1) → ∀ x, |k β x| ≤ 1 := fun β hβ1 x => by
    have h2 : |⟪β x, ∇ u x⟫| ≤ Real.pi * r := ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hβ1 x))).trans (hu1' x)
    simp only [k, abs_mul, abs_two, abs_of_pos hη]
    calc 2 * (η * |⟪β x, ∇ u x⟫|) ≤ 2 * (η * (Real.pi * r)) := by gcongr
      _ = 2 * Real.pi * η * r := by ring
      _ ≤ 1 := hs
  have hue' : ∀ (β : Plane → Plane) (y : Plane),
      u y - r ^ 2 * generator η β u y = r ^ 2 * (g y + 1 / 2 * k β y) := fun β y => by
    have h3 : r ^ 2 * (r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    simp only [k]
    rw [← hue y, generator]
    linear_combination (-u y) * h3
  have hbound : ∃ C : ℝ, ∀ x, |u x| ≤ C ∧ ‖∇ u x‖ ≤ C ∧ |Δ u x| ≤ C := by
    refine ⟨2 / (r ^ 2)⁻¹ + Real.pi * r + 4, fun x => ⟨?_, ?_, ?_⟩⟩
    · linarith [hu0 x, mul_pos Real.pi_pos hr]
    · have : 0 ≤ 2 / (r ^ 2)⁻¹ := by positivity
      linarith [hu1' x]
    · have h4 : Δ u x = (r ^ 2)⁻¹ * u x - g x := by linarith [hue x]
      have h5 : |(r ^ 2)⁻¹ * u x| ≤ 2 := by
        rw [abs_mul, abs_of_pos hθ, ← le_div_iff₀' hθ]; exact hu0 x
      have : 0 ≤ 2 / (r ^ 2)⁻¹ := by positivity
      rw [h4]
      refine (abs_sub _ _).trans ?_
      linarith [hg2 x, mul_pos Real.pi_pos hr]
  obtain ⟨C, hC⟩ := hbound
  have hval : ∀ (β : Plane → Plane) (m : Measure Plane), Measurable β → (∀ x, ‖β x‖ ≤ 1) →
      IsResolventLaw η r β ν m →
      r ^ 2 * (∫ y, g y ∂m + 1 / 2 * ∫ y, k β y ∂m) = ∫ y, u y ∂ν := by
    intro β m hβ hβ1 hm
    have := hm.isFiniteMeasure
    rw [← integral_of_smooth_bounded hβ hβ1 hm hu hC]
    simp only [hue']
    have h11 : ∫ y, (g y + 1 / 2 * k β y) ∂m = ∫ y, g y ∂m + ∫ y, 1 / 2 * k β y ∂m :=
      integral_add (integrable_test m hg)
        ((integrable_of_abs_le (hkm β hβ) (hk1 β hβ1)).const_mul _)
    have h12 : ∫ y, 1 / 2 * k β y ∂m = 1 / 2 * ∫ y, k β y ∂m := integral_const_mul _ _
    rw [← h12, ← h11]
    exact (integral_const_mul _ _).symm
  have h6 := mul_left_cancel₀ (by positivity : r ^ 2 ≠ 0) 
    ((hval β μ hβ hβ1 h).trans (hval β' μ' hβ' hβ1' h').symm)
  have h7 := hM (k β) (hkm β hβ) (hk1 β hβ1)
  have hik := fun (β : Plane → Plane) hβ hβ1 =>
    integrable_of_abs_le (μ := μ') (hkm β hβ) (hk1 β hβ1)
  have h13 : |∫ y, k β y ∂μ' - ∫ y, k β' y ∂μ'| ≤ 2 * e := by
    refine (abs_integral_sub_le μ' (hik β hβ hβ1) (hik β' hβ' hβ1')).trans ?_
    calc ∫ y, |k β y - k β' y| ∂μ' ≤ ∫ y, {y | β y ≠ β' y}.indicator (fun _ => (2 : ℝ)) y ∂μ' := by
          refine integral_mono ((hik β hβ hβ1).sub (hik β' hβ' hβ1')).abs
            ((integrable_const _).indicator hSm) fun y => ?_
          by_cases hy : β y = β' y
          · rw [indicator_of_notMem fun h : β y ≠ β' y => h hy]
            simp [k, hy]
          · rw [indicator_of_mem (by exact hy)]
            exact (abs_sub _ _).trans (by linarith [hk1 β hβ1 y, hk1 β' hβ1' y])
      _ = 2 * e := by rw [integral_indicator_const _ hSm, smul_eq_mul, mul_comm]
  have hi : ∀ (m : Measure Plane) [IsFiniteMeasure m], Integrable (fun x => |f x - g x|) m :=
    fun m _ => ((integrable_of_abs_le hf hf1).sub (integrable_test m hg)).abs
  rw [integral_add_measure (hi _) (hi _)] at hgε
  have h8 := abs_le.1 (abs_integral_sub_le μ (integrable_of_abs_le hf hf1) (integrable_test μ hg))
  have h9 := abs_le.1
    (abs_integral_sub_le μ' (integrable_of_abs_le hf hf1) (integrable_test μ' hg))
  have h10 := abs_le.1 h7
  have h14 := abs_le.1 h13
  rw [abs_le]
  constructor <;> linarith [h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h14.1, h14.2]

/-- Uniqueness at short lengths. -/
theorem unique_short (hB : Bg.YukawaBasic.Stmt) (hY : Bg.YukawaConv.Stmt) (hη : 0 < η)
    (hr : 0 < r) (hs : 2 * Real.pi * η * r ≤ 1) (hβ : Measurable β) (hβ1 : ∀ x, ‖β x‖ ≤ 1)
    [IsFiniteMeasure ν] (h : IsResolventLaw η r β ν μ) (h' : IsResolventLaw η r β ν μ') :
    μ = μ' := by
  have := h.isFiniteMeasure
  have := h'.isFiniteMeasure
  refine ext_of_bounded fun f hf hf1 => sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_
    (abs_nonneg _)))
  simpa using compare_short hB hY hη hr hs hβ hβ1 hβ hβ1 h h' f hf hf1

end Particle

open Particle in
theorem Process.ResolventLawUnique.proof_of (hR : Process.ResolventLaw.Stmt)
    (hB : Bg.YukawaBasic.Stmt) (hY : Bg.YukawaConv.Stmt) : Process.ResolventLawUnique.Stmt := by
  intro η r β ν μ μ' hη hr hβ hβ1 hν h h'
  have := h.isFiniteMeasure
  have := h'.isFiniteMeasure
  have hπ := Real.pi_pos
  -- a short length `s ≤ r`
  set s : ℝ := min r (2 * Real.pi * η)⁻¹ with hs
  have hs0 : 0 < s := lt_min hr (by positivity)
  have hsr : s ≤ r := min_le_left _ _
  have hs1 : 2 * Real.pi * η * s ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  obtain ⟨hm, hlaw, -⟩ := hR η s β hη hs0 hβ hβ1
  let R : Kernel Plane Plane := ⟨resolventLaw η β s, hm⟩
  have hRm : IsMarkovKernel R := ⟨fun x => (hlaw x).1⟩
  have hRl : ∀ x, IsResolventLaw η s β (Measure.dirac x) (R x) := fun x => (hlaw x).2
  set a : ℝ := s ^ 2 / r ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : 0 ≤ 1 - a := sub_nonneg.2 ((div_le_one (by positivity)).2
    (pow_le_pow_left₀ hs0.le hsr 2))
  have hbf : ∀ (m : Measure Plane) [IsFiniteMeasure m],
      IsFiniteMeasure (ENNReal.ofReal (1 - a) • m.bind R) := fun m _ => by
    have : IsFiniteMeasure (m.bind R) := inferInstance
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  -- both sums solve the same equation at the length `s`
  let ν' : Measure Plane := ENNReal.ofReal a • ν + ENNReal.ofReal (1 - a) • (μ + μ')
  have hν' : IsFiniteMeasure ν' := by
    have h1 : IsFiniteMeasure (ENNReal.ofReal a • ν) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    have h2 : IsFiniteMeasure (ENNReal.ofReal (1 - a) • (μ + μ')) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    exact inferInstanceAs (IsFiniteMeasure (_ + _))
  have key : ∀ m m' : Measure Plane, IsFiniteMeasure m' → IsResolventLaw η r β ν m →
      μ + μ' = m + m' → IsResolventLaw η s β ν' (m + ENNReal.ofReal (1 - a) • m'.bind R) := by
    intro m m' _ hm hmm
    have := hm.isFiniteMeasure
    have := hbf m'
    refine ⟨inferInstance, fun φ hφ => ?_⟩
    have hi : ∀ (m : Measure Plane) [IsFiniteMeasure m],
        Integrable (fun y => φ y - s ^ 2 * generator η β φ y) m := fun m _ =>
      (integrable_test _ hφ).sub ((integrable_generator _ hφ hβ hβ1).const_mul _)
    have h1 : Integrable φ (ENNReal.ofReal a • ν) :=
      (integrable_test ν hφ).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable φ (ENNReal.ofReal (1 - a) • (m + m')) :=
      (integrable_test (m + m') hφ).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure (hi _) (hi _), integral_smul_measure,
      integral_bind_resolvent hRl hφ hβ hβ1, integral_resolvent hφ hβ hβ1]
    simp only [ν', hmm]
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_add_measure (integrable_test _ hφ) (integrable_test _ hφ), ← hm.eq φ hφ,
      integral_resolvent hφ hβ hβ1, ENNReal.toReal_ofReal ha0.le, ENNReal.toReal_ofReal ha1]
    have h3 : a * r ^ 2 = s ^ 2 := div_mul_cancel₀ _ (by positivity)
    simp only [smul_eq_mul]
    linear_combination (∫ y, generator η β φ y ∂m) * h3
  have h1 := unique_short hB hY hη hs0 hs1 hβ hβ1 (key μ μ' inferInstance h rfl)
    (key μ' μ inferInstance h' (add_comm _ _))
  -- so the difference is a contraction of itself
  refine eq_of_contraction (q := 1 - a) ha1 (by linarith) fun M hM0 hM f hf hf1 => ?_
  have := hbf μ
  have := hbf μ'
  have hi : ∀ (m : Measure Plane) [IsFiniteMeasure m], Integrable f m := fun m _ =>
    integrable_of_abs_le hf hf1
  have h2 := congrArg (fun m => ∫ x, f x ∂m) h1
  simp only [integral_add_measure (hi _) (hi _), integral_smul_measure, integral_bind (hi _),
    ENNReal.toReal_ofReal ha1, smul_eq_mul] at h2
  have h3 := hM (fun x => ∫ y, f y ∂(R x)) hf.stronglyMeasurable.integral_kernel.measurable
    fun x => by
      simpa using norm_integral_le_of_norm_le_const (μ := R x) (f := f) (C := 1) (.of_forall hf1)
  have h4 : ∫ x, f x ∂μ - ∫ x, f x ∂μ' =
      (1 - a) * (∫ x, ∫ y, f y ∂(R x) ∂μ - ∫ x, ∫ y, f y ∂(R x) ∂μ') := by linarith
  rw [h4, abs_mul, abs_of_nonneg ha1]
  exact mul_le_mul_of_nonneg_left h3 ha1

end PlanarDrift
