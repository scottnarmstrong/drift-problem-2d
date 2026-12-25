module

public import PlanarDrift.Proofs.Good.AssemblyDual

/-! Tools for `Good.WeightedUnit`, §13.3: a function times a power of the distance to the
boundary, cut off in the layer of width `τ`; its norms with the weight `dist^{-1/24}`; and the limit
`τ → 0`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.WeightedUnit

/-- The function `g dist^a` in `{dist > τ}`, and `0` elsewhere. -/
noncomputable def cut (U : Set Plane) (τ a : ℝ) (g : Plane → ℝ) : Plane → ℝ :=
  {x | τ < Metric.infDist x Uᶜ}.indicator fun x => g x * Metric.infDist x Uᶜ ^ a

theorem measurableSet_far (U : Set Plane) (τ : ℝ) :
    MeasurableSet {x : Plane | τ < Metric.infDist x Uᶜ} :=
  (isOpen_lt continuous_const (Metric.continuous_infDist_pt _)).measurableSet

/-- An integral over `{dist > τ}` as an integral over `U`. -/
theorem setIntegral_cut (U : Set Plane) (τ a : ℝ) (g w : Plane → ℝ) :
    ∫ x in {x ∈ U | τ < Metric.infDist x Uᶜ}, g x * Metric.infDist x Uᶜ ^ a * w x =
      ∫ x in U, cut U τ a g x * w x := by
  have h := setIntegral_indicator (μ := volume) (s := U) (measurableSet_far U τ)
    (f := fun x => g x * Metric.infDist x Uᶜ ^ a * w x)
  refine Eq.trans h.symm (integral_congr_ae (ae_of_all _ fun x => ?_))
  by_cases hx : τ < Metric.infDist x Uᶜ <;> simp [cut, indicator, hx]

/-- The square of the function with the power `-5/8`. -/
theorem cut_sq {U : Set Plane} {τ : ℝ} (hτ : 0 < τ) (g : Plane → ℝ) (x : Plane) :
    cut U τ (-(5 / 8)) g x ^ 2 = {x | τ < Metric.infDist x Uᶜ}.indicator
      (fun x => g x ^ 2 * Metric.infDist x Uᶜ ^ (-(5 / 4) : ℝ)) x := by
  by_cases hx : τ < Metric.infDist x Uᶜ
  · have h0 := hτ.trans hx
    simp only [cut, indicator, mem_ofPred_eq, hx, ite_true, mul_pow]
    rw [← Real.rpow_mul_natCast h0.le]
    norm_num
  · simp [cut, indicator, hx]

/-- The same as a product of the functions with the powers `-5/4` and `0`. -/
theorem cut_mul_self {U : Set Plane} {τ : ℝ} (hτ : 0 < τ) (g : Plane → ℝ) (x : Plane) :
    cut U τ (-(5 / 4)) g x * g x = cut U τ (-(5 / 8)) g x * cut U τ (-(5 / 8)) g x := by
  rw [← sq, cut_sq hτ]
  by_cases hx : τ < Metric.infDist x Uᶜ
  · simp only [cut, indicator, mem_ofPred_eq, hx, ite_true]
    ring
  · simp [cut, indicator, hx]

theorem memLp_cut {U : Set Plane} {τ a : ℝ} (hτ : 0 < τ) (ha : a ≤ 0) {g : Plane → ℝ}
    (hg : MemLp g 2 (volume.restrict U)) : MemLp (cut U τ a g) 2 (volume.restrict U) := by
  refine hg.of_le_mul (c := τ ^ a) ?_ (ae_of_all _ fun x => ?_)
  · exact (hg.aestronglyMeasurable.mul (((Metric.continuous_infDist_pt _).measurable.pow_const
      a).aestronglyMeasurable)).indicator (measurableSet_far U τ)
  · by_cases hx : τ < Metric.infDist x Uᶜ
    · simp only [cut, indicator, mem_ofPred_eq, hx, ite_true, norm_mul]
      rw [mul_comm, Real.norm_of_nonneg (Real.rpow_nonneg (hτ.trans hx).le a)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hτ hx.le ha) (norm_nonneg _)
    · simp only [cut, indicator, mem_ofPred_eq, hx, ite_false, norm_zero]
      positivity

/-- In the double of a square `W` with `4W ⊆ U` the distance is at least the side of `W`. -/
theorem side_le_infDist {U : Set Plane} (hU : (Uᶜ).Nonempty) {y : Plane} {ℓ : ℝ}
    (hsub : openSquare y (4 * ℓ) ⊆ U) {x : Plane} (hx : x ∈ openSquare y (2 * ℓ)) :
    ℓ ≤ Metric.infDist x Uᶜ := by
  refine (Metric.le_infDist hU).2 fun z hz => ?_
  by_contra hlt
  rw [not_le] at hlt
  refine hz (hsub fun i => ?_)
  have h1 : |x i - z i| ≤ dist x z := by
    have := PiLp.norm_apply_le (x - z) i
    rwa [Real.norm_eq_abs, ← dist_eq_norm] at this
  have h2 := hx i
  have h3 := abs_sub_le (z i) (x i) (y i)
  rw [abs_sub_comm] at h1
  linarith

/-- The bound of the dual solution and `dist · g dist^{-5/4}`, in the norm with the weight. -/
theorem lintegral_weight_cut_le {U : Set Plane} (hUo : IsOpen U) (hU : U ⊆ openSquare 0 1) {τ : ℝ}
    (hτ : 0 < τ) {g : Plane → ℝ} (hg : MemLp g 2 (volume.restrict U)) (a : Plane → ℝ≥0∞) {Ka : ℝ}
    (hKa : 0 ≤ Ka)
    (h : ∫⁻ x in U, a x ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ≤
      ENNReal.ofReal Ka) :
    ∫⁻ x in U, (a x + ENNReal.ofReal (Metric.infDist x Uᶜ) * ‖cut U τ (-(5 / 4)) g x‖ₑ) ^ 2 *
        ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ≤
      ENNReal.ofReal (2 * (Ka + ∫ x in U, cut U τ (-(5 / 8)) g x ^ 2)) := by
  have hm := memLp_cut hτ (show (-(5 / 8) : ℝ) ≤ 0 by norm_num) hg
  have hI : ∫⁻ x in U, ‖cut U τ (-(5 / 8)) g x‖ₑ ^ 2 =
      ENNReal.ofReal (∫ x in U, cut U τ (-(5 / 8)) g x ^ 2) := by
    rw [lintegral_enorm_sq hm]
    simp
  have key : ∀ x ∈ U, ENNReal.ofReal (Metric.infDist x Uᶜ) ^ 2 * ‖cut U τ (-(5 / 4)) g x‖ₑ ^ 2 *
      ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ≤
        ‖cut U τ (-(5 / 8)) g x‖ₑ ^ 2 := by
    intro x hx
    have hd0 := infDist_compl_pos hUo hU hx
    have hd1 := infDist_lt_one hU hx
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow hd0.le,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Real.norm_eq_abs, sq_abs]
    rw [cut_sq hτ]
    by_cases hx' : τ < Metric.infDist x Uᶜ
    · simp only [cut, indicator, mem_ofPred_eq, hx', ite_true]
      set d := Metric.infDist x Uᶜ
      have e : d ^ 2 * (g x * d ^ (-(5 / 4) : ℝ)) ^ 2 * d ^ (-(1 / 24) : ℝ) =
          g x ^ 2 * d ^ (-(13 / 24) : ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hd0.le, ← Real.rpow_natCast d 2,
          show (-(13 / 24) : ℝ) = ((2 : ℕ) : ℝ) + (-(5 / 4)) * ((2 : ℕ) : ℝ) + -(1 / 24) by
            norm_num, Real.rpow_add hd0, Real.rpow_add hd0]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd0 hd1.le (by norm_num)) (sq_nonneg _)
    · simp [cut, indicator, hx']
  calc _ ≤ ∫⁻ x in U, 2 * (a x ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) +
        ‖cut U τ (-(5 / 8)) g x‖ₑ ^ 2) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
        have hk := key x hx
        set w := ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ))
        set D := ENNReal.ofReal (Metric.infDist x Uᶜ)
        set b := ‖cut U τ (-(5 / 4)) g x‖ₑ
        have hsq : (a x + D * b) ^ 2 ≤ 2 * (a x ^ 2 + (D * b) ^ 2) := by
          have := ENNReal.rpow_add_le_mul_rpow_add_rpow (a x) (D * b) (p := 2) (by norm_num)
          norm_num at this
          exact_mod_cast this
        calc (a x + D * b) ^ 2 * w ≤ 2 * (a x ^ 2 + (D * b) ^ 2) * w := by gcongr
          _ = 2 * (a x ^ 2 * w + D ^ 2 * b ^ 2 * w) := by ring
          _ ≤ _ := by gcongr
    _ = 2 * ((∫⁻ x in U, a x ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ))) +
        ∫⁻ x in U, ‖cut U τ (-(5 / 8)) g x‖ₑ ^ 2) := by
        rw [lintegral_const_mul' _ _ (by simp),
          lintegral_add_right' _ (hm.aestronglyMeasurable.enorm.pow_const 2)]
    _ ≤ 2 * (ENNReal.ofReal Ka + ENNReal.ofReal (∫ x in U, cut U τ (-(5 / 8)) g x ^ 2)) := by
        rw [hI]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add hKa (integral_nonneg fun x => sq_nonneg _),
          ENNReal.ofReal_mul (p := 2) (by norm_num)]
        simp

/-- The limit `τ → 0`. -/
theorem lintegral_le_of_cut {U : Set Plane} (hUo : IsOpen U) (hU : U ⊆ openSquare 0 1)
    {g : Plane → ℝ} (hg : MemLp g 2 (volume.restrict U)) {M : ℝ}
    (h : ∀ τ : ℝ, 0 < τ → √(∫ x in U, cut U τ (-(5 / 8)) g x ^ 2) ≤ M) :
    (∫⁻ x in U, ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(5 / 4) : ℝ))) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal M := by
  have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans (h 1 one_pos)
  set F : Plane → ℝ≥0∞ := fun x =>
    ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(5 / 4) : ℝ)) with hF
  set S : ℕ → Set Plane := fun n => U ∩ {x | 1 / ((n : ℝ) + 1) < Metric.infDist x Uᶜ} with hS
  have hSm : Monotone S := fun m n hmn x hx =>
    ⟨hx.1, (Nat.one_div_le_one_div (α := ℝ) hmn).trans_lt hx.2⟩
  have hSU : ⋃ n, S n = U := by
    refine Subset.antisymm (iUnion_subset fun n => inter_subset_left) fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (infDist_compl_pos hUo hU hx)
    exact mem_iUnion.2 ⟨n, hx, hn⟩
  have hn : ∀ n, ∫⁻ x in S n, F x ≤ ENNReal.ofReal M ^ 2 := by
    intro n
    have hτ : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hm := memLp_cut hτ (show (-(5 / 8) : ℝ) ≤ 0 by norm_num) hg
    have e : ∫⁻ x in S n, F x = ∫⁻ x in U, ‖cut U (1 / ((n : ℝ) + 1)) (-(5 / 8)) g x‖ₑ ^ 2 := by
      simp only [hS]
      rw [inter_comm, ← setLIntegral_indicator (measurableSet_far U _)]
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm (cut _ _ _ _ _), ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
        sq_abs, cut_sq hτ]
      by_cases hx : 1 / ((n : ℝ) + 1) < Metric.infDist x Uᶜ
      · simp only [indicator, mem_ofPred_eq, hx, ite_true, hF]
        rw [ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm (g x),
          ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
      · simp only [indicator, mem_ofPred_eq, hx, ite_false, ENNReal.ofReal_zero]
    rw [e, lintegral_enorm_sq hm, ← ENNReal.ofReal_pow hM]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using (Real.sqrt_le_left hM).1 (h _ hτ)
  have hU2 : ∫⁻ x in U, F x ≤ ENNReal.ofReal M ^ 2 := by
    conv_lhs => rw [← hSU]
    rw [setLIntegral_iUnion_of_directed _ hSm.directed_le]
    exact iSup_le hn
  refine (ENNReal.rpow_le_rpow hU2 (by norm_num)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end PlanarDrift.WeightedUnit
