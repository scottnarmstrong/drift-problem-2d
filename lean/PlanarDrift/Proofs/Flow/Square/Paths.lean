module

public import PlanarDrift.Statements.Flow.Escape
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Combinatorics.Pigeonhole

/-! `Flow.Paths.Stmt` (`u.s7.paths`, §7.1): the iteration of (7.5) along a path which
does not meet itself, the number of the paths, and the pigeonhole principle for the classes modulo
`4ℤ²`. A path is given by its steps. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowSquare

/-- The 24 steps `d ∈ ℤ²` with `0 < |d| ≤ 2`. -/
@[expose] def steps : Finset (Fin 2 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-2) 2).erase 0

theorem card_steps : steps.card = 24 := by
  rw [steps, Finset.card_erase_of_mem (by simp), Fintype.card_piFinset]
  simp

theorem mem_steps {d : Fin 2 → ℤ} (h0 : 0 < ‖d‖) (h2 : ‖d‖ ≤ 2) : d ∈ steps := by
  rw [steps, Finset.mem_erase, Fintype.mem_piFinset]
  refine ⟨norm_pos_iff.1 h0, fun i => ?_⟩
  have h := (norm_le_pi_norm d i).trans h2
  rw [Int.norm_eq_abs] at h
  have h' : |d i| ≤ 2 := by exact_mod_cast h
  exact Finset.mem_Icc.2 (abs_le.1 h')

/-- The position after `i` steps. -/
@[expose] def pos {n : ℕ} (d : Fin n → Fin 2 → ℤ) (i : ℕ) : Fin 2 → ℤ :=
  ∑ k ∈ Finset.range i, if h : k < n then d ⟨k, h⟩ else 0

/-- The sequences of steps whose first `n` positions are different. -/
@[expose] noncomputable def paths (n : ℕ) : Finset (Fin n → Fin 2 → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin n => steps).filter
    fun d => Function.Injective fun i : Fin n => pos d i

theorem card_paths_le (n : ℕ) : (paths n).card ≤ 24 ^ n := by
  classical
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp [card_steps]

/-- The deterministic part, §7.1: a positive `m₀` is at most the product along some path. -/
theorem exists_path {lam m : (Fin 2 → ℤ) → ℝ≥0∞} {θ : ℝ} {n : ℕ} (hθ : 0 < θ)
    (hlam : ∀ j, lam j < 1) (hm : ∀ j, m j ≤ 1)
    (h : ∀ j, ‖j‖ < 2 * n → ∃ j', 0 < ‖j' - j‖ ∧ ‖j' - j‖ ≤ 2 ∧ m j ≤ lam j ^ θ * m j')
    (h0 : m 0 ≠ 0) : ∃ d ∈ paths n, m 0 ≤ ∏ i : Fin n, lam (pos d i) ^ θ := by
  classical
  -- the next index
  choose! next hn1 hn2 hn3 using h
  set j : ℕ → Fin 2 → ℤ := fun i => next^[i] 0 with hj
  have hjs : ∀ i, j (i + 1) = next (j i) := fun i => Function.iterate_succ_apply' _ _ _
  have hlt1 : ∀ i, lam i ^ θ < 1 := fun i => ENNReal.rpow_lt_one (hlam i) hθ
  have key : ∀ i ≤ n, ‖j i‖ ≤ 2 * i ∧ m 0 ≤ (∏ k ∈ Finset.range i, lam (j k) ^ θ) * m (j i) := by
    intro i
    induction i with
    | zero => intro _; simp [hj]
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 : ‖j i‖ < 2 * n := by
        have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
        linarith
      refine ⟨?_, ?_⟩
      · have := norm_add_le (next (j i) - j i) (j i)
        rw [sub_add_cancel] at this
        rw [hjs]
        push_cast
        linarith [hn2 _ h3]
      · rw [Finset.prod_range_succ, mul_assoc, hjs]
        exact h2.trans (mul_le_mul' le_rfl (hn3 _ h3))
  have hpos : ∀ i ≤ n, m (j i) ≠ 0 := fun i hi h' => by
    have := (key i hi).2
    rw [h', mul_zero] at this
    exact h0 (le_antisymm this bot_le)
  have hnorm : ∀ i < n, ‖j i‖ < 2 * n := fun i hi => by
    have h1 := (key i hi.le).1
    have : (i : ℝ) < n := by exact_mod_cast hi
    linarith
  have hstep : ∀ i < n, m (j i) < m (j (i + 1)) := fun i hi => by
    have h2 := hn3 _ (hnorm i hi)
    rw [← hjs] at h2
    refine h2.trans_lt ?_
    calc _ < 1 * m (j (i + 1)) := ENNReal.mul_lt_mul_left (hpos _ hi)
          ((hm _).trans_lt ENNReal.one_lt_top).ne (hlt1 _)
      _ = _ := one_mul _
  have hmono : ∀ i k, i < k → k ≤ n → m (j i) < m (j k) := by
    intro i k hik
    induction k, hik using Nat.le_induction with
    | base => intro hk; exact hstep i hk
    | succ k hik ih => intro hk; exact (ih (by omega)).trans (hstep k hk)
  -- the steps
  set d : Fin n → Fin 2 → ℤ := fun i => j (i + 1) - j i with hd
  have hposd : ∀ i ≤ n, pos d i = j i := fun i hi => by
    have : pos d i = ∑ k ∈ Finset.range i, (j (k + 1) - j k) :=
      Finset.sum_congr rfl fun k hk => by
        rw [dite_eq_left (lt_of_lt_of_le (Finset.mem_range.1 hk) hi)]
    rw [this, Finset.sum_range_sub]
    simp [hj]
  refine ⟨d, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, fun i k hik => ?_⟩
    · have h1 := hnorm i i.2
      simp only [hd, hjs]
      exact mem_steps (hn1 _ h1) (hn2 _ h1)
    · simp only [hposd _ i.2.le, hposd _ k.2.le] at hik
      rcases lt_trichotomy i k with h' | h' | h'
      · exact absurd (hmono i k h' k.2.le) (by rw [hik]; exact lt_irrefl _)
      · exact h'
      · exact absurd (hmono k i h' i.2.le) (by rw [hik]; exact lt_irrefl _)
  · have h1 := (key n le_rfl).2
    rw [Finset.prod_range fun k => lam (j k) ^ θ] at h1
    calc m 0 ≤ _ := h1
      _ ≤ (∏ i : Fin n, lam (j i) ^ θ) * 1 := by gcongr; exact hm _
      _ = _ := by rw [mul_one]; exact Finset.prod_congr rfl fun i _ => by rw [hposd _ i.2.le]

/-- The probabilistic part, §7.1: the mean of the product along a path. -/
theorem lintegral_path_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : (Fin 2 → ℤ) → Ω → ℝ≥0∞} (hm : ∀ j, Measurable (lam j)) (h1 : ∀ j ω, lam j ω < 1)
    {A : ℝ} (hA : 1 ≤ A) (hE : ∀ j, ∫⁻ ω, lam j ω ∂P ≤ ENNReal.ofReal (A ^ (-16 : ℤ)))
    (hi : ∀ c : Fin 2 → ℤ, iIndepFun (fun i : Fin 2 → ℤ => lam (c + 4 • i)) P) {n : ℕ}
    {γ : Fin n → Fin 2 → ℤ} (hγ : Function.Injective γ) :
    ∫⁻ ω, ∏ i, lam (γ i) ω ∂P ≤ ENNReal.ofReal (A ^ n)⁻¹ := by
  classical
  -- a class with many indices
  set cls : Fin n → Fin 2 → ℤ := fun i a => γ i a % 4 with hcls
  obtain ⟨c, _, hc⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := Fintype.piFinset fun _ : Fin 2 => Finset.Ico 0 4)
    (f := cls) (b := (n : ℝ) / 16)
    (fun i _ => Fintype.mem_piFinset.2 fun a => Finset.mem_Ico.2
      ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩) ⟨0, by simp⟩
    (by rw [Fintype.card_piFinset]; simp; linarith)
  set s := Finset.univ.filter fun i : Fin n => cls i = c with hs
  set q : Fin n → Fin 2 → ℤ := fun i a => γ i a / 4 with hq
  have hγq : ∀ i ∈ s, γ i = c + 4 • q i := fun i hi => by
    have h2 : cls i = c := (Finset.mem_filter.1 hi).2
    ext a
    rw [← h2]
    simp only [Pi.add_apply, hcls, hq, nsmul_eq_mul]
    push_cast
    exact (Int.emod_add_mul_ediv _ _).symm
  have hinj : InjOn q s := fun i hi k hk hik => hγ (by rw [hγq i hi, hγq k hk, hik])
  have hcard : n ≤ 16 * s.card := by
    rw [div_le_iff₀ (by norm_num)] at hc
    have : (n : ℝ) ≤ 16 * s.card := by linarith
    exact_mod_cast this
  have hA0 : 0 < A := by linarith
  have hsub : ∫⁻ ω, ∏ i, lam (γ i) ω ∂P ≤ ∫⁻ ω, ∏ i ∈ s, lam (γ i) ω ∂P :=
    lintegral_mono fun ω => Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ s)
      fun i _ _ => (h1 _ ω).le
  refine hsub.trans ?_
  have hprod : ∀ ω, ∏ i ∈ s, lam (γ i) ω = ∏ t : s.image q, lam (c + 4 • (t : Fin 2 → ℤ)) ω :=
    fun ω => by
      rw [Finset.prod_coe_sort (s.image q) fun t => lam (c + 4 • t) ω, Finset.prod_image hinj]
      exact Finset.prod_congr rfl fun i hi => by rw [hγq i hi]
  simp only [hprod]
  have hind := (hi c).precomp (Subtype.val_injective (p := fun t => t ∈ s.image q))
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind fun t => hm _]
  refine (Finset.prod_le_prod fun t _ => hE _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_image_of_injOn hinj,
    ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [zpow_neg, inv_pow]
  refine inv_anti₀ (by positivity) ?_
  calc A ^ n ≤ A ^ (16 * s.card) := pow_le_pow_right₀ hA hcard
    _ = _ := by rw [pow_mul]; norm_cast

/-- Jensen's inequality for `t ↦ t^θ`, `0 < θ ≤ 1`. -/
theorem lintegral_rpow_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ ω, f ω ^ θ ∂P ≤ (∫⁻ ω, f ω ∂P) ^ θ := by
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le hθ.1 hθ.2 P hf.aestronglyMeasurable
  simp only [eLpNorm', enorm_eq_self, ENNReal.rpow_one, div_one] at h
  have h2 := ENNReal.rpow_le_rpow h hθ.1.le
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hθ.1.ne', ENNReal.rpow_one] at h2

end PlanarDrift.FlowSquare

open PlanarDrift.FlowSquare

namespace PlanarDrift

/-- `u.s7.paths`, §7.1. -/
theorem Flow.Paths.proof : Flow.Paths.Stmt := by
  classical
  intro Ω _ P _ lam θ n hθ hm h1 hE hi
  set S : Ω → ℝ≥0∞ := fun ω => ∑ d ∈ paths n, ∏ i : Fin n, lam (pos d i) ω with hS
  have hSm : Measurable S :=
    Finset.measurable_sum _ fun d _ => Finset.measurable_prod _ fun i _ => hm _
  have hA : (1 : ℝ) ≤ 24 * Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hSE : ∫⁻ ω, S ω ∂P ≤ ENNReal.ofReal (Real.exp (-n)) := by
    rw [lintegral_finsetSum _ fun d _ => Finset.measurable_prod _ fun i _ => hm _]
    refine (Finset.sum_le_sum fun d hd =>
      lintegral_path_le hm h1 hA hE hi (Finset.mem_filter.1 hd).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc : ((paths n).card : ℝ) ≤ 24 ^ n := by exact_mod_cast card_paths_le n
    calc _ ≤ (24 : ℝ) ^ n * ((24 * Real.exp 1) ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by
        rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
          ← Real.exp_nat_mul, mul_one, Real.exp_neg]
  refine ⟨fun ω => min 1 (S ω ^ θ), measurable_const.min (hSm.pow_const θ),
    fun ω => min_le_left _ _, ?_, fun ω m hm1 hmk => ?_⟩
  · calc _ ≤ ∫⁻ ω, S ω ^ θ ∂P := lintegral_mono fun ω => min_le_right _ _
      _ ≤ (∫⁻ ω, S ω ∂P) ^ θ := lintegral_rpow_le hSm hθ
      _ ≤ ENNReal.ofReal (Real.exp (-n)) ^ θ := ENNReal.rpow_le_rpow hSE hθ.1.le
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2; ring
  · refine le_min (hm1 0) ?_
    by_cases h0 : m 0 = 0
    · rw [h0]; exact bot_le
    obtain ⟨d, hd, h2⟩ := exists_path hθ.1 (fun j => h1 j ω) hm1 hmk h0
    rw [ENNReal.prod_rpow_of_nonneg hθ.1.le] at h2
    refine h2.trans (ENNReal.rpow_le_rpow ?_ hθ.1.le)
    exact Finset.single_le_sum (f := fun d => ∏ i : Fin n, lam (pos d i) ω)
      (fun _ _ => bot_le) hd

end PlanarDrift

end
