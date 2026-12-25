module

public import PlanarDrift.Defs.Residual
public import Mathlib.Probability.Moments.Variance
import PlanarDrift.Proofs.Flow.Bonds.Weights

/-! Tools for Step 1 of Lemma 11.8, §11.4: the inequality of Cauchy and Schwarz for
covariances, and the sum over the pairs of points of a block of `n²` points. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.LeadingLocal

/-! ### Covariances -/

section Cov

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}

private lemma variance_le_sq {A : ℝ} (hX : MemLp X 2 μ) (hA : 0 ≤ A)
    (h : eLpNorm X 2 μ ≤ ENNReal.ofReal A) : Var[X; μ] ≤ A ^ 2 := by
  rw [hX.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff hA] at h
  norm_num only [ENNReal.toReal_ofNat] at h
  have h0 : 0 ≤ ∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun _ => by positivity
  refine (variance_le_expectation_sq hX.aestronglyMeasurable).trans ?_
  have e : ∫ ω, (X ^ 2) ω ∂μ = ∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ := by
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp
  rw [e]
  calc _ = ((∫ ω, ‖X ω‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h0]
    _ ≤ A ^ 2 := by gcongr

/-- The inequality of Cauchy and Schwarz for a covariance. -/
lemma abs_cov_le_mul {A B : ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hXA : eLpNorm X 2 μ ≤ ENNReal.ofReal A) (hYB : eLpNorm Y 2 μ ≤ ENNReal.ofReal B) :
    |cov[X, Y; μ]| ≤ A * B := by
  have h1 : ∀ t : ℝ, 0 ≤ Var[X; μ] * (t * t) + 2 * cov[X, Y; μ] * t + Var[Y; μ] := fun t => by
    have h2 := variance_add (hX.const_mul t) hY
    rw [show Var[fun ω => t * X ω; μ] = t ^ 2 * Var[X; μ] from variance_const_mul t X μ,
      show cov[fun ω => t * X ω, Y; μ] = t * cov[X, Y; μ] from covariance_const_mul_left t] at h2
    have h3 := variance_nonneg ((fun ω => t * X ω) + Y) μ
    rw [h2] at h3
    linarith
  have h4 := discrim_le_zero h1
  rw [discrim] at h4
  have h5 := variance_le_sq hX hA hXA
  have h6 := variance_le_sq hY hB hYB
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by linarith
    _ ≤ A ^ 2 * B ^ 2 := mul_le_mul h5 h6 (variance_nonneg _ _) (by positivity)
    _ = _ := by ring

/-- Two pairs of variables which are close in `L²` have close covariances. -/
lemma abs_cov_sub_le {X' Y' : Ω → ℝ} {M ε : ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hX' : MemLp X' 2 μ) (hY' : MemLp Y' 2 μ) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hXM : eLpNorm X 2 μ ≤ ENNReal.ofReal M) (hYM : eLpNorm Y 2 μ ≤ ENNReal.ofReal M)
    (h1 : eLpNorm (fun ω => X ω - X' ω) 2 μ ≤ ENNReal.ofReal ε)
    (h2 : eLpNorm (fun ω => Y ω - Y' ω) 2 μ ≤ ENNReal.ofReal ε) :
    |cov[X, Y; μ] - cov[X', Y'; μ]| ≤ ε * (2 * M + ε) := by
  have hX'M : eLpNorm X' 2 μ ≤ ENNReal.ofReal (M + ε) := by
    have e : X' = X - fun ω => X ω - X' ω := by ext ω; simp
    rw [e, ENNReal.ofReal_add hM hε]
    exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add hXM h1)
  have e : cov[X, Y; μ] - cov[X', Y'; μ] =
      cov[X - X', Y; μ] + cov[X', Y - Y'; μ] := by
    rw [covariance_sub_left hX hX' hY, covariance_sub_right hX' hY hY']
    ring
  rw [e]
  have h3 := abs_cov_le_mul (hX.sub hX') hY hε hM h1 hYM
  have h4 := abs_cov_le_mul hX' (hY.sub hY') (by positivity) hε hX'M h2
  calc _ ≤ ε * M + (M + ε) * ε := (abs_add_le _ _).trans (add_le_add h3 h4)
    _ = _ := by ring

end Cov

/-! ### Blocks -/

/-- The points `w` with `|w|_∞ ≤ N`. -/
@[expose] def box (N : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

lemma mem_box {N : ℕ} {w : Fin 2 → ℤ} : w ∈ box N ↔ ∀ i, |w i| ≤ N := by
  simp [box, abs_le]

lemma card_box (N : ℕ) : (box N).card = (2 * N + 1) ^ 2 := by
  rw [box, Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Icc, sq]
  congr 1 <;> lia

/-- The points of an interval of length `n` which leave it after a shift by `w`. -/
private lemma card_leave_interval (a w : ℤ) (n : ℕ) :
    ((Finset.Ico a (a + n)).filter fun t => t + w ∉ Finset.Ico a (a + n)).card ≤ w.natAbs := by
  rcases le_total 0 w with hw | hw
  · refine (Finset.card_le_card (t := Finset.Ico (a + n - w) (a + n)) fun t ht => ?_).trans ?_
    · simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
      lia
    · rw [Int.card_Ico]; lia
  · refine (Finset.card_le_card (t := Finset.Ico a (a - w)) fun t ht => ?_).trans ?_
    · simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
      lia
    · rw [Int.card_Ico]; lia

/-- The square block with corner `a` and side `n`. -/
@[expose] def cube (n : ℕ) (a : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (a i) (a i + n)

lemma card_cube (n : ℕ) (a : Fin 2 → ℤ) : (cube n a).card = n ^ 2 := by
  simp [cube, Fintype.card_piFinset, sq]

/-- The points of a block which leave it after a shift by `w`. -/
private lemma card_leave (a w : Fin 2 → ℤ) {n N : ℕ} (hw : w ∈ box N) :
    ((cube n a).filter fun z => z + w ∉ cube n a).card ≤ 2 * N * n := by
  set I : Fin 2 → Finset ℤ := fun i => Finset.Ico (a i) (a i + n)
  set J : Fin 2 → Finset ℤ := fun i => (I i).filter fun t => t + w i ∉ I i
  have hI : ∀ i, (I i).card = n := fun i => by simp [I]
  have hJ : ∀ i, (J i).card ≤ N := fun i => by
    have h1 := card_leave_interval (a i) (w i) n
    have h2 := mem_box.1 hw i
    rw [Int.abs_eq_natAbs] at h2
    refine h1.trans ?_
    lia
  have hsub : ((cube n a).filter fun z => z + w ∉ cube n a) ⊆
      Fintype.piFinset ![J 0, I 1] ∪ Fintype.piFinset ![I 0, J 1] := by
    intro z hz
    simp only [Finset.mem_filter, cube, Fintype.mem_piFinset, Fin.forall_fin_two, Pi.add_apply,
      Finset.mem_union, Matrix.cons_val_zero, Matrix.cons_val_one, J, I] at hz ⊢
    tauto
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  simp only [Fintype.card_piFinset, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hI]
  have h0 := Nat.mul_le_mul_right n (hJ 0)
  have h1 := Nat.mul_le_mul_left n (hJ 1)
  linarith

/-- The sum over the pairs of points of a block, §11.4. -/
lemma sum_pairs_le {γ : (Fin 2 → ℤ) → ℝ} {m : ℝ} {N n : ℕ} (hm : ∀ w, |γ w| ≤ m)
    (h0 : ∀ w ∉ box N, γ w = 0) (a : Fin 2 → ℤ) :
    ∑ z ∈ cube n a, ∑ z' ∈ cube n a, γ (z' - z) ≤
      n ^ 2 * ∑ w ∈ box N, γ w + (2 * N + 1) ^ 2 * (2 * N * n) * m := by
  classical
  have h1 : ∀ z, ∑ z' ∈ cube n a, γ (z' - z) =
      ∑ w ∈ box N, if z + w ∈ cube n a then γ w else 0 := fun z => by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_of_injOn (fun w => z + w) (fun _ _ _ _ h => add_left_cancel h)
      (fun w hw => (Finset.mem_filter.1 hw).2) (fun z' hz' hn => h0 _ fun hb => hn ?_)
      fun w _ => by simp
    exact ⟨z' - z, by simp [hb, hz'], by simp⟩
  have h2 : ∀ z, (∑ w ∈ box N, if z + w ∈ cube n a then γ w else 0) ≤
      ∑ w ∈ box N, γ w + ∑ w ∈ box N, if z + w ∉ cube n a then m else 0 := fun z => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have := (abs_le.1 (hm w)).1
    split_ifs <;> linarith
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have h3 : ∑ z ∈ cube n a, ∑ w ∈ box N, (if z + w ∉ cube n a then m else 0) ≤
      (2 * N + 1) ^ 2 * (2 * N * n) * m := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul (box N) _ ((2 * N * n) * m) fun w hw => ?_).trans ?_
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have := card_leave a w (n := n) hw
      gcongr
      exact_mod_cast this
    · rw [card_box, nsmul_eq_mul]
      push_cast
      exact (mul_assoc _ _ _).symm.le
  calc _ ≤ ∑ z ∈ cube n a, (∑ w ∈ box N, γ w + ∑ w ∈ box N, if z + w ∉ cube n a then m else 0) :=
        Finset.sum_le_sum fun z _ => (h1 z).trans_le (h2 z)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, card_cube, nsmul_eq_mul]
        push_cast
        exact add_le_add_right h3 _

lemma norm_latticePoint_le {N : ℕ} {w : Fin 2 → ℤ} (hw : w ∈ box N) :
    ‖latticePoint w‖ ≤ 2 * N := by
  have h : ∀ i, |(w i : ℝ)| ≤ N := fun i => by exact_mod_cast mem_box.1 hw i
  have h0 := sq_le_sq' (neg_le_of_abs_le (h 0)) (le_of_abs_le (h 0))
  have h1 := sq_le_sq' (neg_le_of_abs_le (h 1)) (le_of_abs_le (h 1))
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [latticePoint, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (N : ℝ)]

/-- (11.10), §11.4: the sum of `γ`, which vanishes off a box, by the sum of `γ'`, if
the two are close for `|w| ≤ R`. -/
lemma sum_box_le {γ γ' : (Fin 2 → ℤ) → ℝ} {R e : ℝ} {N : ℕ} (hR : 1 ≤ R) (hN : 2 * N ≤ R)
    (he : 0 ≤ e) (h0 : ∀ w ∉ box N, γ w = 0) (h : ∀ w, |γ w - γ' w| ≤ e) (hs : Summable γ') :
    ∑ w ∈ box N, γ w ≤ ∑' w, γ' w +
      ∑' w, {w | R < ‖latticePoint w‖}.indicator (fun w => |γ' w|) w + 9 * R ^ 2 * e := by
  classical
  set f := {w : Fin 2 → ℤ | R < ‖latticePoint w‖}.indicator fun w => |γ' w|
  have hf : Summable f := hs.abs.indicator _
  set D := (box ⌊R⌋₊).filter fun w => ‖latticePoint w‖ ≤ R
  have hD : ∀ w, w ∉ D → R < ‖latticePoint w‖ := fun w hw => by
    by_contra! h1
    refine hw (Finset.mem_filter.2 ⟨mem_box.2 fun i => ?_, h1⟩)
    have h2 := (FlowBonds.abs_int_le w i).trans h1
    have h3 : (((w i).natAbs : ℕ) : ℝ) ≤ R := by rwa [Nat.cast_natAbs, Int.cast_abs]
    have := Nat.le_floor h3
    rw [Int.abs_eq_natAbs]
    lia
  have hsub : box N ⊆ D := fun w hw => by
    by_contra h1
    exact absurd ((norm_latticePoint_le hw).trans hN) (not_le.2 (hD w h1))
  have hcard : (D.card : ℝ) ≤ 9 * R ^ 2 := by
    have h1 : D.card ≤ (2 * ⌊R⌋₊ + 1) ^ 2 := (Finset.card_filter_le _ _).trans (card_box _).le
    have h2 : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
    calc (D.card : ℝ) ≤ (2 * ⌊R⌋₊ + 1) ^ 2 := by exact_mod_cast h1
      _ ≤ (3 * R) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have h1 : ∑ w ∈ D, (γ' w + f w) ≤ ∑' w, (γ' w + f w) :=
    (hs.add hf).sum_le_tsum D fun w hw => by
      rw [show f w = |γ' w| from indicator_of_mem (s := {w | R < ‖latticePoint w‖}) (hD w hw) _]
      linarith [neg_abs_le (γ' w)]
  rw [hs.tsum_add hf] at h1
  calc ∑ w ∈ box N, γ w = ∑ w ∈ D, γ w :=
        Finset.sum_subset hsub fun w _ hw => h0 w hw
    _ ≤ ∑ w ∈ D, ((γ' w + f w) + e) := Finset.sum_le_sum fun w _ => by
        have h2 := (abs_le.1 (h w)).2
        have h3 : 0 ≤ f w := indicator_nonneg (fun _ _ => abs_nonneg _) _
        linarith
    _ = ∑ w ∈ D, (γ' w + f w) + D.card * e := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add h1 (by gcongr)

end PlanarDrift.LeadingLocal
