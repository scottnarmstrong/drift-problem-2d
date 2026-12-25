/- Port of IsotropicDrift/Proofs/KitMisc/Partition.lean of the repository drift-lean, Apache
License 2.0 (Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher).
Changes: namespace, imports, dimension two and the plane `PlanarDrift.Plane`; nonnegativity, the two
reflections of the statement instead of signed permutation matrices, support in the square. -/
module

public import PlanarDrift.Statements.Bg.Elementary
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Proof of `Bg.LatticePartition.Stmt` (node `b.partition`, §7.2 and §11.4 of the paper): an even
difference of two smooth steps has integer translates summing to one by telescoping; the product in
the two coordinates gives the lattice partition. -/

public section

open Set
open scoped BigOperators

namespace PlanarDrift

namespace Elementary

private noncomputable def smoothStep (x : ℝ) : ℝ :=
  (Real.smoothTransition (5 * x + 1 / 2) + 1 - Real.smoothTransition (5 * (-x) + 1 / 2)) / 2

private theorem smoothStep_smooth : ContDiff ℝ (⊤ : ℕ∞) smoothStep := by
  unfold smoothStep
  exact ((Real.smoothTransition.contDiff.comp (by fun_prop)).add contDiff_const |>.sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))).div_const 2

private theorem smoothStep_zero {x : ℝ} (hx : x ≤ -1 / 10) : smoothStep x = 0 := by
  rw [smoothStep, Real.smoothTransition.zero_of_nonpos (by linarith only [hx]),
    Real.smoothTransition.one_of_one_le (by linarith only [hx])]
  norm_num

private theorem smoothStep_one {x : ℝ} (hx : 1 / 10 ≤ x) : smoothStep x = 1 := by
  rw [smoothStep, Real.smoothTransition.one_of_one_le (by linarith only [hx]),
    Real.smoothTransition.zero_of_nonpos (by linarith only [hx])]
  norm_num

private theorem smoothStep_neg (x : ℝ) : smoothStep (-x) = 1 - smoothStep x := by
  simp only [smoothStep, neg_neg]
  ring

private theorem smoothStep_monotone : Monotone smoothStep := by
  intro x y hxy
  have h1 : Real.smoothTransition (5 * x + 1 / 2) ≤ Real.smoothTransition (5 * y + 1 / 2) :=
    Real.smoothTransition.monotone (by linarith)
  have h2 : Real.smoothTransition (5 * (-y) + 1 / 2) ≤
      Real.smoothTransition (5 * (-x) + 1 / 2) :=
    Real.smoothTransition.monotone (by linarith)
  unfold smoothStep
  linarith only [h1, h2]

private noncomputable def partitionFactor (x : ℝ) : ℝ :=
  smoothStep (x + 1 / 2) - smoothStep (x - 1 / 2)

private theorem partitionFactor_smooth : ContDiff ℝ (⊤ : ℕ∞) partitionFactor := by
  unfold partitionFactor
  exact (smoothStep_smooth.comp (by fun_prop)).sub (smoothStep_smooth.comp (by fun_prop))

private theorem partitionFactor_nonneg (x : ℝ) : 0 ≤ partitionFactor x :=
  sub_nonneg.2 (smoothStep_monotone (by linarith))

private theorem partitionFactor_even (x : ℝ) : partitionFactor (-x) = partitionFactor x := by
  have h₁ : -x + 1 / 2 = -(x - 1 / 2) := by ring
  have h₂ : -x - 1 / 2 = -(x + 1 / 2) := by ring
  rw [partitionFactor, h₁, h₂, smoothStep_neg, smoothStep_neg, partitionFactor]
  ring

private theorem partitionFactor_eq_zero {x : ℝ} (hx : 3 / 5 ≤ |x|) : partitionFactor x = 0 := by
  by_cases hn : 0 ≤ x
  · rw [abs_of_nonneg hn] at hx
    rw [partitionFactor, smoothStep_one (by linarith only [hx]),
      smoothStep_one (by linarith only [hx]), sub_self]
  · rw [abs_of_neg (lt_of_not_ge hn)] at hx
    rw [partitionFactor, smoothStep_zero (by linarith only [hx]),
      smoothStep_zero (by linarith only [hx]), sub_self]

private theorem partitionFactor_sum (x : ℝ) (N : ℕ) (hN : |x| + 2 < N) :
    ∑ k ∈ Finset.Ico (-(N : ℤ)) N, partitionFactor (x - (k : ℝ)) = 1 := by
  let f : ℤ → ℝ := fun k => smoothStep (x - (k : ℝ) + 1 / 2)
  have he (k : ℤ) : partitionFactor (x - (k : ℝ)) = f k - f (k + 1) := by
    unfold partitionFactor f
    rw [Int.cast_add, Int.cast_one]
    congr 2
    ring
  simp_rw [he, Finset.sum_Ico_int_sub]
  dsimp only [f]
  rw [Int.cast_neg, Int.cast_natCast,
    smoothStep_one (by linarith only [hN, neg_abs_le x]),
    smoothStep_zero (by linarith only [hN, le_abs_self x]), sub_zero]

private theorem partitionFactor_index (x : ℝ) (N : ℕ) (hN : |x| + 2 < N) (k : ℤ)
    (hk : partitionFactor (x - (k : ℝ)) ≠ 0) : k ∈ Finset.Ico (-(N : ℤ)) N := by
  have h := lt_of_not_ge (mt partitionFactor_eq_zero hk)
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  have h₁ : -(N : ℝ) ≤ (k : ℝ) := by linarith only [hl, hr, hN, neg_abs_le x]
  have h₂ : (k : ℝ) < (N : ℝ) := by linarith only [hl, hr, hN, le_abs_self x]
  exact Finset.mem_Ico.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private noncomputable def partitionProfile (x : Plane) : ℝ :=
  ∏ i, partitionFactor (x i)

private theorem partitionProfile_sum (x : Plane) :
    ∑ᶠ k : Fin 2 → ℤ, partitionProfile (x - latticePoint k) = 1 := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ i, |x i|) + 2)
  have hNi (i : Fin 2) : |x i| + 2 < N :=
    (add_le_add_left (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i))
      2).trans_lt hN
  let S := Finset.Ico (-(N : ℤ)) N
  have hsub : Function.support (fun k : Fin 2 → ℤ => partitionProfile (x - latticePoint k)) ⊆
      Fintype.piFinset (fun _ : Fin 2 => S) := by
    intro k hk
    refine Fintype.mem_piFinset.mpr fun i => partitionFactor_index (x i) N (hNi i) (k i) ?_
    exact fun h => hk (Finset.prod_eq_zero (Finset.mem_univ i) h)
  rw [finsum_eq_sum_of_support_subset _ hsub]
  change ∑ k ∈ Fintype.piFinset (fun _ : Fin 2 => S),
    ∏ i, partitionFactor (x i - (k i : ℝ)) = 1
  rw [← Finset.prod_univ_sum (fun _ : Fin 2 => S) (fun i (k : ℤ) => partitionFactor (x i - k))]
  simp only [S, partitionFactor_sum _ N (hNi _), Finset.prod_const_one]

private theorem partitionProfile_tsupport :
    tsupport partitionProfile ⊆ {x : Plane | ∀ i, |x i| ≤ 3 / 5} := by
  refine closure_minimal (fun x hx i => ?_) ?_
  · have hi : partitionFactor (x i) ≠ 0 :=
      fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
    exact (lt_of_not_ge (mt partitionFactor_eq_zero hi)).le
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (PiLp.continuous_apply 2 _ i).abs continuous_const

private theorem partitionProfile_isTest : IsTest (openSquare 0 2) partitionProfile := by
  refine ⟨?_, ?_, ?_⟩
  · exact contDiff_prod fun i _ =>
      partitionFactor_smooth.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 2) fun x hx => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
    have hi := partitionProfile_tsupport h
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
      Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hi 0) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hi 1) 2
    nlinarith only [h0, h1]
  · intro x hx i
    have := partitionProfile_tsupport hx i
    simp only [PiLp.zero_apply, sub_zero]
    linarith

end Elementary

theorem Bg.LatticePartition.proof : Bg.LatticePartition.Stmt := by
  refine ⟨Elementary.partitionProfile, Elementary.partitionProfile_isTest, fun x => ?_,
    Elementary.partitionProfile_sum, fun x => ?_⟩
  · exact Finset.prod_nonneg fun i _ => Elementary.partitionFactor_nonneg _
  · constructor
    · simp only [Elementary.partitionProfile, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Elementary.partitionFactor_even]
    · simp only [Elementary.partitionProfile, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact mul_comm _ _

end PlanarDrift
