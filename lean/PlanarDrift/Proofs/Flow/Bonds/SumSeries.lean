module

public import PlanarDrift.Proofs.Flow.Bonds.BornRight

/-! The sums of the bonds over all positions, Lemma 7.5 and Lemma 7.6 (iii), (iv), §7.3:
the equations of `∑ R̄ x` and `∑ x_i R̄ x`, by summation of the equation of the mean bond. -/

public section

namespace PlanarDrift.FlowBonds

section conv

variable {ι U V X : Type*} [AddCommGroup ι] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] [CompleteSpace V]

/-- The sum of a convolution of two absolutely convergent series of operators. -/
theorem hasSum_conv {P : ι → V →L[ℝ] X} {Q : ι → U →L[ℝ] V} (hP : Summable fun i => ‖P i‖)
    (hQ : Summable fun i => ‖Q i‖) :
    HasSum (fun x => ∑' y, (P (x - y)).comp (Q y)) ((∑' x, P x).comp (∑' y, Q y)) ∧
      ∀ x, Summable fun y => (P (x - y)).comp (Q y) := by
  set f : ι × ι → U →L[ℝ] X := fun p => (P p.1).comp (Q p.2) with hf
  have hs : Summable f := Summable.of_norm_bounded
    (hP.mul_of_nonneg hQ (fun _ => norm_nonneg _) fun _ => norm_nonneg _)
    fun p => ContinuousLinearMap.opNorm_comp_le _ _
  have h1 : HasSum (fun x => (P x).comp (∑' y, Q y)) (∑' p, f p) :=
    hs.hasSum.prod_fiberwise fun x =>
      hQ.of_norm.hasSum.mapL (ContinuousLinearMap.compL ℝ U V X (P x))
  have h2 := hP.of_norm.hasSum.mapL ((ContinuousLinearMap.compL ℝ U V X).flip (∑' y, Q y))
  have h3 : ∑' p, f p = (∑' x, P x).comp (∑' y, Q y) := h1.unique h2
  let e : ι × ι ≃ ι × ι :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hs' : Summable (f ∘ e) := e.summable_iff.2 hs
  refine ⟨?_, fun x => hs'.prod_factor x⟩
  rw [← h3, ← e.tsum_eq]
  exact hs'.hasSum.prod_fiberwise fun x => (hs'.prod_factor x).hasSum

end conv

variable {ℓ : ℝ} {T : LocalSpace ℓ →L[ℝ] SourceSpace} {γ : ℝ}

/-- The sum of a bond over the positions. -/
@[expose] noncomputable def sumBond (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) :
    SourceSpace →L[ℝ] LocalSpace ℓ := ∑' x, R x

/-- The first moments of a bond. -/
@[expose] noncomputable def firstBond (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (i : Fin 2) :
    SourceSpace →L[ℝ] LocalSpace ℓ := ∑' x : Fin 2 → ℤ, (x i : ℝ) • R x

/-- A bond with one absolutely convergent moment. -/
structure IsSummableBond (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) : Prop where
  zero : Summable fun x => ‖R x‖
  one : ∀ i, Summable fun x : Fin 2 → ℤ => ‖(x i : ℝ) • R x‖

theorem isSummableBond_of_isBond {B M : ℝ} (hM : 1 ≤ M)
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
    (h : ∀ x, ‖R x‖ ≤ B * Bg.weight 0 (1 / 10) M x) : IsSummableBond R := by
  have h1 := (summable_mul_weight hM 0).mul_left B
  have hB : ∀ x, 0 ≤ B * Bg.weight 0 (1 / 10) M x := fun x => (norm_nonneg _).trans (h x)
  have e : ∀ x, B * ((1 + ‖latticePoint x‖) * Bg.weight 0 (1 / 10) M x) =
      B * Bg.weight 0 (1 / 10) M x + ‖latticePoint x‖ * (B * Bg.weight 0 (1 / 10) M x) :=
    fun x => by ring
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) h1
    rw [e]
    linarith [h x, mul_nonneg (norm_nonneg (latticePoint x)) (hB x)]
  · refine fun i => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) h1
    rw [e, norm_smul, Real.norm_eq_abs]
    linarith [hB x, mul_le_mul (abs_int_le x i) (h x) (norm_nonneg _) (norm_nonneg _)]

namespace IsSummableBond

variable {R Rm : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}

theorem hasSum (h : IsSummableBond R) (u : SourceSpace) :
    HasSum (fun x => R x u) (sumBond R u) :=
  h.zero.of_norm.hasSum.mapL (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) u)

theorem hasSum_first (h : IsSummableBond R) (i : Fin 2) (u : SourceSpace) :
    HasSum (fun x : Fin 2 → ℤ => (x i : ℝ) • R x u) (firstBond R i u) :=
  (h.one i).of_norm.hasSum.mapL (ContinuousLinearMap.apply ℝ (LocalSpace ℓ) u)

theorem summable_T (h : IsSummableBond R) : Summable fun x => ‖T.comp (R x)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => ContinuousLinearMap.opNorm_comp_le _ _) (h.zero.mul_left ‖T‖)

theorem summable_T_one (h : IsSummableBond R) (i : Fin 2) :
    Summable fun x : Fin 2 → ℤ => ‖(x i : ℝ) • T.comp (R x)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) ((h.one i).mul_left ‖T‖)
  rw [← ContinuousLinearMap.comp_smul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem tsum_T (h : IsSummableBond R) : ∑' x, T.comp (R x) = T.comp (sumBond R) :=
  (h.zero.of_norm.hasSum.mapL
    (ContinuousLinearMap.compL ℝ SourceSpace (LocalSpace ℓ) SourceSpace T)).tsum_eq

theorem tsum_T_one (h : IsSummableBond R) (i : Fin 2) :
    ∑' x : Fin 2 → ℤ, (x i : ℝ) • T.comp (R x) = T.comp (firstBond R i) := by
  have h1 := ((h.one i).of_norm.hasSum.mapL
    (ContinuousLinearMap.compL ℝ SourceSpace (LocalSpace ℓ) SourceSpace T)).tsum_eq
  simpa only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_smul, firstBond] using h1

variable (h : IsSummableBond R) (hm : IsSummableBond Rm)
  (heq : ∀ x, HasSum (fun y => γ • ((R (x - y)).comp T).comp (Rm y)) (Rm x - R x))
include h hm heq

theorem equation_eq (x : Fin 2 → ℤ) :
    Rm x = R x + γ • ∑' y, (R (x - y)).comp (T.comp (Rm y)) := by
  have h1 := ((hasSum_conv h.zero (hm.summable_T (T := T))).2 x).hasSum.const_smul γ
  exact eq_add_of_sub_eq' ((heq x).unique h1)

/-- The equation of `∑ R̄ x`. -/
theorem sum_eq (u : SourceSpace) :
    sumBond Rm u = sumBond R u + γ • sumBond R (T (sumBond Rm u)) := by
  have h1 := h.zero.of_norm.hasSum.add
    ((hasSum_conv h.zero (hm.summable_T (T := T))).1.const_smul γ)
  have h2 : sumBond Rm = sumBond R + γ • (sumBond R).comp (T.comp (sumBond Rm)) := by
    rw [← hm.tsum_T]
    refine hm.zero.of_norm.hasSum.unique (hasSum_congr' h1 fun x => ?_)
    exact equation_eq h hm heq x
  conv_lhs => rw [h2]
  rfl

/-- The equation of `∑ x_i R̄ x`. -/
theorem first_eq (i : Fin 2) (u : SourceSpace) : firstBond Rm i u = firstBond R i u +
    γ • (firstBond R i (T (sumBond Rm u)) + sumBond R (T (firstBond Rm i u))) := by
  obtain ⟨a1, a2⟩ := hasSum_conv (h.one i) (hm.summable_T (T := T))
  obtain ⟨b1, b2⟩ := hasSum_conv h.zero (hm.summable_T_one (T := T) i)
  have h1 := (h.one i).of_norm.hasSum.add ((a1.add b1).const_smul γ)
  have h2 : firstBond Rm i = firstBond R i + γ • ((firstBond R i).comp (T.comp (sumBond Rm)) +
      (sumBond R).comp (T.comp (firstBond Rm i))) := by
    rw [← hm.tsum_T, ← hm.tsum_T_one]
    refine (hm.one i).of_norm.hasSum.unique (hasSum_congr' h1 fun x => ?_)
    rw [equation_eq h hm heq x, smul_add, smul_comm _ γ, ← tsum_const_smul'',
      ← (a2 x).tsum_add (b2 x)]
    congr 2
    refine tsum_congr fun y => ?_
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ← add_smul]
    congr 1
    simp
  conv_lhs => rw [h2]
  rfl

end IsSummableBond

/-- The sums commute with the reflection. -/
theorem sumBond_reflect {s : LocalSpace ℓ →L[ℝ] LocalSpace ℓ} {ρ : SourceSpace →L[ℝ] SourceSpace}
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} (h : IsSummableBond R)
    (hR : ∀ x u, R (-x) (ρ u) = s (R x u)) (u : SourceSpace) :
    sumBond R (ρ u) = s (sumBond R u) ∧ ∀ i, firstBond R i (ρ u) = -s (firstBond R i u) := by
  constructor
  · refine ((Equiv.neg _).hasSum_iff.2 (h.hasSum (ρ u))).unique ?_
    exact hasSum_congr' ((h.hasSum u).mapL s) fun x => hR x u
  · intro i
    refine ((Equiv.neg _).hasSum_iff.2 (h.hasSum_first i (ρ u))).unique ?_
    refine hasSum_congr' ((h.hasSum_first i u).mapL s).neg fun x => ?_
    simp [hR]

end PlanarDrift.FlowBonds
