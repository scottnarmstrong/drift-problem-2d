module

public import PlanarDrift.Proofs.Flow.Moment.Expand

/-! For `Flow.Moment.Stmt` (§7.6): the functional of one chain which gives the second moments,
before the sum over the first point. The sum over the first point is `secondMoment`. -/

public section

namespace PlanarDrift.FlowMoment

open FlowSeries

section functional

variable {ℓ : ℝ} (I : LocalSpace ℓ →L[ℝ] ℝ) (J : Fin 2 → LocalSpace ℓ →L[ℝ] ℝ)
  (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (s : LocalSpace ℓ) (l : Fin 2 → LocalSpace ℓ)

/-- The functional of an operator `S` at the point `-x` with the datum at `w - x`. -/
noncomputable def phi (x w : Fin 2 → ℤ) : (LocalSpace ℓ →L[ℝ] SourceSpace) →L[ℝ] ℝ :=
  (I.comp (R x)).comp (ContinuousLinearMap.apply ℝ SourceSpace
      (s + ∑ i, (2 * ((w i : ℝ) - x i)) • l i)) -
    (2 : ℝ) • ∑ i, ((J i).comp (R x)).comp (ContinuousLinearMap.apply ℝ SourceSpace (l i))

theorem phi_apply (x w : Fin 2 → ℤ) (S : LocalSpace ℓ →L[ℝ] SourceSpace) :
    phi I J R s l x w S = I (R x (S (s + ∑ i, (2 * ((w i : ℝ) - x i)) • l i))) -
      2 * ∑ i, J i (R x (S (l i))) := by
  simp only [phi, sub_apply, smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]

theorem abs_apply_le (I : LocalSpace ℓ →L[ℝ] ℝ) (x : Fin 2 → ℤ)
    (S : LocalSpace ℓ →L[ℝ] SourceSpace) (v : LocalSpace ℓ) :
    |I (R x (S v))| ≤ ‖I‖ * (‖R x‖ * (‖S‖ * ‖v‖)) :=
  (I.le_opNorm _).trans (by
    gcongr
    exact ((R x).le_opNorm _).trans (by gcongr; exact S.le_opNorm v))

theorem exists_phi_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x w : Fin 2 → ℤ)
    (S : LocalSpace ℓ →L[ℝ] SourceSpace), |phi I J R s l x w S| ≤
      C * (‖R x‖ * (1 + ‖latticePoint x‖) * ((1 + ‖latticePoint w‖) * ‖S‖)) := by
  refine ⟨‖I‖ * (‖s‖ + 2 * ‖l 0‖ + 2 * ‖l 1‖) + 2 * (‖J 0‖ * ‖l 0‖ + ‖J 1‖ * ‖l 1‖),
    by positivity, fun x w S => ?_⟩
  set a := ‖latticePoint x‖ with ha
  set c := ‖latticePoint w‖ with hc
  have ha0 : 0 ≤ a := norm_nonneg _
  have hc0 : 0 ≤ c := norm_nonneg _
  have hp : 1 ≤ (1 + a) * (1 + c) := by nlinarith [mul_nonneg ha0 hc0]
  have h1 (i : Fin 2) : ‖(2 * ((w i : ℝ) - x i)) • l i‖ ≤ 2 * ‖l i‖ * ((1 + a) * (1 + c)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    have h2 := FlowDiff.abs_int_le' x i
    have h3 := FlowDiff.abs_int_le' w i
    have h4 : |(w i : ℝ) - x i| ≤ (1 + a) * (1 + c) := by
      refine (abs_sub _ _).trans ?_
      nlinarith [mul_nonneg ha0 hc0]
    calc _ ≤ 2 * ((1 + a) * (1 + c)) * ‖l i‖ := by gcongr
      _ = _ := by ring
  have h2 : ‖s + ∑ i, (2 * ((w i : ℝ) - x i)) • l i‖ ≤
      (‖s‖ + 2 * ‖l 0‖ + 2 * ‖l 1‖) * ((1 + a) * (1 + c)) := by
    rw [Fin.sum_univ_two]
    have h3 := norm_add₃_le (a := s) (b := (2 * ((w 0 : ℝ) - x 0)) • l 0)
      (c := (2 * ((w 1 : ℝ) - x 1)) • l 1)
    rw [← add_assoc]
    have := le_mul_of_one_le_right (norm_nonneg s) hp
    linarith [h1 0, h1 1]
  have h3 := (abs_apply_le R I x S (s + ∑ i, (2 * ((w i : ℝ) - x i)) • l i)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
      (norm_nonneg S)) (norm_nonneg (R x))) (norm_nonneg I))
  have h4 (i : Fin 2) : |J i (R x (S (l i)))| ≤
      ‖J i‖ * (‖R x‖ * (‖S‖ * ‖l i‖)) * ((1 + a) * (1 + c)) :=
    (abs_apply_le R (J i) x S (l i)).trans (le_mul_of_one_le_right (by positivity) hp)
  rw [phi_apply, Fin.sum_univ_two (f := fun i => J i (R x (S (l i))))]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]
  have h5 := (abs_add_le (J 0 (R x (S (l 0)))) (J 1 (R x (S (l 1))))).trans
    (add_le_add (h4 0) (h4 1))
  calc _ ≤ _ := add_le_add h3 (mul_le_mul_of_nonneg_left h5 zero_le_two)
    _ = _ := by ring

variable {I J R}

/-- §7.6: the sum over the first point gives the functionals `Ψ` and `Ψ_i`. -/
theorem hasSum_phi (hI : ∀ v, I v = v.mean) (hJ : ∀ i v, J i v = v.moment i) {K : ℝ} (hK : K ≠ 0)
    (hR : Summable fun x => ‖R x‖ * (1 + ‖latticePoint x‖)) (w : Fin 2 → ℤ)
    (S : LocalSpace ℓ →L[ℝ] SourceSpace) :
    HasSum (fun x => phi I J R s l x w S)
      (K ^ 2 * (meanFunctional K R (S (s + ∑ i, (2 * (w i : ℝ)) • l i)) -
        2 * ∑ i, momentFunctional K R i (S (l i)))) := by
  have h0 (H : LocalSpace ℓ →L[ℝ] ℝ) (u : SourceSpace) : Summable fun x => H (R x u) := by
    refine .of_norm_bounded (hR.mul_left (‖H‖ * ‖u‖)) fun x => ?_
    calc _ ≤ ‖H‖ * (‖R x‖ * ‖u‖) :=
          (H.le_opNorm _).trans (by gcongr; exact (R x).le_opNorm u)
      _ ≤ ‖H‖ * (‖R x‖ * (1 + ‖latticePoint x‖) * ‖u‖) := by
          gcongr
          exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg (latticePoint x)])
      _ = _ := by ring
  have h1 (i : Fin 2) (u : SourceSpace) : Summable fun x : Fin 2 → ℤ => (x i : ℝ) * I (R x u) := by
    refine .of_norm_bounded (hR.mul_left (‖I‖ * ‖u‖)) fun x => ?_
    rw [norm_mul, Real.norm_eq_abs]
    calc _ ≤ (1 + ‖latticePoint x‖) * (‖I‖ * (‖R x‖ * ‖u‖)) := by
          gcongr
          · linarith [FlowDiff.abs_int_le' x i]
          · exact (I.le_opNorm _).trans (by gcongr; exact (R x).le_opNorm u)
      _ = _ := by ring
  set u := S (s + ∑ i, (2 * (w i : ℝ)) • l i) with hu
  have h2 := (h0 I u).hasSum.sub ((hasSum_sum (s := Finset.univ) fun i _ =>
    ((h1 i (S (l i))).add (h0 (J i) (S (l i)))).hasSum).mul_left 2)
  have hK2 : K ^ 2 ≠ 0 := pow_ne_zero 2 hK
  convert h2 using 1
  · funext x
    have e : s + ∑ i, (2 * ((w i : ℝ) - x i)) • l i =
        (s + ∑ i, (2 * (w i : ℝ)) • l i) - ∑ i, (2 * (x i : ℝ)) • l i := by
      simp only [Fin.sum_univ_two]
      module
    have e' : S (s + ∑ i, (2 * ((w i : ℝ) - x i)) • l i) =
        u - ((2 * (x 0 : ℝ)) • S (l 0) + (2 * (x 1 : ℝ)) • S (l 1)) := by
      rw [e, map_sub, ← hu, Fin.sum_univ_two, map_add, map_smul, map_smul]
    rw [phi_apply, e']
    simp only [map_sub, map_add, map_smul, Fin.sum_univ_two, smul_eq_mul]
    ring
  · simp only [meanFunctional, momentFunctional, hI, hJ, ← Finset.mul_sum]
    field_simp

end functional

/-! ### The corrected polynomials -/

section hat

variable {ℓ : ℕ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {T : LocalSpace ℓ →L[ℝ] SourceSpace} {K : ℝ}

/-- The datum of `|x|²` at `z`, up to a constant. -/
@[expose] noncomputable def sqAt (ℓ : ℕ) (z : Fin 2 → ℤ) : LocalSpace ℓ :=
  LocalSpace.sq ℓ + ∑ i, (2 * (z i : ℝ)) • LocalSpace.coord ℓ i

/-- The datum of the corrected function `|x|² + γ 𝖱̄ 𝖣̄ |x|²` at `z`, up to a constant. -/
@[expose] noncomputable def sqHatAt (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) (z : Fin 2 → ℤ) : LocalSpace ℓ :=
  squareHat K R T + ∑ i, (2 * (z i : ℝ)) • linearHat K R T i

theorem linearHat_eq (i : Fin 2) (z : Fin 2 → ℤ) : linearHat K R T i = LocalSpace.coord ℓ i +
    (1 - (K ^ 2)⁻¹) • ∑' z', R (z - z') (T (LocalSpace.coord ℓ i)) := by
  rw [linearHat, ← (Equiv.addRight z).tsum_eq fun z' => R (z - z') (T (LocalSpace.coord ℓ i))]
  simp

theorem sqHatAt_eq (h0 : ∀ i, Summable fun w => R (-w) (T (LocalSpace.coord ℓ i)))
    (h1 : Summable fun w => R (-w) (T (sqAt ℓ w))) (z : Fin 2 → ℤ) :
    sqHatAt K R T z = sqAt ℓ z + (1 - (K ^ 2)⁻¹) • ∑' z', R (z - z') (T (sqAt ℓ z')) := by
  have h2 : HasSum (fun w => R (z - (w + z)) (T (sqAt ℓ (w + z))))
      (∑' w, R (-w) (T (sqAt ℓ w)) +
        ∑ i, (2 * (z i : ℝ)) • ∑' w, R (-w) (T (LocalSpace.coord ℓ i))) := by
    refine (h1.hasSum.add (hasSum_sum (s := Finset.univ) fun i _ =>
      (h0 i).hasSum.const_smul (2 * (z i : ℝ)))).congr_fun fun w => ?_
    have e : sqAt ℓ (w + z) = sqAt ℓ w + ∑ i, (2 * (z i : ℝ)) • LocalSpace.coord ℓ i := by
      simp only [sqAt, Fin.sum_univ_two, Pi.add_apply, Int.cast_add]
      module
    rw [e]
    simp
  rw [← (Equiv.addRight z).tsum_eq]
  simp only [Equiv.coe_addRight]
  rw [h2.tsum_eq]
  simp only [sqHatAt, squareHat, linearHat, sqAt, Fin.sum_univ_two]
  module

theorem norm_sqAt_le' {ℓ : ℝ} (s : LocalSpace ℓ) (l : Fin 2 → LocalSpace ℓ) (z : Fin 2 → ℤ) :
    ‖s + ∑ i, (2 * (z i : ℝ)) • l i‖ ≤
      (‖s‖ + 2 * ‖l 0‖ + 2 * ‖l 1‖) * (1 + ‖latticePoint z‖) := by
  have h (i : Fin 2) : ‖(2 * (z i : ℝ)) • l i‖ ≤ 2 * ‖l i‖ * ‖latticePoint z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    have := FlowDiff.abs_int_le' z i
    calc _ ≤ 2 * ‖latticePoint z‖ * ‖l i‖ := by gcongr
      _ = _ := by ring
  rw [Fin.sum_univ_two, ← add_assoc]
  have h3 := norm_add₃_le (a := s) (b := (2 * (z 0 : ℝ)) • l 0) (c := (2 * (z 1 : ℝ)) • l 1)
  have h4 := mul_nonneg (norm_nonneg s) (norm_nonneg (latticePoint z))
  nlinarith [h 0, h 1, norm_nonneg (l 0), norm_nonneg (l 1)]

end hat

end PlanarDrift.FlowMoment
