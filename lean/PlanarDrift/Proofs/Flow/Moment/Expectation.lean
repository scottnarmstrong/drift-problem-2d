module

public import PlanarDrift.Proofs.Flow.Moment.Moments
public import PlanarDrift.Proofs.Flow.Diffusivity.Level
import PlanarDrift.Proofs.Flow.Bonds.Weights

/-! For `Flow.Moment.Stmt` (§7.6): the expectation of the terms of the series. By
stationarity the sum over the first point of a chain gives the functional `secondMoment` of the
chain with the first point `0`; all sums converge absolutely, uniformly in the drift. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift.FlowMoment

open FlowSeries FlowDiff

/-- `secondMoment` for any polynomials `s` and `l i` in place of the corrected ones. -/
@[expose] noncomputable def second {ℓ : ℝ} (K : ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (s : LocalSpace ℓ) (l : Fin 2 → LocalSpace ℓ) (S : LocalSpace ℓ →L[ℝ] SourceSpace)
    (w : Fin 2 → ℤ) : ℝ :=
  meanFunctional K R (S (s + ∑ i, (2 * (w i : ℝ)) • l i)) -
    2 * ∑ i, momentFunctional K R i (S (l i))

theorem second_eq {ℓ : ℕ} (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (T S : LocalSpace ℓ →L[ℝ] SourceSpace) (w : Fin 2 → ℤ) :
    second K R (squareHat K R T) (linearHat K R T) S w = secondMoment K R T S w := by
  rw [second, secondMoment]

/-- A term of the series, with the functionals in the definition of `ã`. -/
@[expose] noncomputable def val {ℓ : ℝ} (γ : ℝ) (I : LocalSpace ℓ →L[ℝ] ℝ)
    (J : Fin 2 → LocalSpace ℓ →L[ℝ] ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (s : LocalSpace ℓ)
    (l : Fin 2 → LocalSpace ℓ) (E : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace) (m : ℕ) : ℝ :=
  I (seriesTerm γ R E (fun z => E z (s + ∑ i, (2 * (z i : ℝ)) • l i)) m 0) -
    2 * ∑ i, J i (seriesTerm γ R E (fun z => E z (l i)) m 0)

section one

variable {ℓ : ℝ} {I : LocalSpace ℓ →L[ℝ] ℝ} {J : Fin 2 → LocalSpace ℓ →L[ℝ] ℝ}
  {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {E : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace} {s : LocalSpace ℓ} {l : Fin 2 → LocalSpace ℓ}
  {γ B A M C₀ : ℝ}

/-- The sources given by data of linear growth. -/
theorem admissible_apply (h : Small γ B A M C₀ R E) {T : LocalSpace ℓ →L[ℝ] SourceSpace} {N : ℝ}
    (hT : ‖T‖ ≤ N) {X : (Fin 2 → ℤ) → LocalSpace ℓ} {c : ℝ}
    (hX : ∀ z, ‖X z‖ ≤ c * (1 + ‖latticePoint z‖)) : Admissible M fun z => ‖T (X z)‖ :=
  (admissible_growth h.conv h.one_le zero_le_one).of_le (fun _ => norm_nonneg _) (c := N * c)
    fun z => ((T.le_of_opNorm_le hT _).trans (mul_le_mul_of_nonneg_left (hX z)
      ((norm_nonneg T).trans hT))).trans_eq (by ring)

theorem norm_term_le (h : Small γ B A M C₀ R E) {X : (Fin 2 → ℤ) → LocalSpace ℓ} {c : ℝ}
    (hc : 0 ≤ c) (hX : ∀ z, ‖X z‖ ≤ c * (1 + ‖latticePoint z‖)) :
    Admissible M (fun z => ‖E z (X z)‖) ∧ ∀ m z, ‖seriesTerm γ R E (fun z => E z (X z)) m z‖ ≤
      B * (B * A * (C₀ * M)) ^ m * wsum 0 M (fun z => A * c * (1 + ‖latticePoint z‖)) z := by
  have hg := admissible_growth h.conv h.one_le (mul_nonneg h.A_nonneg hc)
  have h1 : ∀ z, ‖E z (X z)‖ ≤ A * c * (1 + ‖latticePoint z‖) := fun z =>
    (((E z).le_of_opNorm_le (h.op z).1 _).trans (mul_le_mul_of_nonneg_left (hX z)
      h.A_nonneg)).trans_eq (by ring)
  have h2 : Admissible M fun z => ‖E z (X z)‖ :=
    hg.of_le (fun _ => norm_nonneg _) (c := 1) fun z => by rw [one_mul]; exact h1 z
  refine ⟨h2, fun m z => (h.term_bounds h2 m z).1.trans (mul_le_mul_of_nonneg_left
    (wsum_mono h2 hg h.M_pos h1 0 z) (mul_nonneg h.B_nonneg (pow_nonneg h.q_nonneg m)))⟩

/-- The terms decay geometrically, with a constant which does not depend on the operators. -/
theorem exists_val_bound (I : LocalSpace ℓ →L[ℝ] ℝ) (J : Fin 2 → LocalSpace ℓ →L[ℝ] ℝ)
    (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (s : LocalSpace ℓ)
    (l : Fin 2 → LocalSpace ℓ) (γ B A M C₀ : ℝ) : ∃ N : ℝ, ∀ E, Small γ B A M C₀ R E → ∀ m,
      |val γ I J R s l E m| ≤ N * (B * A * (C₀ * M)) ^ m := by
  set W : ℝ → ℝ := fun c => wsum 0 M (fun z => A * c * (1 + ‖latticePoint z‖)) 0 with hW
  refine ⟨‖I‖ * (B * W (‖s‖ + 2 * ‖l 0‖ + 2 * ‖l 1‖)) +
    2 * (‖J 0‖ * (B * W ‖l 0‖) + ‖J 1‖ * (B * W ‖l 1‖)), fun E h m => ?_⟩
  have h1 := (norm_term_le h (by positivity) (norm_sqAt_le' s l)).2 m 0
  have h2 (i : Fin 2) := (norm_term_le h (X := fun _ => l i) (norm_nonneg (l i))
    fun z => le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg (latticePoint z)])).2
      m 0
  have h3 := (I.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg I))
  have h4 (i : Fin 2) := ((J i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (h2 i)
    (norm_nonneg (J i)))
  rw [Real.norm_eq_abs] at h3
  simp only [Real.norm_eq_abs] at h4
  rw [val, Fin.sum_univ_two (f := fun i => J i _)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]
  refine (add_le_add h3 (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (h4 0) (h4 1))) zero_le_two)).trans_eq ?_
  simp only [hW]
  ring

/-- A term as the sum over the first point `x` and the other points `p`. -/
theorem val_eq (h : Small γ B A M C₀ R E) (hW : ChainSum M) (m : ℕ) : val γ I J R s l E m =
    γ ^ m * ∑' q : (Fin 2 → ℤ) × (Fin m → Fin 2 → ℤ), phi I J R s l (-q.1)
      ((Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))
      (chainAt (fun _ => E) (fun _ => R) (shiftE m q)) := by
  obtain ⟨a1, a2⟩ := seriesTerm_eq_chains h hW (norm_sqAt_le' s l) m 0
  have b := fun i : Fin 2 => seriesTerm_eq_chains h hW (Y := fun _ => l i) (c := ‖l i‖)
    (fun z => le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg (latticePoint z)]))
    m 0
  have h1 := (a1.hasSum.mapL I).sub ((hasSum_sum (s := Finset.univ) fun i _ =>
    (b i).1.hasSum.mapL (J i)).mul_left 2)
  have h2 := (shiftE m).hasSum_iff.2 h1
  rw [val, a2]
  simp only [(b _).2, map_smul, smul_eq_mul, ← Finset.mul_sum]
  rw [mul_left_comm, ← mul_sub, ← h2.tsum_eq]
  congr 1
  refine tsum_congr fun q => ?_
  have e (i : Fin 2) : ((shiftE m q (Fin.last m) i : ℤ) : ℝ) =
      (((Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m) i : ℤ) : ℝ) -
        ((-q.1) i : ℤ) := by
    rw [shiftE_apply]
    simp
  simp only [Function.comp_apply, phi_apply, shiftE_zero, zero_sub, e]

/-- The functionals `Ψ` and `Ψ_i` are bounded. -/
theorem exists_functionals (hI : ∀ v, I v = v.mean) (hJ : ∀ i v, J i v = v.moment i) (K : ℝ)
    (hR : Summable fun x => ‖R x‖ * (1 + ‖latticePoint x‖)) :
    (∃ Ψ : SourceSpace →L[ℝ] ℝ, ∀ u, Ψ u = meanFunctional K R u) ∧
    ∀ i, ∃ Ψ : SourceSpace →L[ℝ] ℝ, ∀ u, Ψ u = momentFunctional K R i u := by
  have h0 (H : LocalSpace ℓ →L[ℝ] ℝ) : Summable fun x => H.comp (R x) := by
    refine .of_norm_bounded (hR.mul_left ‖H‖) fun x => (H.opNorm_comp_le _).trans ?_
    gcongr
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg (latticePoint x)])
  have h1 (i : Fin 2) : Summable fun x : Fin 2 → ℤ => (x i : ℝ) • I.comp (R x) := by
    refine .of_norm_bounded (hR.mul_left ‖I‖) fun x => ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (1 + ‖latticePoint x‖) * (‖I‖ * ‖R x‖) := by
          gcongr
          · linarith [FlowDiff.abs_int_le' x i]
          · exact I.opNorm_comp_le _
      _ = _ := by ring
  refine ⟨⟨(K ^ 2)⁻¹ • ∑' x, I.comp (R x), fun u => ?_⟩, fun i =>
    ⟨(K ^ 2)⁻¹ • ∑' x : Fin 2 → ℤ, ((x i : ℝ) • I.comp (R x) + (J i).comp (R x)), fun u => ?_⟩⟩
  · rw [smul_apply, meanFunctional, smul_eq_mul, tsum_apply_clm (h0 I)]
    simp [hI]
  · rw [smul_apply, momentFunctional, smul_eq_mul, tsum_apply_clm ((h1 i).add (h0 (J i)))]
    simp [hI, hJ]

/-- `second` is a bounded functional of the operator. -/
theorem exists_second (hI : ∀ v, I v = v.mean) (hJ : ∀ i v, J i v = v.moment i) (K : ℝ)
    (hR : Summable fun x => ‖R x‖ * (1 + ‖latticePoint x‖)) (w : Fin 2 → ℤ) :
    ∃ Φ : (LocalSpace ℓ →L[ℝ] SourceSpace) →L[ℝ] ℝ, ∀ S, Φ S = second K R s l S w := by
  obtain ⟨⟨Ψ, hΨ⟩, h⟩ := exists_functionals hI hJ K hR
  choose Ψi hΨi using h
  refine ⟨Ψ.comp (ContinuousLinearMap.apply ℝ SourceSpace
      (s + ∑ i, (2 * (w i : ℝ)) • l i)) -
    (2 : ℝ) • ∑ i, (Ψi i).comp (ContinuousLinearMap.apply ℝ SourceSpace (l i)), fun S => ?_⟩
  simp only [second, sub_apply, smul_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hΨ, hΨi, smul_eq_mul]

end one

section law

variable {μ : Measure Drift} [IsProbabilityMeasure μ] {ℓ : ℕ} {A : ℝ} {D : Drift → Oper ℓ}
  {I : LocalSpace ℓ →L[ℝ] ℝ} {J : Fin 2 → LocalSpace ℓ →L[ℝ] ℝ}
  {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {s : LocalSpace ℓ} {l : Fin 2 → LocalSpace ℓ}
  {γ K B M C₀ : ℝ}

/-- The expectation of one term. -/
theorem integral_val (hc : Cor μ ℓ A D)
    (hS : ∀ b, Small γ B (2 * A) M C₀ R (centredAt μ D b)) (hW : ChainSum M)
    (hI : ∀ v, I v = v.mean) (hJ : ∀ i v, J i v = v.moment i) (hK : K ≠ 0) (m : ℕ) :
    StronglyMeasurable (fun b => val γ I J R s l (centredAt μ D b) m) ∧
    HasSum (fun p : Fin m → Fin 2 → ℤ => ∫ b, second K R s l
        (chainAt (fun _ => centredAt μ D b) (fun _ => R) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) ∂μ)
      ((K ^ 2)⁻¹ * ∫ b, ∑' q : (Fin 2 → ℤ) × (Fin m → Fin 2 → ℤ), phi I J R s l (-q.1)
        ((Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))
        (chainAt (fun _ => centredAt μ D b) (fun _ => R) (shiftE m q)) ∂μ) := by
  obtain ⟨h⟩ : Nonempty (Small γ B (2 * A) M C₀ R (centredAt μ D 0)) := ⟨hS 0⟩
  have hA := h.A_nonneg
  have hB := h.B_nonneg
  have hR0 := summable_growth h.bond hB h.conv h.one_le 0
  have hR : Summable fun x => ‖R x‖ * (1 + ‖latticePoint x‖) := by
    rw [← (Equiv.neg (Fin 2 → ℤ)).summable_iff]
    refine hR0.congr fun x => ?_
    simp [FlowBonds.latticePoint_neg]
  obtain ⟨C, hC, hphi⟩ := exists_phi_bound I J R s l
  set G : (Fin 2 → ℤ) × (Fin m → Fin 2 → ℤ) → Drift → ℝ := fun q b => phi I J R s l (-q.1)
    ((Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))
    (chainAt (fun _ => centredAt μ D b) (fun _ => R) (shiftE m q)) with hG
  have hn (b : Drift) (z : Fin (m + 1) → Fin 2 → ℤ) :
      ‖chainAt (fun _ => centredAt μ D b) (fun _ => R) z‖ ≤
        (2 * A) ^ (m + 1) * B ^ m * bondProd (Bg.weight 1 (1 / 10) M) z :=
    norm_chainAt_le h.bond hB hA (hc.bound b) z
  have hint (z : Fin (m + 1) → Fin 2 → ℤ) :
      Integrable (fun b => chainAt (fun _ => centredAt μ D b) (fun _ => R) z) μ :=
    .of_bound (hc.measurable_chainAt _ z).aestronglyMeasurable _ (.of_forall fun b => hn b z)
  have hGm (q) : StronglyMeasurable (G q) :=
    (phi I J R s l _ _).continuous.comp_stronglyMeasurable (hc.measurable_chainAt _ _)
  set a : (Fin 2 → ℤ) × (Fin m → Fin 2 → ℤ) → ℝ := fun q => C * ((2 * A) ^ (m + 1) * B ^ m) *
    (‖R (0 - q.1)‖ * (1 + ‖latticePoint q.1‖) *
      ((1 + ‖latticePoint ((Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))‖) *
        bondProd (Bg.weight 1 (1 / 10) M) (Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ))) with ha
  have has : Summable a := (summable_shift h.bond hB h.conv h.one_le hW m 0).mul_left _
  have hGa (q) (b : Drift) : ‖G q b‖ ≤ a q := by
    refine (hphi _ _ _).trans ?_
    have h1 := hn b (shiftE m q)
    rw [bondProd_shiftE] at h1
    rw [FlowBonds.latticePoint_neg, norm_neg, ← zero_sub]
    calc _ ≤ C * (‖R (0 - q.1)‖ * (1 + ‖latticePoint q.1‖) *
          ((1 + ‖latticePoint ((Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m))‖) *
            ((2 * A) ^ (m + 1) * B ^ m * bondProd (Bg.weight 1 (1 / 10) M)
              (Fin.cons 0 q.2 : Fin (m + 1) → Fin 2 → ℤ)))) := by gcongr
      _ = _ := by simp only [ha]; ring
  have hGi (q) : Integrable (G q) μ :=
    .of_bound (hGm q).aestronglyMeasurable (a q) (.of_forall (hGa q))
  have hsum := hasSum_integral_of_summable_integral_norm hGi
    (has.of_nonneg_of_le (fun q => integral_nonneg fun _ => norm_nonneg _) fun q => by
      refine (integral_mono (hGi q).norm (integrable_const (a q)) (hGa q)).trans_eq ?_
      simp)
  constructor
  · have h1 : StronglyMeasurable fun b => ∑' q, G q b :=
      stronglyMeasurable_tsum hGm fun b => .of_norm_bounded has fun q => hGa q b
    have h2 : (fun b => val γ I J R s l (centredAt μ D b) m) = fun b => γ ^ m * ∑' q, G q b :=
      funext fun b => val_eq (hS b) hW m
    rw [h2]
    exact h1.const_mul _
  · have h1 := ((Equiv.prodComm _ _).hasSum_iff.2 hsum).prod_fiberwise
      (g := fun p => K ^ 2 * ∫ b, second K R s l (chainAt (fun _ => centredAt μ D b) (fun _ => R)
        (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) ∂μ) fun p => ?_
    · refine (h1.mul_left (K ^ 2)⁻¹).congr_fun fun p => ?_
      rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hK)]
    · set w := (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m) with hw
      obtain ⟨Φ, hΦ⟩ := exists_second (s := s) (l := l) hI hJ K hR w
      have e1 : K ^ 2 * ∫ b, second K R s l (chainAt (fun _ => centredAt μ D b) (fun _ => R)
          (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)) w ∂μ = K ^ 2 * second K R s l
          (∫ b, chainAt (fun _ => centredAt μ D b) (fun _ => R)
            (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) ∂μ) w := by
        rw [← hΦ, ← Φ.integral_comp_comm (hint _)]
        simp only [hΦ]
      rw [e1]
      refine ((Equiv.neg (Fin 2 → ℤ)).hasSum_iff.2
        (hasSum_phi s l hI hJ hK hR w _)).congr_fun fun x => ?_
      change ∫ b, G (x, p) b ∂μ = _
      rw [← hc.integral_shift _ _ x]
      exact ((phi I J R s l (-x) w).integral_comp_comm (hint (shiftE m (x, p)))).trans
        (by rw [shiftE_apply]; rfl)

/-- The sum of the expectations of all terms. -/
theorem hasSum_val (hc : Cor μ ℓ A D)
    (hS : ∀ b, Small γ B (2 * A) M C₀ R (centredAt μ D b)) (hW : ChainSum M)
    (hI : ∀ v, I v = v.mean) (hJ : ∀ i v, J i v = v.moment i) (hK : K ≠ 0) :
    HasSum (fun m => γ ^ m * ∑' p : Fin m → Fin 2 → ℤ, ∫ b, second K R s l
        (chainAt (fun _ => centredAt μ D b) (fun _ => R) (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ))
        ((Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ) (Fin.last m)) ∂μ)
      ((K ^ 2)⁻¹ * ∫ b, ∑' m, val γ I J R s l (centredAt μ D b) m ∂μ) ∧
    Integrable (fun b => ∑' m, val γ I J R s l (centredAt μ D b) m) μ := by
  obtain ⟨N, hN⟩ := exists_val_bound I J R s l γ B (2 * A) M C₀
  have hs := ((hS 0).summable_geom).mul_left N
  have hm (m) := (integral_val (s := s) (l := l) hc hS hW hI hJ hK m)
  have hi (m : ℕ) : Integrable (fun b => val γ I J R s l (centredAt μ D b) m) μ :=
    .of_bound (hm m).1.aestronglyMeasurable _ (.of_forall fun b => hN _ (hS b) m)
  have h1 := hasSum_integral_of_summable_integral_norm hi
    (hs.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) fun m => by
      refine (integral_mono (hi m).norm (integrable_const _) fun b => hN _ (hS b) m).trans_eq ?_
      simp)
  refine ⟨(h1.mul_left (K ^ 2)⁻¹).congr_fun fun m => ?_, ?_⟩
  · rw [(hm m).2.tsum_eq]
    simp only [val_eq (hS _) hW]
    rw [integral_const_mul]
    ring
  · refine .of_bound (stronglyMeasurable_tsum (fun m => (hm m).1) fun b =>
      .of_norm_bounded hs fun m => hN _ (hS b) m).aestronglyMeasurable _ (.of_forall fun b =>
        tsum_of_norm_bounded hs.hasSum fun m => hN _ (hS b) m)

end law

end PlanarDrift.FlowMoment
