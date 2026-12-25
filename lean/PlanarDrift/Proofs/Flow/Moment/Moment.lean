module

public import PlanarDrift.Proofs.Flow.Moment.Expectation
public import PlanarDrift.Proofs.Flow.Diffusivity.Terms
public import PlanarDrift.Proofs.Flow.Series.SeriesMean
public import PlanarDrift.Proofs.Flow.Bonds.FreeBond
public import PlanarDrift.Proofs.Flow.Space.Maps
public import PlanarDrift.Proofs.Flow.Space.MeanCorrection
public import PlanarDrift.Proofs.Flow.Clusters.Isolated
public import PlanarDrift.Proofs.Flow.Clusters.Sums

/-! `Flow.Moment.Stmt` (`u.s7.moment`, §7.6): `4(ã - σ)` is the contribution of the mean
correction and the sum over the chains with at least two corrections.

The fields in the definition of `ã` are series around the mean resolvent (`Flow.SeriesMean`), with
the sources `(𝖣'_z + T) X_z`, `X_z = x_i` or `|x|² + 2 z·x`. The part `T X_z` gives the first term
and changes `X` to the corrected polynomials (`seriesSum_resum`); the other terms are sums over
chains, whose expectations are `hasSum_val`. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift

namespace FlowMoment

open FlowSeries FlowDiff

variable {ℓ : ℕ} {I : LocalSpace ℓ →L[ℝ] ℝ} {J : Fin 2 → LocalSpace ℓ →L[ℝ] ℝ}
  {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {E : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace} {T : LocalSpace ℓ →L[ℝ] SourceSpace}
  {K B A M C₀ : ℝ}

/-- The first term, with the mean correction. -/
theorem first_eq (h : Small (1 - (K ^ 2)⁻¹) B A M C₀ R E) (hI : ∀ v, I v = v.mean)
    (hJ : ∀ i v, J i v = v.moment i) (hK : K ≠ 0) :
    I (∑' z', R (0 - z') (T (sqAt ℓ z'))) -
        2 * ∑ i, J i (∑' z', R (0 - z') (T (LocalSpace.coord ℓ i))) =
      K ^ 2 * second K R (LocalSpace.sq ℓ) (LocalSpace.coord ℓ) T 0 := by
  have hR : Summable fun x => ‖R x‖ * (1 + ‖latticePoint x‖) := by
    rw [← (Equiv.neg (Fin 2 → ℤ)).summable_iff]
    refine (summable_growth h.bond h.B_nonneg h.conv h.one_le 0).congr fun x => ?_
    simp [FlowBonds.latticePoint_neg]
  have a1 := (h.source (admissible_apply h (T := T) le_rfl
    (norm_sqAt_le' (LocalSpace.sq ℓ) (LocalSpace.coord ℓ))) (fun _ => le_rfl) 0).1
  have a2 := fun i : Fin 2 => (h.source (admissible_apply h (T := T) le_rfl
    (X := fun _ => LocalSpace.coord ℓ i) (c := ‖LocalSpace.coord ℓ i‖) fun z =>
      le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg (latticePoint z)]))
    (fun _ => le_rfl) 0).1
  have h1 := (a1.hasSum.mapL I).sub ((hasSum_sum (s := Finset.univ) fun i _ =>
    (a2 i).hasSum.mapL (J i)).mul_left 2)
  have h2 := (Equiv.neg (Fin 2 → ℤ)).hasSum_iff.2
    (hasSum_phi (LocalSpace.sq ℓ) (LocalSpace.coord ℓ) hI hJ hK hR 0 T)
  refine h1.unique (h2.congr_fun fun x => ?_)
  simp [phi_apply]
  ring

/-- The functionals of the two series, for one realization. -/
theorem fields_eq (h : Small (1 - (K ^ 2)⁻¹) B A M C₀ R E) (hI : ∀ v, I v = v.mean)
    (hJ : ∀ i v, J i v = v.moment i) (hK : K ≠ 0) :
    I (seriesSum (1 - (K ^ 2)⁻¹) R E (fun z => E z (sqAt ℓ z) + T (sqAt ℓ z)) 0) -
        2 * ∑ i, J i (seriesSum (1 - (K ^ 2)⁻¹) R E
          (fun z => E z (LocalSpace.coord ℓ i) + T (LocalSpace.coord ℓ i)) 0) =
      K ^ 2 * second K R (LocalSpace.sq ℓ) (LocalSpace.coord ℓ) T 0 +
        ∑' m, val (1 - (K ^ 2)⁻¹) I J R (squareHat K R T) (linearHat K R T) E m := by
  have c1 (v : LocalSpace ℓ) (z : Fin 2 → ℤ) : ‖v‖ ≤ ‖v‖ * (1 + ‖latticePoint z‖) :=
    le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg (latticePoint z)])
  have p1 := norm_sqAt_le' (LocalSpace.sq ℓ) (LocalSpace.coord ℓ)
  have p2 := norm_sqAt_le' (squareHat K R T) (linearHat K R T)
  have t1 := admissible_apply h (T := T) le_rfl p1
  have t2 := fun i : Fin 2 => admissible_apply h (T := T) le_rfl (c1 (LocalSpace.coord ℓ i))
  have d1 := (norm_term_le h (by positivity) p1).1
  have d2 := fun i : Fin 2 => (norm_term_le h (norm_nonneg _) (c1 (LocalSpace.coord ℓ i))).1
  have e1 := (norm_term_le h (by positivity) p2).1
  have e2 := fun i : Fin 2 => (norm_term_le h (norm_nonneg _) (c1 (linearHat K R T i))).1
  have add {u v : (Fin 2 → ℤ) → SourceSpace} (hu : Admissible M fun z => ‖u z‖)
      (hv : Admissible M fun z => ‖v z‖) : Admissible M fun z => ‖u z + v z‖ :=
    (hu.add hv).of_le (fun _ => norm_nonneg _) (c := 1) fun z => by
      rw [one_mul]; exact norm_add_le _ _
  have s1 := (h.source t1 (fun _ => le_rfl) 0).1
  have s2 := fun i => (h.source (t2 i) (fun _ => le_rfl) 0).1
  simp only [zero_sub] at s1 s2
  have r1 := seriesSum_resum h (add d1 t1) t1 e1 (sqHatAt_eq s2 s1) 0
  have r2 := fun i => seriesSum_resum h (add (d2 i) (t2 i)) (t2 i) (e2 i) (linearHat_eq i) 0
  have q1 := (h.summable_term e1 0).hasSum.mapL I
  have q2 := fun i => (h.summable_term (e2 i) 0).hasSum.mapL (J i)
  have q3 := (q1.sub ((hasSum_sum (s := Finset.univ) fun i _ => q2 i).mul_left 2)).tsum_eq
  rw [← first_eq h hI hJ hK]
  simp only [val]
  rw [q3]
  have r1' : seriesSum (1 - (K ^ 2)⁻¹) R E (fun z => E z (sqAt ℓ z) + T (sqAt ℓ z)) 0 = _ := r1
  have r3 : ∑ i, J i (seriesSum (1 - (K ^ 2)⁻¹) R E
      (fun z => E z (LocalSpace.coord ℓ i) + T (LocalSpace.coord ℓ i)) 0) =
      ∑ i, J i (∑' z', R (0 - z') (T (LocalSpace.coord ℓ i))) +
        ∑ i, J i (seriesSum (1 - (K ^ 2)⁻¹) R E (fun z => E z (linearHat K R T i)) 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (congrArg (J i) (r2 i)).trans (map_add _ _ _)
  rw [r1', map_add, r3]
  simp only [seriesSum, sqAt]
  ring

/-- One correction does not contribute. -/
theorem second_zero {μ : Measure Drift} [IsProbabilityMeasure μ] {D : Drift → Oper ℓ}
    (hc : Cor μ ℓ A D) (hI : ∀ v, I v = v.mean) (hJ : ∀ i v, J i v = v.moment i)
    (hR : Summable fun x => ‖R x‖ * (1 + ‖latticePoint x‖)) (s : LocalSpace ℓ)
    (l : Fin 2 → LocalSpace ℓ) (z : Fin 1 → Fin 2 → ℤ) (w : Fin 2 → ℤ) :
    ∫ b, second K R s l (chainAt (fun _ => centredAt μ D b) (fun _ => R) z) w ∂μ = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_second (s := s) (l := l) hI hJ K hR w
  simp only [← hΦ]
  have h1 : Integrable (fun b => chainAt (m := 0) (fun _ => centredAt μ D b) (fun _ => R) z) μ :=
    .of_bound (hc.measurable_chainAt _ z).aestronglyMeasurable (2 * A)
      (.of_forall fun b => (hc.bound b (z 0)).norm_le hc.two_nonneg)
  rw [Φ.integral_comp_comm h1, hc.isolated 0 _ z fun hn => ?_, map_zero]
  obtain ⟨j, hj, -⟩ := hn 0
  exact hj (Subsingleton.elim (α := Fin 1) j 0)

end FlowMoment

open FlowMoment FlowSeries FlowDiff in
theorem Flow.Moment.proof_of (hM : Flow.MeanBond.Stmt) : Flow.Moment.Stmt := by
  intro L
  have hF := Flow.FreeBond.proof_of Flow.SpaceBasic.proof Flow.SpaceMaps.proof
  have hC := Flow.MeanCorrection.proof
  obtain ⟨C₀, hC₀⟩ := exists_convConst
  obtain ⟨g₁, hg₁, h1⟩ := Flow.SeriesMean.proof_of hF hM L
  obtain ⟨C, g₂, hg₂, h2⟩ := hM L
  obtain ⟨g₃, hg₃, h3⟩ := exists_small (L + L) C hC₀
  obtain ⟨P, hP⟩ := Flow.ClusterAll.proof (1 / 10) (by norm_num)
  refine ⟨min g₁ (min g₂ g₃), by positivity, fun g σ K A ℓ R D μ _ Q hg hr hR hμ hD => ?_⟩
  have hK1 := hr.length_mem.1
  have hK : K ≠ 0 := by linarith
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hc := Cor.of hC (Flow.Isolated.proof_of hC) hμ hℓ hD
  obtain ⟨⟨-, hT⟩, a2, -⟩ := hC μ Q hμ ℓ A D hℓ hD
  set T := ∫ d, D d ∂μ with hTdef
  have hbond := (h2 g σ K A ℓ R T (hg.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hr hR hT).2.2.2.2.1
  set Rm := lawBond μ K R D with hRm
  have hS (b : Drift) : Small (1 - (K ^ 2)⁻¹) (logs C g) (2 * A) (K + ℓ) C₀ Rm
      (centredAt μ D b) :=
    (h3 g σ K (2 * A) ℓ Rm (centredAt μ D b) (hg.trans ((min_le_right _ _).trans
      (min_le_right _ _))) (range_double hr) hbond fun z =>
        ⟨((a2 z).2.2.1 b).2.1, ((a2 z).2.2.1 b).2.2.2⟩).1
  have hW : ChainSum (K + ℓ) := fun m => (summable_of_ofReal (fun p => mul_nonneg (by positivity)
    (FlowMoment.bondProd_nonneg _)) (by positivity) (hP m 0 K ℓ hK1 hℓ).2).1
  obtain ⟨I, hI, -⟩ := exists_mean hℓ'
  choose J hJ using exists_moment_clm hℓ'
  obtain ⟨b1, b2⟩ := hasSum_val (s := squareHat K Rm T) (l := linearHat K Rm T) hc hS hW hI hJ hK
  have b3 := fun m => (integral_val (s := squareHat K Rm T) (l := linearHat K Rm T) hc hS hW hI hJ
    hK m).2.summable
  simp only [second_eq] at b1 b3
  refine ⟨b3, ?_⟩
  -- the two fields are series around the mean resolvent
  have f1 (b : Drift) {X : (Fin 2 → ℤ) → LocalSpace ℓ} {c : ℝ}
      (hX : ∀ z, ‖X z‖ ≤ c * (1 + ‖latticePoint z‖)) :
      seriesSum (1 - (K ^ 2)⁻¹) R (correctionAt D b) (fun z => correctionAt D b z (X z)) 0 =
        seriesSum (1 - (K ^ 2)⁻¹) Rm (centredAt μ D b)
          (fun z => centredAt μ D b z (X z) + T (X z)) 0 := by
    have e : (fun z => correctionAt D b z (X z)) = fun z => centredAt μ D b z (X z) + T (X z) := by
      funext z
      simp [centredAt, hTdef]
    have hq : Summable fun z => Bg.weight 0 (1 / 20) (K + ℓ) z * ‖correctionAt D b z (X z)‖ :=
      ((admissible_growth hC₀ (one_le_length hr) zero_le_one).of_le (fun _ => norm_nonneg _)
        (c := A * c) fun z => (((correctionAt D b z).le_of_opNorm_le (hD.norm_le _) _).trans
          (mul_le_mul_of_nonneg_left (hX z) hr.size_nonneg)).trans_eq (by ring)).summable
    have h4 := h1 g σ K A ℓ R T (correctionAt D b) _ (hg.trans (min_le_left _ _)) hr hR hT
      (fun z => ⟨hD.norm_le _, hD.one _⟩) hq 0
    rw [h4, e]
    rfl
  have f2 (b : Drift) : (squareField K R D b 0).mean -
      2 * ∑ i, (linearField K R D i b 0).moment i =
      K ^ 2 * second K Rm (LocalSpace.sq ℓ) (LocalSpace.coord ℓ) T 0 +
        ∑' m, val (1 - (K ^ 2)⁻¹) I J Rm (squareHat K Rm T) (linearHat K Rm T)
          (centredAt μ D b) m := by
    rw [← fields_eq (hS b) hI hJ hK, ← hI]
    simp only [← hJ]
    congr 2
    · exact f1 b (X := sqAt ℓ) (norm_sqAt_le' (LocalSpace.sq ℓ) (LocalSpace.coord ℓ))
    · refine Finset.sum_congr rfl fun i _ => congrArg (J i) ?_
      exact f1 b (X := fun _ => LocalSpace.coord ℓ i) (c := ‖LocalSpace.coord ℓ i‖) fun z =>
        le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg (latticePoint z)])
  have f3 : 4 * (modifiedDiffusivity μ σ K R D - σ) =
      second K Rm (LocalSpace.sq ℓ) (LocalSpace.coord ℓ) T 0 + (K ^ 2)⁻¹ * ∫ b, ∑' m,
        val (1 - (K ^ 2)⁻¹) I J Rm (squareHat K Rm T) (linearHat K Rm T)
          (centredAt μ D b) m ∂μ := by
    rw [modifiedDiffusivity]
    simp only [f2]
    rw [integral_add (integrable_const _) b2]
    simp only [integral_const, probReal_univ, one_smul]
    field_simp
    ring
  have f4 : second K Rm (LocalSpace.sq ℓ) (LocalSpace.coord ℓ) T 0 =
      meanFunctional K Rm (T (LocalSpace.sq ℓ)) -
        2 * ∑ i, momentFunctional K Rm i (T (LocalSpace.coord ℓ i)) := by
    simp [second]
  rw [f3, f4, add_sub_cancel_left]
  have b4 := (hasSum_nat_add_iff' 1).2 b1
  have hRs : Summable fun x => ‖Rm x‖ * (1 + ‖latticePoint x‖) := by
    rw [← (Equiv.neg (Fin 2 → ℤ)).summable_iff]
    refine (summable_growth (hS 0).bond (logs_nn hr.g_mem C) hC₀
      (one_le_length hr) 0).congr fun x => ?_
    simp [FlowBonds.latticePoint_neg]
  have b5 (p : Fin 0 → Fin 2 → ℤ) := second_zero (K := K) hc hI hJ hRs (squareHat K Rm T)
    (linearHat K Rm T) (Fin.cons 0 p) ((Fin.cons 0 p : Fin 1 → Fin 2 → ℤ) (Fin.last 0))
  simp only [second_eq] at b5
  rw [Finset.sum_range_one, pow_zero, one_mul, tsum_congr b5, tsum_zero, sub_zero] at b4
  exact b4

end PlanarDrift
