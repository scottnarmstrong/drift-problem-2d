module

public import PlanarDrift.Proofs.Flow.CloseNumbers.CloseNumbers
public import PlanarDrift.Proofs.Flow.ComparisonB.CloseDet
public import PlanarDrift.Proofs.Flow.ComparisonB.Core
public import PlanarDrift.Proofs.Closing.Flow1

/-! `FlowClose.CloseDet`, §7.7: the comparison of `𝖯_θ N` with the modified fields for
`N = x_i` and `N = |x|²`, for one realization of the drift. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.FlowSpace (fn_add fn_smul)

namespace PlanarDrift.FlowClose

private theorem free_coord {σ : ℝ} (hσ : 0 < σ) (i : Fin 2) (x : Plane) :
    Integrable (fun y : Plane => y i) (resolventLaw 0 0 (√σ) x) ∧
      resolventMean 0 0 (√σ) (fun y => y i) x = x i := by
  have hs : 0 < √σ := Real.sqrt_pos.2 hσ
  have hint := (Res.poly_main (η := 0) (r := √σ) (b := 0) le_rfl hs measurable_zero (by simp)).1
  have h1 : Integrable (fun y : Plane => y) (resolventLaw 0 0 (√σ) x) :=
    (hint (fun y => ‖y‖) 1 1 measurable_norm (fun y => by simp) x).mono'
      measurable_id.aestronglyMeasurable (.of_forall fun y => le_rfl)
  have h2 := (Resolvent.Poly.proof 0 (√σ) 0 le_rfl hs measurable_zero (by simp)).2.1 x 0
  simp only [sub_zero, mul_zero, zero_smul] at h2
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).integrable_comp h1, ?_⟩
  have h3 := (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).integral_comp_comm h1
  rw [h2] at h3
  exact h3

private theorem free_sq {σ : ℝ} (hσ : 0 < σ) (x : Plane) :
    Integrable (fun y : Plane => ‖y‖ ^ 2) (resolventLaw 0 0 (√σ) x) ∧
      resolventMean 0 0 (√σ) (fun y => ‖y‖ ^ 2) x = ‖x‖ ^ 2 + 4 * σ := by
  have hs : 0 < √σ := Real.sqrt_pos.2 hσ
  have hint := (Res.poly_main (η := 0) (r := √σ) (b := 0) le_rfl hs measurable_zero (by simp)).1
  have h2 := (Resolvent.Poly.proof 0 (√σ) 0 le_rfl hs measurable_zero (by simp)).2.2.2 x 0
  simp only [sub_zero, mul_zero, zero_mul, Real.sq_sqrt hσ.le] at h2
  refine ⟨hint (fun y => ‖y‖ ^ 2) 1 2 (by fun_prop) (fun y => ?_) x, h2⟩
  rw [abs_of_nonneg (by positivity), one_mul]
  gcongr
  linarith

private theorem growth_coord (i : Fin 2) (x : Plane) :
    |x i| + ‖fderiv ℝ (fun y : Plane => y i) x‖ ≤ 2 * (1 + ‖x‖) ^ 2 := by
  have h1 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have h2 : HasFDerivAt (fun y : Plane => y i) (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h3 : ‖(EuclideanSpace.proj i : Plane →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      rw [one_mul]; exact PiLp.norm_apply_le y i
  rw [h2.fderiv]
  have h4 : 1 + ‖x‖ ≤ (1 + ‖x‖) ^ 2 := le_self_pow₀ (by linarith only [norm_nonneg x]) two_ne_zero
  linarith only [h1, h3, h4, norm_nonneg x]

private theorem growth_sq (x : Plane) :
    |‖x‖ ^ 2| + ‖fderiv ℝ (fun y : Plane => ‖y‖ ^ 2) x‖ ≤ 2 * (1 + ‖x‖) ^ 2 := by
  have h2 : HasFDerivAt (fun x : Plane => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h3 := norm_nsmul_le (n := 2) (a := innerSL ℝ x)
  rw [innerSL_apply_norm] at h3
  rw [Nat.cast_two] at h3
  rw [h2.fderiv, abs_of_nonneg (sq_nonneg _)]
  linarith only [h3, sq_nonneg ‖x‖, norm_nonneg x]

private theorem datum_sq {ℓ : ℕ} (hℓ : (0 : ℝ) < ℓ) (z : Fin 2 → ℤ) :
    (LocalSpace.sq ℓ + ∑ i, (2 * (z i : ℝ)) • LocalSpace.coord ℓ i).fn
      =ᵐ[volume.restrict (openSquare 0 ℓ)]
        fun x => ‖x + latticePoint z‖ ^ 2 - ‖latticePoint z‖ ^ 2 := by
  have k0 : (LocalSpace.sq (ℓ : ℝ)).fn =ᵐ[volume.restrict (openSquare 0 ℓ)] fun x => ‖x‖ ^ 2 :=
    fn_ofContDiff hℓ _
  have k1 : ∀ i, (LocalSpace.coord (ℓ : ℝ) i).fn =ᵐ[volume.restrict (openSquare 0 ℓ)]
      fun x => x i := fun i => fn_ofContDiff hℓ _
  rw [Fin.sum_univ_two]
  filter_upwards [k0, k1 0, k1 1, ae_restrict_of_ae (fn_add hℓ (LocalSpace.sq (ℓ : ℝ)) _),
    ae_restrict_of_ae (fn_add hℓ ((2 * (z 0 : ℝ)) • LocalSpace.coord (ℓ : ℝ) 0)
      ((2 * (z 1 : ℝ)) • LocalSpace.coord (ℓ : ℝ) 1)),
    ae_restrict_of_ae (fn_smul hℓ (2 * (z 0 : ℝ)) (LocalSpace.coord (ℓ : ℝ) 0)),
    ae_restrict_of_ae (fn_smul hℓ (2 * (z 1 : ℝ)) (LocalSpace.coord (ℓ : ℝ) 1))]
    with x a0 a1 a2 a3 a4 a5 a6
  rw [a3, a4, a5, a6, a0, a1, a2]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.add_apply, latticePoint]
  ring

open FlowSeries in
/-- The deterministic comparison, §7.7. -/
theorem closeDet : CloseDet := by
  obtain ⟨c, δ, n₀, hc, hδ, H⟩ := exists_core
  refine ⟨50 / c, fun ω hω L => ?_⟩
  obtain ⟨X₀, HX⟩ := H ω hω
  obtain ⟨C₀, hC₀⟩ := exists_convConst
  obtain ⟨N, hN⟩ := exists_free Flow.FreeBond.proof L
  obtain ⟨g₁, hg₁, h1⟩ := exists_small L N hC₀
  obtain ⟨g₂, hg₂, h2⟩ := closeNumbers c δ X₀ C₀ n₀ L N hc hδ
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun a g σ K A ℓ R D ha hg hr hκ hR hD hloc b hgood => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ :=
    h2 g σ K A ℓ (hg.trans (min_le_right _ _)) hr hκ
  have hM0 : 0 < K + ℓ := zero_lt_one.trans_le (one_le_length hr)
  have hS : Small (1 - (K ^ 2)⁻¹) (logs N g) A (K + ℓ) C₀ R (correctionAt D b) :=
    (h1 g σ K A ℓ R (correctionAt D b) (hg.trans (min_le_left _ _)) hr
      (isBond_mono (hN g σ K A ℓ R hr hR) le_rfl (logs_nn hr.g_mem N) (by norm_num) hM0)
      fun z => ⟨hD.norm_le _, hD.one _⟩).1
  have hℓ : 0 < ℓ := Nat.zero_lt_of_lt hr.three_le
  have hℓ3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hr.three_le
  have hl : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  have hg0 := hr.g_mem.1
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num) hr.sigma_mem.1
  have hK := hr.length_mem.1
  have hA := hr.size_nonneg
  have hG : 12 ≤ g⁻¹ := by linarith only [hℓ3, b5]
  have hG0 : 0 ≤ g⁻¹ := le_trans (by norm_num) hG
  have hK0 : K ^ 2 ≠ 0 := pow_ne_zero 2 (zero_lt_one.trans_le hK).ne'
  have hε : 0 ≤ g ^ (49 / 100 : ℝ) := Real.rpow_nonneg hg0.le _
  refine ⟨fun i hv => ?_, fun hv => ?_⟩
  · have h : IsData (g ^ (49 / 100 : ℝ)) a g σ K A 0 n₀ ℓ ω D b (fun y => y i)
        (fun _ => LocalSpace.coord ℓ i) :=
      { a_nonneg := ha, g_pos := hg0, sigma := hr.sigma_mem, one_le := hK, odd := hr.odd
        three_le := hr.three_le, window := hω, corr := hD, loc := hloc, good := hgood
        pow_le := b4, side_le := b5, eps_nonneg := hε, eps_pow := b8, A_le := b9
        contDiff := by fun_prop
        growth := growth_coord i
        mean := fun x => by rw [mul_zero, add_zero]; exact free_coord hσ i x
        const_le := by rw [abs_zero]; positivity
        datum := fun z => ⟨z i, by
          have k : (LocalSpace.coord (ℓ : ℝ) i).fn =ᵐ[volume.restrict (openSquare 0 ℓ)]
              fun x => x i := fn_ofContDiff hl _
          filter_upwards [k] with x hx
          rw [hx]
          simp [latticePoint]⟩
        value_le := fun x hx => by rw [sub_zero]; exact hv x hx }
    have h3 := HX h le_rfl b7 b1 b11 b10 b3 b2 b6 hR hS fun z => by
      refine (norm_source_le hD hA hℓ i b z).trans ?_
      have ht := norm_nonneg (latticePoint z)
      calc A * (2 * ℓ) ≤ 2 * ℓ :=
            mul_le_of_le_one_left (mul_nonneg zero_le_two (Nat.cast_nonneg _)) b9
        _ ≤ g⁻¹ ^ 2 * 1 := by
            rw [mul_one, sq]
            exact mul_le_mul (by linarith only [hG]) (by linarith only [b5, hℓ3])
              (Nat.cast_nonneg _) hG0
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) (sq_nonneg _)
    simp only [sub_zero] at h3
    exact h3
  · have h : IsData (g ^ (49 / 100 : ℝ)) a g σ K A (4 * σ * K ^ 2) n₀ ℓ ω D b (fun y => ‖y‖ ^ 2)
        (fun z => LocalSpace.sq ℓ + ∑ i, (2 * (z i : ℝ)) • LocalSpace.coord ℓ i) :=
      { a_nonneg := ha, g_pos := hg0, sigma := hr.sigma_mem, one_le := hK, odd := hr.odd
        three_le := hr.three_le, window := hω, corr := hD, loc := hloc, good := hgood
        pow_le := b4, side_le := b5, eps_nonneg := hε, eps_pow := b8, A_le := b9
        contDiff := contDiff_norm_sq ℝ
        growth := growth_sq
        mean := fun x => by
          rw [show (K ^ 2)⁻¹ * (4 * σ * K ^ 2) = 4 * σ by field_simp]
          exact free_sq hσ x
        const_le := by
          rw [abs_of_nonneg (by positivity)]
          have hKG : K ≤ g⁻¹ := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans b6
          calc 4 * σ * K ^ 2 ≤ 4 * 2 * g⁻¹ ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hr.sigma_mem.2 (by norm_num))
                  (pow_le_pow_left₀ (zero_le_one.trans hK) hKG 2) (sq_nonneg _) (by norm_num)
            _ ≤ g⁻¹ * g⁻¹ ^ 2 :=
                mul_le_mul_of_nonneg_right (by linarith only [hG]) (sq_nonneg _)
            _ = g⁻¹ ^ 3 := (pow_succ' _ 2).symm
            _ ≤ _ := pow_le_pow_right₀ (le_trans (by norm_num) hG) (by norm_num)
        datum := fun z => ⟨_, datum_sq hl z⟩
        value_le := hv }
    exact HX h le_rfl b7 b1 b11 b10 b3 b2 b6 hR hS fun z => by
      refine (norm_sqSource_le hD hA hℓ b z).trans ?_
      gcongr
      calc A * (8 * (ℓ : ℝ) ^ 2) ≤ 8 * (ℓ : ℝ) ^ 2 :=
            mul_le_of_le_one_left (mul_nonneg (by norm_num) (sq_nonneg _)) b9
        _ ≤ (4 * (ℓ : ℝ)) ^ 2 := by rw [mul_pow]; linarith only [sq_nonneg (ℓ : ℝ)]
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) b5 2

end PlanarDrift.FlowClose
