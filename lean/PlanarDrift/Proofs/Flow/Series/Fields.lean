module

public import PlanarDrift.Proofs.Model.SetupMaps
public import PlanarDrift.Proofs.Flow.Series.Core
public import PlanarDrift.Proofs.Flow.Series.Data

/-! The fields `𝖱̃𝖣x_i` and `𝖱̃𝖣|x|²` of (7.14) for `Flow.Modified.Stmt`, §§7.4–7.5 and
§7.7: measurability, translations, bounds, and the dependence on the drift at a distance. -/

public section

open MeasureTheory Set Filter Topology
open PlanarDrift.FlowBonds (osc_sub_le)

namespace PlanarDrift.FlowSeries

/-! ### Measurability and translations -/

theorem stronglyMeasurable_tsum {Ω ι E : Type*} [MeasurableSpace Ω] [Countable ι]
    [NormedAddCommGroup E] {f : ι → Ω → E} (hf : ∀ i, StronglyMeasurable (f i))
    (hs : ∀ ω, Summable fun i => f i ω) : StronglyMeasurable fun ω => ∑' i, f i ω := by
  classical
  refine stronglyMeasurable_of_tendsto (u := (atTop : Filter (Finset ι)))
    (f := fun s ω => ∑ i ∈ s, f i ω) (fun s => ?_) (tendsto_pi_nhds.2 fun ω => (hs ω).hasSum)
  exact Finset.stronglyMeasurable_fun_sum s fun i _ => hf i

theorem seriesTerm_shift {ℓ : ℝ} (γ : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace) (q : (Fin 2 → ℤ) → SourceSpace) (m : ℕ)
    (x z : Fin 2 → ℤ) : seriesTerm γ R D q m (x + z) =
      seriesTerm γ R (fun y => D (y + z)) (fun y => q (y + z)) m x := by
  induction m generalizing x with
  | zero =>
    simp only [seriesTerm]
    rw [← (Equiv.addRight z).tsum_eq]
    simp
  | succ m ih =>
    simp only [seriesTerm]
    rw [← (Equiv.addRight z).tsum_eq]
    simp [ih]

theorem correctionAt_add {ℓ : ℕ} (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (b : Drift)
    (x z : Fin 2 → ℤ) :
    correctionAt D b (x + z) = correctionAt D (Drift.shift (latticePoint z) b) x := by
  rw [correctionAt, correctionAt]
  congr 1
  refine Drift.ext_ae ?_
  filter_upwards [Drift.shift_ae_eq (Drift.shift (latticePoint z) b) (latticePoint x),
    (measurePreserving_add_right volume (latticePoint x)).quasiMeasurePreserving.ae
      (Drift.shift_ae_eq b (latticePoint z)), Drift.shift_ae_eq b (latticePoint (x + z))]
    with y h1 h2 h3
  rw [h1, h2, h3, latticePoint_add, add_assoc]

theorem linearField_shift {ℓ : ℕ} (K : ℝ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
    (D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace) (i : Fin 2) (b : Drift) (z : Fin 2 → ℤ) :
    linearField K R D i b z = linearField K R D i (Drift.shift (latticePoint z) b) 0 := by
  have h := fun m => seriesTerm_shift (1 - (K ^ 2)⁻¹) R (correctionAt D b)
    (fun z' => correctionAt D b z' (LocalSpace.coord ℓ i)) m 0 z
  simp only [zero_add, correctionAt_add] at h
  simp only [linearField, seriesSum, h]

/-! ### Weighted sums -/

section sums

variable {M C₀ : ℝ} (hC : ConvConst C₀) (hM : 1 ≤ M)
include hC hM

theorem wsum_const_zero_le {c : ℝ} (hc : 0 ≤ c) (z : Fin 2 → ℤ) :
    wsum 0 M (fun _ => c) z ≤ C₀ * M ^ 2 * c := by
  have h := (Equiv.subLeft z).tsum_eq (Bg.weight 0 (1 / 20) M)
  simp only [Equiv.subLeft_apply] at h
  rw [wsum_def, tsum_mul_right, h]
  exact mul_le_mul_of_nonneg_right (hC.sum_zero M hM).2 hc

theorem wsum_const_one_le {c : ℝ} (hc : 0 ≤ c) (z : Fin 2 → ℤ) :
    wsum 1 M (fun _ => c) z ≤ C₀ * M * c := by
  have h := (Equiv.subLeft z).tsum_eq (Bg.weight 1 (1 / 20) M)
  simp only [Equiv.subLeft_apply] at h
  rw [wsum_def, tsum_mul_right, h]
  exact mul_le_mul_of_nonneg_right (hC.sum_one M hM).2 hc

omit hC in
theorem moment_weight_le (x : Fin 2 → ℤ) :
    (1 + ‖latticePoint x‖) * Bg.weight 0 (1 / 20) M x ≤ 40 * M * Bg.weight 0 (1 / 40) M x := by
  have hM0 : 0 < M := by linarith
  set t := ‖latticePoint x‖
  have ht : 0 ≤ t := norm_nonneg _
  have h1 : 1 + t ≤ 40 * M * Real.exp (1 / 40 * t / M) := by
    have h2 := Real.add_one_le_exp (1 / 40 * t / M)
    have h3 : 40 * M * (1 / 40 * t / M + 1) = t + 40 * M := by field_simp
    nlinarith
  simp only [Bg.weight, pow_zero, div_one]
  calc (1 + t) * Real.exp (-(1 / 20 * t / M))
      ≤ 40 * M * Real.exp (1 / 40 * t / M) * Real.exp (-(1 / 20 * t / M)) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem admissible_growth {c : ℝ} (hc : 0 ≤ c) :
    Admissible M fun z => c * (1 + ‖latticePoint z‖) := by
  refine ⟨fun z => by positivity, Summable.of_nonneg_of_le (fun z => mul_nonneg
    (weight_nonneg _ _ _ _) (by positivity)) (fun z => ?_)
    ((hC.sum_slow M hM).1.mul_left (c * (40 * M)))⟩
  calc _ = c * ((1 + ‖latticePoint z‖) * Bg.weight 0 (1 / 20) M z) := by ring
    _ ≤ c * (40 * M * Bg.weight 0 (1 / 40) M z) :=
        mul_le_mul_of_nonneg_left (moment_weight_le hM z) hc
    _ = _ := by ring

theorem wsum_growth_le {c : ℝ} (hc : 0 ≤ c) (z : Fin 2 → ℤ) :
    wsum 0 M (fun z => c * (1 + ‖latticePoint z‖)) z ≤
      c * (C₀ * M ^ 2 * (40 * M + ‖latticePoint z‖)) := by
  have h1 := (Equiv.subLeft z).hasSum_iff.2 (hC.sum_zero M hM).1.hasSum
  have h2 := (Equiv.subLeft z).hasSum_iff.2 (hC.sum_slow M hM).1.hasSum
  have h3 := ((h2.mul_left (40 * M)).add (h1.mul_left ‖latticePoint z‖)).mul_left c
  have hc0 := hC.one_le
  rw [wsum_def]
  refine ((admissible_growth hC hM hc).summable_sub (by linarith) 0 z).tsum_le_tsum
    (fun z' => ?_) h3.summable |>.trans (h3.tsum_eq.trans_le ?_)
  · have h4 := moment_weight_le hM (z - z')
    have h5 := weight_nonneg 0 (1 / 20) M (z - z')
    have h6 : 1 + ‖latticePoint z'‖ ≤ (1 + ‖latticePoint (z - z')‖) + ‖latticePoint z‖ := by
      have := norm_sub_norm_le (latticePoint z') (latticePoint z)
      rw [norm_sub_rev, ← latticePoint_sub] at this
      linarith
    simp only [Function.comp_apply, Equiv.subLeft_apply]
    calc _ = c * (Bg.weight 0 (1 / 20) M (z - z') * (1 + ‖latticePoint z'‖)) := by ring
      _ ≤ c * (Bg.weight 0 (1 / 20) M (z - z') *
          ((1 + ‖latticePoint (z - z')‖) + ‖latticePoint z‖)) := by gcongr
      _ ≤ _ := by
        gcongr
        linarith
  · have h4 := (hC.sum_zero M hM).2
    have h5 := (hC.sum_slow M hM).2
    gcongr
    calc _ ≤ 40 * M * (C₀ * M ^ 2) + ‖latticePoint z‖ * (C₀ * M ^ 2) := by gcongr
      _ = _ := by ring

end sums

/-! ### The fields -/

section fields

variable {ℓ : ℕ} {K B A C₀ : ℝ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ}
  {D : Drift → LocalSpace ℓ →L[ℝ] SourceSpace}

/-- The sources of the first field. -/
theorem norm_source_le (hD : IsCorrection ℓ A D) (hA : 0 ≤ A) (hℓ : 0 < ℓ) (i : Fin 2) (b : Drift)
    (z : Fin 2 → ℤ) : ‖correctionAt D b z (LocalSpace.coord ℓ i)‖ ≤ A * (2 * ℓ) :=
  ((correctionAt D b z).le_of_opNorm_le (hD.norm_le _) _).trans
    (mul_le_mul_of_nonneg_left (norm_coord_le (by exact_mod_cast hℓ) i) hA)

/-- The sources of the second field. -/
theorem norm_sqSource_le (hD : IsCorrection ℓ A D) (hA : 0 ≤ A) (hℓ : 0 < ℓ) (b : Drift)
    (z : Fin 2 → ℤ) : ‖correctionAt D b z
      (LocalSpace.sq ℓ + ∑ i, (2 * (z i : ℝ)) • LocalSpace.coord ℓ i)‖ ≤
        A * (8 * ℓ ^ 2) * (1 + ‖latticePoint z‖) := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  refine ((correctionAt D b z).le_of_opNorm_le (hD.norm_le _) _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have h1 := norm_sq_le (l := (ℓ : ℝ)) (by linarith)
  have hz : ∀ i, |(z i : ℝ)| ≤ ‖latticePoint z‖ := fun i => by
    simpa [latticePoint, Real.norm_eq_abs] using PiLp.norm_apply_le (latticePoint z) i
  have h2 : ∀ i, ‖(2 * (z i : ℝ)) • LocalSpace.coord (ℓ : ℝ) i‖ ≤
      4 * ℓ * ‖latticePoint z‖ := fun i => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    calc _ ≤ 2 * ‖latticePoint z‖ * (2 * (ℓ : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hz i) (by norm_num))
            (norm_coord_le (by linarith) i) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (norm_add_le _ _).trans ?_
  rw [Fin.sum_univ_two]
  have h3 := norm_add_le ((2 * (z 0 : ℝ)) • LocalSpace.coord (ℓ : ℝ) 0)
    ((2 * (z 1 : ℝ)) • LocalSpace.coord (ℓ : ℝ) 1)
  have h4 := h2 0
  have h5 := h2 1
  have h6 := norm_nonneg (latticePoint z)
  nlinarith [mul_nonneg h6 (mul_nonneg (by linarith : (0 : ℝ) ≤ ℓ) (sub_nonneg.2 hℓ')),
    sq_nonneg (ℓ : ℝ)]

variable (hS : ∀ b, Small (1 - (K ^ 2)⁻¹) B A (K + ℓ) C₀ R (correctionAt D b))
  (hD : IsCorrection ℓ A D)
include hS hD

theorem stronglyMeasurable_series {h : (Fin 2 → ℤ) → LocalSpace ℓ}
    (hq : ∀ b, Admissible (K + ℓ) fun z => ‖correctionAt D b z (h z)‖) (z : Fin 2 → ℤ) :
    StronglyMeasurable fun b => seriesSum (1 - (K ^ 2)⁻¹) R (correctionAt D b)
      (fun z' => correctionAt D b z' (h z')) z := by
  have hm : ∀ z, StronglyMeasurable fun b => correctionAt D b z := fun z =>
    hD.measurable.comp_measurable (Drift.continuous_shift _).measurable
  refine stronglyMeasurable_tsum (fun m => ?_) fun b => (hS b).summable_term (hq b) z
  induction m generalizing z with
  | zero =>
    simp only [seriesTerm]
    exact stronglyMeasurable_tsum (fun z' => (R (z - z')).continuous.comp_stronglyMeasurable
      (StronglyMeasurable.apply_continuousLinearMap (hm z') (h z')))
      fun b => ((hS b).source (hq b) (fun _ => le_rfl) z).1
  | succ m ih =>
    simp only [seriesTerm]
    refine (stronglyMeasurable_tsum (fun z' => (R (z - z')).continuous.comp_stronglyMeasurable
      ?_) fun b => (hS b).summable_inner (hq b) m z).fun_const_smul _
    exact (isBoundedBilinearMap_apply.continuous (𝕜 := ℝ)).comp_stronglyMeasurable
      ((hm z').prodMk (ih z'))

variable (hℓ : 0 < ℓ)
include hℓ

theorem admissible_source (i : Fin 2) (b : Drift) :
    Admissible (K + ℓ) fun z => ‖correctionAt D b z (LocalSpace.coord ℓ i)‖ :=
  (admissible_const (hS b).conv (hS b).one_le (c := A * (2 * (ℓ : ℝ)))
    (mul_nonneg (hS b).A_nonneg (by positivity))).of_le (fun _ => norm_nonneg _) (c := 1)
    fun z => by
      rw [one_mul]; exact norm_source_le hD (hS b).A_nonneg hℓ i b z

theorem linearField_measurable (i : Fin 2) (z : Fin 2 → ℤ) :
    StronglyMeasurable fun b => linearField K R D i b z :=
  stronglyMeasurable_series hS hD (fun b => admissible_source hS hD hℓ i b) z

theorem linearField_bounds (i : Fin 2) (b : Drift) (z : Fin 2 → ℤ) :
    ‖linearField K R D i b z‖ ≤ 2 * B * (C₀ * (K + ℓ) ^ 2 * (A * (2 * ℓ))) ∧
    (linearField K R D i b z).osc ≤ 2 * B * wsum 1 (K + ℓ) (fun _ => A * (2 * ℓ)) z := by
  have h := hS b
  have hc : 0 ≤ A * (2 * (ℓ : ℝ)) := mul_nonneg h.A_nonneg (by positivity)
  have hq := admissible_source hS hD hℓ i b
  have hm := fun a => wsum_mono hq (admissible_const h.conv h.one_le hc) h.M_pos
    (norm_source_le hD h.A_nonneg hℓ i b) a z
  have hB : 0 ≤ 2 * B := mul_nonneg (by norm_num) h.B_nonneg
  exact ⟨(h.sum_bounds hq z).1.trans (mul_le_mul_of_nonneg_left
    ((hm 0).trans (wsum_const_zero_le h.conv h.one_le hc z)) hB),
    (h.sum_bounds hq z).2.trans (mul_le_mul_of_nonneg_left (hm 1) hB)⟩

theorem linearField_osc_le (i : Fin 2) (b : Drift) (z : Fin 2 → ℤ) :
    (linearField K R D i b z).osc ≤ 2 * ℓ := by
  have h := hS b
  have hB : 0 ≤ 2 * B := mul_nonneg (by norm_num) h.B_nonneg
  have hc : 0 ≤ A * (2 * (ℓ : ℝ)) := mul_nonneg h.A_nonneg (by positivity)
  refine (linearField_bounds hS hD hℓ i b z).2.trans ?_
  calc _ ≤ 2 * B * (C₀ * (K + ℓ) * (A * (2 * ℓ))) :=
        mul_le_mul_of_nonneg_left (wsum_const_one_le h.conv h.one_le hc z) hB
    _ = B * A * (C₀ * (K + ℓ)) * (4 * ℓ) := by ring
    _ ≤ 1 / 2 * (4 * ℓ) := mul_le_mul_of_nonneg_right h.small (by positivity)
    _ = _ := by ring

theorem squareField_spec (z : Fin 2 → ℤ) :
    StronglyMeasurable (fun b => squareField K R D b z) ∧
    ∀ b, ‖squareField K R D b z‖ ≤ 2 * B * (A * (8 * ℓ ^ 2) *
      (C₀ * (K + ℓ) ^ 2 * (40 * (K + ℓ) + ‖latticePoint z‖))) := by
  have hg := fun b => admissible_growth (hS b).conv (hS b).one_le (c := A * (8 * (ℓ : ℝ) ^ 2))
    (mul_nonneg (hS b).A_nonneg (by positivity))
  have hq := fun b => (hg b).of_le (Q' := fun z => ‖correctionAt D b z
      (LocalSpace.sq ℓ + ∑ i, (2 * (z i : ℝ)) • LocalSpace.coord ℓ i)‖)
    (fun _ => norm_nonneg _) (c := 1) fun z => by
      rw [one_mul]; exact norm_sqSource_le hD (hS b).A_nonneg hℓ b z
  refine ⟨stronglyMeasurable_series hS hD hq z, fun b => ?_⟩
  have h := hS b
  refine (h.sum_bounds (hq b) z).1.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) h.B_nonneg))
  exact (wsum_mono (hq b) (hg b) h.M_pos (norm_sqSource_le hD h.A_nonneg hℓ b) 0 z).trans
    (wsum_growth_le h.conv h.one_le (mul_nonneg h.A_nonneg (by positivity)) z)

omit hS hℓ in
/-- The corrections at the points near `0` are determined by the drift near `0`. -/
theorem correctionAt_congr {b b' : Drift} {d : ℝ}
    (hb : ∀ᵐ y ∂volume.restrict (openSquare 0 (2 * d + ℓ)), b y = b' y) {z : Fin 2 → ℤ}
    (hz : ‖latticePoint z‖ ≤ d) : correctionAt D b z = correctionAt D b' z := by
  have hU := fun l : ℝ => (LocalSpace.isOpen_square 0 l).measurableSet
  rw [correctionAt, correctionAt, ← hD.local_eq, ← hD.local_eq (Drift.shift _ b')]
  congr 1
  refine (Drift.cut_eq_cut_iff (hU _) _ _).2 ((ae_restrict_iff' (hU _)).2 ?_)
  filter_upwards [Drift.shift_ae_eq b (latticePoint z), Drift.shift_ae_eq b' (latticePoint z),
    (measurePreserving_add_right volume (latticePoint z)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' (hU _)).1 hb)] with y h1 h2 h3 hy
  rw [h1, h2]
  refine h3 fun i => ?_
  have h4 := hy i
  have h5 := PiLp.norm_apply_le (latticePoint z) i
  rw [Real.norm_eq_abs] at h5
  simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply] at h4 ⊢
  linarith [abs_add_le (y i) (latticePoint z i)]

/-- `x.s7.modified` (ii): the drift at a distance `d` has an exponentially small influence. -/
theorem linearField_sub_le (i : Fin 2) {b b' : Drift} {d : ℝ}
    (hb : ∀ᵐ y ∂volume.restrict (openSquare 0 (2 * d + ℓ)), b y = b' y) :
    ‖linearField K R D i b 0 - linearField K R D i b' 0‖ ≤ 2 * B * (A * (8 * ℓ) *
      Real.exp (-(d / (40 * (K + ℓ)))) * (C₀ * (K + ℓ) ^ 2)) := by
  have h := hS b
  have h' := hS b'
  have hA := h.A_nonneg
  have hB := h.B_nonneg
  have hM := h.M_pos
  have hc : 0 ≤ A * (2 * (ℓ : ℝ)) := mul_nonneg hA (by positivity)
  set S := linearField K R D i b with hSdef
  set S' := linearField K R D i b' with hSdef'
  set p : (Fin 2 → ℤ) → SourceSpace := fun z =>
    (correctionAt D b z (LocalSpace.coord ℓ i) - correctionAt D b' z (LocalSpace.coord ℓ i)) +
      (1 - (K ^ 2)⁻¹) • (correctionAt D b z (S z) - correctionAt D b' z (S z)) with hp
  have hpB : ∀ z, ‖p z‖ ≤ A * (8 * ℓ) := fun z => by
    have h1 := norm_source_le hD hA hℓ i b z
    have h2 := norm_source_le hD hA hℓ i b' z
    have h3 := h.norm_op_le z (S z) (linearField_osc_le hS hD hℓ i b z)
    have h4 := h'.norm_op_le z (S z) (linearField_osc_le hS hD hℓ i b z)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.nonneg]
    have h5 := mul_le_of_le_one_left
      (norm_nonneg (correctionAt D b z (S z) - correctionAt D b' z (S z))) h.le_one
    have h6 := norm_sub_le (correctionAt D b z (S z)) (correctionAt D b' z (S z))
    have h7 := norm_sub_le (correctionAt D b z (LocalSpace.coord ℓ i))
      (correctionAt D b' z (LocalSpace.coord ℓ i))
    linarith
  have hp0 : ∀ z, ‖latticePoint z‖ ≤ d → p z = 0 := fun z hz => by
    simp only [hp, correctionAt_congr hD hb hz, sub_self, smul_zero, add_zero]
  have hP : 0 ≤ A * (8 * (ℓ : ℝ)) := mul_nonneg hA (by positivity)
  have hq : Admissible (K + ℓ) fun z => ‖p z‖ :=
    (admissible_const h.conv h.one_le hP).of_le (fun _ => norm_nonneg _) (c := 1) fun z => by
      rw [one_mul]; exact hpB z
  have key : S 0 - S' 0 = seriesSum (1 - (K ^ 2)⁻¹) R (correctionAt D b') p 0 := by
    refine h'.unique hq (w := fun z => S z - S' z) (admissible_const h.conv h.one_le hc)
      (c := 4 * B) (by positivity) (fun z => ?_) (fun z => ?_) 0
    · have h1 := (linearField_bounds hS hD hℓ i b z).2
      have h2 := (linearField_bounds hS hD hℓ i b' z).2
      linarith [osc_sub_le (S z) (S' z)]
    · refine ((h.equation (admissible_source hS hD hℓ i b) z).sub
        (h'.equation (admissible_source hS hD hℓ i b') z)).congr_fun fun z' => ?_
      change R (z - z') (p z' + (1 - (K ^ 2)⁻¹) • correctionAt D b' z' (S z' - S' z')) =
        R (z - z') (correctionAt D b z' (LocalSpace.coord ℓ i) +
          (1 - (K ^ 2)⁻¹) • correctionAt D b z' (S z')) -
        R (z - z') (correctionAt D b' z' (LocalSpace.coord ℓ i) +
          (1 - (K ^ 2)⁻¹) • correctionAt D b' z' (S' z'))
      rw [← map_sub]
      congr 1
      simp only [hp, map_sub, smul_sub]
      abel
  rw [key]
  refine (h'.sum_bounds hq 0).1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hslow := (h.conv.sum_slow (K + ℓ) h.one_le)
  have hs := (Equiv.subLeft (0 : Fin 2 → ℤ)).hasSum_iff.2 hslow.1.hasSum
  have hs' := hs.mul_left (A * (8 * ℓ) * Real.exp (-(d / (40 * (K + ℓ)))))
  rw [wsum_def]
  refine ((hq.summable_sub hM 0 0).tsum_le_tsum (fun z => ?_) hs'.summable).trans
    (hs'.tsum_eq.trans_le (mul_le_mul_of_nonneg_left hslow.2 (by positivity)))
  simp only [Function.comp_apply, Equiv.subLeft_apply]
  by_cases hz : ‖latticePoint z‖ ≤ d
  · rw [hp0 z hz, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (weight_nonneg _ _ _ _)
  · have hw : Bg.weight 0 (1 / 20) (K + ℓ) (0 - z) ≤
        Real.exp (-(d / (40 * (K + ℓ)))) * Bg.weight 0 (1 / 40) (K + ℓ) (0 - z) := by
      rw [zero_sub, weight_neg, weight_neg]
      simp only [Bg.weight, pow_zero, div_one]
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 : d / (40 * (K + ℓ)) ≤ ‖latticePoint z‖ / (40 * (K + ℓ)) := by
        gcongr
        exact (not_le.1 hz).le
      have h2 : 1 / 20 * ‖latticePoint z‖ / (K + ℓ) = ‖latticePoint z‖ / (40 * (K + ℓ)) +
        1 / 40 * ‖latticePoint z‖ / (K + ℓ) := by
        have : ∀ t M : ℝ, 0 < M → 1 / 20 * t / M = t / (40 * M) + 1 / 40 * t / M := by
          intro t M hM
          field_simp
          ring
        exact this _ _ hM
      linarith
    calc _ ≤ Real.exp (-(d / (40 * (K + ℓ)))) * Bg.weight 0 (1 / 40) (K + ℓ) (0 - z) *
          (A * (8 * ℓ)) := mul_le_mul hw (hpB z) (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (weight_nonneg _ _ _ _))
      _ = _ := by ring

end fields

end PlanarDrift.FlowSeries
