module

public import PlanarDrift.Defs.Norms
public import PlanarDrift.Proofs.Bg.Spaces.Test

/-! Basic facts on the norms of `PlanarDrift/Defs/Norms.lean`: squares, averages as
integrals for `squareMeasure`, the change of units (`avgNorm_eq`, `posNorm_eq`, `negNorm_eq`,
`holderNorm_eq`: every norm on a square is the norm of `x ↦ f (z + l x)` on the unit square), the
case of side one (`squareMeasure_one`), multiples, the duality `pairing_le` and `negNorm_le_iff`,
and the Hölder norm in the form of inequalities. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.Norms

variable {E : Type*} [NormedAddCommGroup E] {z : Plane} {l : ℝ}

lemma isOpen_openSquare (z : Plane) (l : ℝ) : IsOpen (openSquare z l) := by
  have : openSquare z l = ⋂ i : Fin 2, {x : Plane | |x i - z i| < l / 2} := by
    ext x; simp [openSquare]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  exact ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs

lemma isProbabilityMeasure_squareMeasure (hl : 0 < l) :
    IsProbabilityMeasure (squareMeasure z l) :=
  ⟨by rw [squareMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (Spaces.volume_openSquare_ne_zero _ hl)
        (Spaces.volume_openSquare_ne_top z l)]⟩

/-- The averages are integrals for `squareMeasure`. -/
lemma setAverage_eq_integral [NormedSpace ℝ E] (f : Plane → E) :
    ⨍ x in openSquare z l, f x = ∫ x, f x ∂squareMeasure z l := by
  rw [average, squareMeasure, Measure.restrict_apply_univ]

lemma memLp_squareMeasure_iff (hl : 0 < l) {p : ℝ≥0∞} {f : Plane → E} :
    MemLp f p (squareMeasure z l) ↔ MemLp f p (volume.restrict (openSquare z l)) := by
  refine ⟨fun h => ?_, fun h => h.smul_measure
    (ENNReal.inv_ne_top.2 (Spaces.volume_openSquare_ne_zero _ hl))⟩
  have h2 := h.smul_measure (Spaces.volume_openSquare_ne_top z l)
  rwa [squareMeasure, smul_smul, ENNReal.mul_inv_cancel (Spaces.volume_openSquare_ne_zero _ hl)
    (Spaces.volume_openSquare_ne_top z l), one_smul] at h2

/-! ### Units: all norms are those of the unit square -/

/-- The change of variables `x ↦ z + l x`. -/
@[expose] noncomputable def aff (z : Plane) (l : ℝ) (hl : l ≠ 0) : Plane ≃ₜ Plane :=
  (Homeomorph.smulOfNeZero l hl).trans (Homeomorph.addLeft z)

lemma aff_apply (hl : l ≠ 0) (x : Plane) : aff z l hl x = z + l • x := rfl

lemma mem_openSquare_aff {c : Plane} {t : ℝ} (hl : 0 < l) (x : Plane) :
    z + l • x ∈ openSquare (z + l • c) (l * t) ↔ x ∈ openSquare c t := by
  refine forall_congr' fun i => ?_
  have h : (z + l • x) i - (z + l • c) i = l * (x i - c i) := by simp; ring
  rw [h, abs_mul, abs_of_pos hl, mul_div_assoc, mul_lt_mul_iff_right₀ hl]

lemma map_squareMeasure (c : Plane) (t : ℝ) (hl : 0 < l) :
    (squareMeasure c t).map (aff z l hl.ne') = squareMeasure (z + l • c) (l * t) := by
  have hpre : aff z l hl.ne' ⁻¹' openSquare (z + l • c) (l * t) = openSquare c t := by
    ext x; exact mem_openSquare_aff hl x
  obtain ⟨a, ha0, hat, ha⟩ : ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ∞ ∧
      (volume : Measure Plane).map (aff z l hl.ne') = a • volume := by
    refine ⟨ENNReal.ofReal |(l ^ Module.finrank ℝ Plane)⁻¹|, ?_, ENNReal.ofReal_ne_top, ?_⟩
    · rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    · have h1 : ⇑(aff z l hl.ne') = (fun x => z + x) ∘ (fun x => l • x) := rfl
      rw [h1, ← Measure.map_map (measurable_const_add z) (measurable_const_smul l),
        Measure.map_addHaar_smul _ hl.ne', Measure.map_smul _ (measurable_const_add z).aemeasurable]
      congr 1
      exact (measurePreserving_add_left volume z).map_eq
  have hv : volume (openSquare c t) = a * volume (openSquare (z + l • c) (l * t)) := by
    rw [← hpre, ← (aff z l hl.ne').measurableEmbedding.map_apply, ha]; rfl
  rw [squareMeasure, squareMeasure,
    Measure.map_smul _ (aff z l hl.ne').continuous.measurable.aemeasurable, ← hpre,
    ← (aff z l hl.ne').measurableEmbedding.restrict_map, hpre, ha, Measure.restrict_smul, smul_smul,
    hv, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat), mul_right_comm, ENNReal.inv_mul_cancel ha0 hat,
    one_mul]

lemma map_squareMeasure' (hl : 0 < l) :
    (squareMeasure 0 1).map (aff z l hl.ne') = squareMeasure z l := by
  simpa using map_squareMeasure (z := z) 0 1 hl

theorem avgNorm_eq (hl : 0 < l) (p : ℝ≥0∞) (f : Plane → E) :
    avgNorm p z l f = avgNorm p 0 1 fun x => f (z + l • x) := by
  rw [avgNorm, ← map_squareMeasure' hl, (aff z l hl.ne').measurableEmbedding.eLpNorm_map_measure]
  rfl

lemma average_aff [NormedSpace ℝ E] (c : Plane) (t : ℝ) (hl : 0 < l) (f : Plane → E) :
    ⨍ x in openSquare (z + l • c) (l * t), f x = ⨍ x in openSquare c t, f (z + l • x) := by
  rw [setAverage_eq_integral, setAverage_eq_integral, ← map_squareMeasure c t hl,
    (aff z l hl.ne').measurableEmbedding.integral_map]
  rfl

lemma cell_aff (i : ℕ) (k : Fin 2 → Fin (3 ^ i)) :
    cell z l i k = openSquare (z + l • subCentre 0 1 (3 ^ i) k) (l * (1 / 3 ^ i)) := by
  rw [cell]
  congr 1
  · ext a; simp [subCentre]; ring
  · ring

theorem cellMean_aff [NormedSpace ℝ E] (hl : 0 < l) (i : ℕ) (G : Plane → E) (x : Plane) :
    cellMean z l i G (z + l • x) = cellMean 0 1 i (fun y => G (z + l • y)) x := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : z + l • x ∈ cell z l i k ↔ x ∈ cell 0 1 i k := by
    rw [cell_aff]; exact mem_openSquare_aff hl x
  by_cases hx : x ∈ cell 0 1 i k
  · rw [indicator_of_mem (h.2 hx), indicator_of_mem hx, cell_aff, average_aff _ _ hl]; rfl
  · rw [indicator_of_notMem (mt h.1 hx), indicator_of_notMem hx]

theorem fracSq_eq [NormedSpace ℝ E] (hl : 0 < l) (s : ℝ) (Ψ : Plane → E) :
    fracSq s z l Ψ = fracSq s 0 1 fun x => Ψ (z + l • x) := by
  refine tsum_congr fun i => ?_
  rw [avgNorm_eq hl]; simp_rw [cellMean_aff hl]

theorem posNorm_eq [NormedSpace ℝ E] (hl : 0 < l) (s : ℝ) (Ψ : Plane → E) :
    posNorm s z l Ψ = posNorm s 0 1 fun x => Ψ (z + l • x) := by
  rw [posNorm, posNorm, avgNorm_eq hl, fracSq_eq hl]

theorem negNorm_eq [InnerProductSpace ℝ E] (hl : 0 < l) (s : ℝ) (G : Plane → E) :
    negNorm s z l G = negNorm s 0 1 fun x => G (z + l • x) := by
  have hs : Function.Surjective fun (Ψ : Plane → E) (x : Plane) => Ψ (z + l • x) := fun Ψ =>
    ⟨fun y => Ψ ((aff z l hl.ne').symm y), funext fun x =>
      congrArg Ψ ((aff z l hl.ne').symm_apply_apply x)⟩
  refine hs.iSup_congr _ fun Ψ => ?_
  have h1 : MemLp (fun x => Ψ (z + l • x)) 2 (volume.restrict (openSquare 0 1)) ↔
      MemLp Ψ 2 (volume.restrict (openSquare z l)) := by
    rw [← memLp_squareMeasure_iff hl, ← memLp_squareMeasure_iff one_pos, ← map_squareMeasure' hl,
      (aff z l hl.ne').measurableEmbedding.memLp_map_measure_iff]
    rfl
  have h2 : ⨍ x in openSquare z l, ⟪G x, Ψ x⟫ =
      ⨍ x in openSquare 0 1, ⟪G (z + l • x), Ψ (z + l • x)⟫ := by
    simpa using average_aff (z := z) 0 1 hl fun x => ⟪G x, Ψ x⟫
  simp only [h1, ← posNorm_eq hl, h2]

theorem holderNorm_eq (hl : 0 < l) {α : ℝ} (f : Plane → E) :
    holderNorm α z l f = holderNorm α 0 1 fun x => f (z + l • x) := by
  have hm : ∀ x, z + l • x ∈ openSquare z l ↔ x ∈ openSquare 0 1 := fun x => by
    simpa using mem_openSquare_aff (z := z) (c := 0) (t := 1) hl x
  have hs := (aff z l hl.ne').surjective
  have hl' : ENNReal.ofReal l ≠ 0 := by simpa using hl
  rw [holderNorm, holderNorm]
  congr 1
  · refine (hs.iSup_congr (g := fun x => ⨆ _ : x ∈ openSquare z l, ‖f x‖ₑ) _ fun x => ?_).symm
    simp only [aff_apply, hm]
  · rw [Real.one_rpow, ENNReal.ofReal_one, one_mul, ENNReal.mul_iSup]
    refine (hs.iSup_congr (g := fun x => ENNReal.ofReal (l ^ α) * ⨆ _ : x ∈ openSquare z l,
      ⨆ y ∈ openSquare z l, ‖f x - f y‖ₑ / ‖x - y‖ₑ ^ α) _ fun x => ?_).symm
    simp only [aff_apply, hm, ENNReal.mul_iSup]
    refine iSup_congr fun hx => ?_
    refine (hs.iSup_congr (g := fun y => ⨆ _ : y ∈ openSquare z l, ENNReal.ofReal (l ^ α) *
      (‖f (z + l • x) - f y‖ₑ / ‖z + l • x - y‖ₑ ^ α)) _ fun y => ?_).symm
    simp only [aff_apply, hm]
    refine iSup_congr fun hy => ?_
    have e1 : z + l • x - (z + l • y) = l • (x - y) := by module
    rcases eq_or_ne x y with rfl | hxy
    · simp
    have h0 : ‖x - y‖ₑ ≠ 0 := by simpa [sub_eq_zero] using hxy
    rw [e1, enorm_smul, Real.enorm_eq_ofReal hl.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top enorm_ne_top,
      ← ENNReal.ofReal_rpow_of_pos hl, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl ((ENNReal.rpow_pos (by simpa using hl) ENNReal.ofReal_ne_top).ne'))
        (Or.inl (ENNReal.rpow_ne_top_of_ne_zero hl' ENNReal.ofReal_ne_top))]
    calc _ = ENNReal.ofReal l ^ α * (ENNReal.ofReal l ^ α)⁻¹ *
          (‖f (z + l • x) - f (z + l • y)‖ₑ * (‖x - y‖ₑ ^ α)⁻¹) := by ring
      _ = _ := by
        rw [ENNReal.mul_inv_cancel
          ((ENNReal.rpow_pos (by simpa using hl) ENNReal.ofReal_ne_top).ne')
          (ENNReal.rpow_ne_top_of_ne_zero hl' ENNReal.ofReal_ne_top), one_mul]

/-- For side one, the averages are integrals: the norms are those of the paper. -/
lemma squareMeasure_one (z : Plane) : squareMeasure z 1 = volume.restrict (openSquare z 1) := by
  have h : volume (openSquare z 1) = 1 := by
    have e : openSquare z 1 = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        (univ.pi fun i => Ioo (z i - 1 / 2) (z i + 1 / 2)) := by
      ext x
      simp only [openSquare, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_imp_iff,
        mem_Ioo, abs_lt]
      refine forall_congr' fun i => ?_
      change _ ↔ z i - 1 / 2 < x i ∧ x i < z i + 1 / 2
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [e, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun i => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
    simp only [Real.volume_Ioo]
    norm_num
  rw [squareMeasure, h, inv_one, one_smul]

/-! ### Duality -/

theorem negNorm_le_iff [InnerProductSpace ℝ E] {s B : ℝ} {G : Plane → E} (hB : 0 ≤ B) :
    negNorm s z l G ≤ ENNReal.ofReal B ↔
      ∀ Ψ : Plane → E, MemLp Ψ 2 (volume.restrict (openSquare z l)) → posNorm s z l Ψ ≤ 1 →
        ⨍ x in openSquare z l, ⟪G x, Ψ x⟫ ≤ B := by
  simp only [negNorm, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hB]

lemma avgNorm_le_posNorm [NormedSpace ℝ E] (s : ℝ) (Ψ : Plane → E) :
    avgNorm 2 z l Ψ ≤ posNorm s z l Ψ := by
  calc avgNorm 2 z l Ψ = (avgNorm 2 z l Ψ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow le_self_add (by norm_num)

/-- The dual norm of a field in `L²` is finite. -/
theorem negNorm_le_avgNorm [InnerProductSpace ℝ E] (hl : 0 < l) (s : ℝ) {G : Plane → E}
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) : negNorm s z l G ≤ avgNorm 2 z l G := by
  refine iSup_le fun Ψ => iSup_le fun hΨ => iSup_le fun h => ?_
  rw [setAverage_eq_integral]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hG' := (memLp_squareMeasure_iff hl).2 hG
  have hΨ' := (memLp_squareMeasure_iff hl).2 hΨ
  have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := squareMeasure z l)
    hG'.aestronglyMeasurable.norm hΨ'.aestronglyMeasurable.norm
  calc ∫⁻ x, ‖⟪G x, Ψ x⟫‖ₑ ∂squareMeasure z l
      ≤ ∫⁻ x, ‖‖G x‖ • ‖Ψ x‖‖ₑ ∂squareMeasure z l := by
        refine lintegral_mono fun x => ?_
        rw [smul_eq_mul, enorm_mul, enorm_norm, enorm_norm]
        exact enorm_inner_le_enorm _ _
    _ = eLpNorm ((fun x => ‖G x‖) • fun x => ‖Ψ x‖) 1 (squareMeasure z l) := by
        rw [eLpNorm_one_eq_lintegral_enorm
          (hG'.aestronglyMeasurable.norm.smul hΨ'.aestronglyMeasurable.norm)]
        rfl
    _ ≤ eLpNorm (fun x => ‖G x‖) 2 (squareMeasure z l) *
          eLpNorm (fun x => ‖Ψ x‖) 2 (squareMeasure z l) := this
    _ ≤ avgNorm 2 z l G * 1 := by
        rw [eLpNorm_norm _ hG'.aestronglyMeasurable, eLpNorm_norm _ hΨ'.aestronglyMeasurable]
        exact mul_le_mul' le_rfl ((avgNorm_le_posNorm s Ψ).trans h)
    _ = _ := mul_one _

lemma avgNorm_const_smul [NormedSpace ℝ E] (p : ℝ≥0∞) (c : ℝ) (f : Plane → E) :
    avgNorm p z l (fun x => c • f x) = ‖c‖ₑ * avgNorm p z l f := by
  have h := eLpNorm_const_smul c f p (squareMeasure z l)
  exact h

lemma cellMean_const_smul [NormedSpace ℝ E] (i : ℕ) (c : ℝ) (f : Plane → E) (x : Plane) :
    cellMean z l i (fun x => c • f x) x = c • cellMean z l i f x := by
  rw [cellMean, cellMean, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hx : x ∈ cell z l i k
  · rw [indicator_of_mem hx, indicator_of_mem hx, average, average, integral_smul]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

lemma posNorm_const_smul [NormedSpace ℝ E] (s c : ℝ) (Ψ : Plane → E) :
    posNorm s z l (fun x => c • Ψ x) = ‖c‖ₑ * posNorm s z l Ψ := by
  have h : fracSq s z l (fun x => c • Ψ x) = ‖c‖ₑ ^ 2 * fracSq s z l Ψ := by
    rw [fracSq, fracSq, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp_rw [cellMean_const_smul, ← smul_sub]
    rw [avgNorm_const_smul 2 c]
    ring
  rw [posNorm, posNorm, avgNorm_const_smul 2 c, h, mul_pow, ← mul_add,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The duality of `P_s` and `N_s`, for all fields. -/
theorem pairing_le [InnerProductSpace ℝ E] (hl : 0 < l) (s : ℝ) {G Ψ : Plane → E}
    (hΨ : posNorm s z l Ψ ≠ ∞) :
    ENNReal.ofReal (⨍ x in openSquare z l, ⟪G x, Ψ x⟫) ≤ negNorm s z l G * posNorm s z l Ψ := by
  have hm : MemLp Ψ 2 (squareMeasure z l) := (avgNorm_le_posNorm s Ψ).trans_lt hΨ.lt_top
  rcases eq_or_ne (posNorm s z l Ψ) 0 with h0 | h0
  · have h1 : eLpNorm Ψ 2 (squareMeasure z l) = 0 :=
      le_antisymm ((avgNorm_le_posNorm s Ψ).trans h0.le) zero_le
    rw [eLpNorm_eq_zero_iff (by norm_num)] at h1
    rw [setAverage_eq_integral, integral_eq_zero_of_ae]
    · simp
    · filter_upwards [h1] with x hx
      simp [hx]
  have ht : 0 < (posNorm s z l Ψ).toReal := ENNReal.toReal_pos h0 hΨ
  have h2 : ENNReal.ofReal (⨍ x in openSquare z l, ⟪G x, (posNorm s z l Ψ).toReal⁻¹ • Ψ x⟫) ≤
      negNorm s z l G := by
    refine le_iSup_of_le (fun x => (posNorm s z l Ψ).toReal⁻¹ • Ψ x) (le_iSup_of_le
      (((memLp_squareMeasure_iff hl).1 hm).const_smul _) (le_iSup_of_le ?_ le_rfl))
    rw [posNorm_const_smul s, Real.enorm_eq_ofReal (inv_nonneg.2 ht.le),
      ENNReal.ofReal_inv_of_pos ht, ENNReal.ofReal_toReal hΨ, ENNReal.inv_mul_cancel h0 hΨ]
  simp_rw [inner_smul_right] at h2
  rw [average, integral_const_mul, ENNReal.ofReal_mul (inv_nonneg.2 ht.le),
    ENNReal.ofReal_inv_of_pos ht, ENNReal.ofReal_toReal hΨ] at h2
  calc _ = posNorm s z l Ψ * ((posNorm s z l Ψ)⁻¹ *
          ENNReal.ofReal (⨍ x in openSquare z l, ⟪G x, Ψ x⟫)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hΨ, one_mul]
    _ ≤ posNorm s z l Ψ * negNorm s z l G := by gcongr; exact h2
    _ = _ := mul_comm _ _

/-! ### Bounds of the Hölder norm in the form of inequalities -/

theorem holderNorm_bounds {α K : ℝ} (hl : 0 < l) (hK : 0 ≤ K) {f : Plane → E}
    (h : holderNorm α z l f ≤ ENNReal.ofReal K) :
    (∀ x ∈ openSquare z l, ‖f x‖ ≤ K) ∧
      ∀ x ∈ openSquare z l, ∀ y ∈ openSquare z l, ‖f x - f y‖ ≤ K * (‖x - y‖ / l) ^ α := by
  constructor
  · intro x hx
    have h1 := (le_iSup₂ (f := fun x (_ : x ∈ openSquare z l) => ‖f x‖ₑ) x hx).trans
      (le_self_add.trans h)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hK] at h1
  · intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · simpa using by positivity
    have h1 : ENNReal.ofReal (l ^ α) * (‖f x - f y‖ₑ / ‖x - y‖ₑ ^ α) ≤ ENNReal.ofReal K := by
      refine le_trans ?_ (le_add_self.trans h)
      gcongr
      refine le_trans ?_ (le_iSup₂ (f := fun x (_ : x ∈ openSquare z l) =>
        ⨆ y ∈ openSquare z l, ‖f x - f y‖ₑ / ‖x - y‖ₑ ^ α) x hx)
      exact le_iSup₂ (f := fun y (_ : y ∈ openSquare z l) => ‖f x - f y‖ₑ / ‖x - y‖ₑ ^ α) y hy
    have h0 : 0 < ‖x - y‖ := by simpa [sub_eq_zero] using hxy
    have hd : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos h0 _
    rw [← ofReal_norm, ← ofReal_norm (x - y), ENNReal.ofReal_rpow_of_pos h0,
      ← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff hK] at h1
    rw [Real.div_rpow h0.le hl.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [← mul_div_assoc, div_le_iff₀ hd] at h1
    linarith

end PlanarDrift.Norms
