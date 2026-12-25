module

public import PlanarDrift.Proofs.Bg.Kernels.YukawaConv
public import PlanarDrift.Proofs.Bg.Mean.Cells

/-! The operator `T = (1-Δ)⁻¹` is a contraction on the bounded `ℤ²`-periodic functions with mean
zero, for the supremum norm: its kernel is bounded from below near the origin, and a constant
kernel on the unit cell annihilates these functions. For `Bg.PeriodicPoisson` (§5.1). -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.Harmonic

/-- The convolution with the kernel of `(1-Δ)⁻¹`. -/
@[expose] noncomputable def resolve (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, yukawa 1 (x - y) * f y

/-- Bounded measurable periodic functions with mean zero. -/
structure PerMeanZero (f : Plane → ℝ) (B : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, |f x| ≤ B
  per : ∀ x (k : Fin 2 → ℤ), f (x + latticePoint k) = f x
  mean : ∫ x in unitCell, f x = 0

theorem exists_lower_bound : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
    ∀ z : Plane, ‖z‖ ≤ 4 → z ≠ 0 → c ≤ yukawa 1 z := by
  set c₀ : ℝ := Real.exp (-2) * ((8 * Real.pi)⁻¹ * Real.exp (-4)) with hc₀
  have hπ := Real.pi_pos
  refine ⟨min c₀ (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _,
    fun z hz hz0 => (min_le_left _ _).trans ?_⟩
  have hi := Kernels.integrableOn_yukawa one_pos hz0
  have h1 : ∫ t in Ioc (1 : ℝ) 2, Real.exp (-(1 * t)) * heat t z ≤ yukawa 1 z := by
    refine setIntegral_mono_set hi ?_ (.of_forall fun t ht => zero_lt_one.trans ht.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (Kernels.heat_nonneg ht z)
  refine le_trans ?_ h1
  have h2 : ∫ _ in Ioc (1 : ℝ) 2, c₀ = c₀ := by
    simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc, smul_eq_mul]
    norm_num
  rw [← h2]
  refine setIntegral_mono_on (by simp) (hi.mono_set fun t ht => zero_lt_one.trans ht.1)
    measurableSet_Ioc fun t ht => ?_
  have ht0 : 0 < t := zero_lt_one.trans ht.1
  refine mul_le_mul (Real.exp_le_exp.2 (by linarith [ht.2])) ?_ (by positivity)
    (Real.exp_pos _).le
  refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  · exact inv_anti₀ (by positivity) (by nlinarith [ht.2])
  · rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg z, ht.1]

/-- The lattice as a group of translations. -/
private noncomputable def lat : AddSubgroup Plane :=
  (AddMonoidHom.mk' latticePoint fun a b => by
    ext i; simp [latticePoint] : (Fin 2 → ℤ) →+ Plane).range

private instance : Countable lat := by
  have : (lat : Set Plane).Countable := by
    have h : (lat : Set Plane) = range latticePoint := rfl
    rw [h]; exact countable_range _
  exact this.to_subtype

private theorem isFund : IsAddFundamentalDomain lat unitCell (volume : Measure Plane) := by
  refine IsAddFundamentalDomain.mk' BgMean.measurableSet_unitCell.nullMeasurableSet fun x => ?_
  refine ⟨⟨latticePoint fun i => -⌊x i⌋, ⟨_, rfl⟩⟩, ?_, ?_⟩
  · intro i
    change 0 ≤ (latticePoint (fun i => -⌊x i⌋) + x) i ∧ (latticePoint (fun i => -⌊x i⌋) + x) i < 1
    simp only [latticePoint, PiLp.add_apply, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
  · rintro ⟨_, k, rfl⟩ hk
    refine Subtype.ext ?_
    change latticePoint k = latticePoint fun i => -⌊x i⌋
    congr 1
    funext i
    have h1 : 0 ≤ (latticePoint k + x) i ∧ (latticePoint k + x) i < 1 := hk i
    simp only [latticePoint, PiLp.add_apply] at h1
    have h2 : ⌊x i⌋ = -k i := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [h1.1, h1.2]
    rw [h2, neg_neg]

variable {f : Plane → ℝ} {B : ℝ}

theorem PerMeanZero.integral_translate (h : PerMeanZero f B) (y : Plane) :
    ∫ x in unitCell, f (x - y) = 0 := by
  have h1 := isFund.vadd_of_comm (-y)
  have h2 := isFund.setIntegral_eq h1 (f := f) (by
    rintro ⟨_, k, rfl⟩ x
    change f (latticePoint k + x) = f x
    rw [add_comm]; exact h.per x k)
  rw [h.mean] at h2
  rw [h2, ← image_vadd]
  have h3 := (measurePreserving_add_left volume (-y)).setIntegral_image_emb
    (MeasurableEquiv.addLeft (-y)).measurableEmbedding f unitCell
  refine Eq.trans ?_ h3.symm
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [sub_eq_neg_add]

theorem PerMeanZero.nonneg (h : PerMeanZero f B) : 0 ≤ B := (abs_nonneg _).trans (h.bound 0)

theorem PerMeanZero.integrable (h : PerMeanZero f B) (x : Plane) :
    Integrable fun y => yukawa 1 (x - y) * f y :=
  ((Kernels.integrable_yukawa one_pos).comp_sub_left x).mul_bdd (c := B)
    h.meas.aestronglyMeasurable (.of_forall h.bound)

theorem resolve_eq (f : Plane → ℝ) (x : Plane) : resolve f x = ∫ y, yukawa 1 y * f (x - y) := by
  rw [resolve, ← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]

theorem PerMeanZero.resolve_per (h : PerMeanZero f B) (x : Plane) (k : Fin 2 → ℤ) :
    resolve f (x + latticePoint k) = resolve f x := by
  rw [resolve_eq, resolve_eq]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [add_sub_right_comm, h.per]

theorem PerMeanZero.resolve_mean (h : PerMeanZero f B) : ∫ x in unitCell, resolve f x = 0 := by
  have hcell : volume (unitCell) ≠ ⊤ := fun htop => by
    have := BgMean.volume_real_unitCell
    rw [measureReal_def, htop] at this
    simp at this
  have : IsFiniteMeasure (volume.restrict unitCell) := isFiniteMeasure_restrict.2 hcell
  have hi : Integrable (fun p : Plane × Plane => yukawa 1 p.2 * f (p.1 - p.2))
      ((volume.restrict unitCell).prod volume) := by
    have h1 : Integrable (fun p : Plane × Plane => (1 : ℝ) * yukawa 1 p.2)
        ((volume.restrict unitCell).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod (Kernels.integrable_yukawa one_pos)
    simp only [one_mul] at h1
    exact h1.mul_bdd (c := B) (h.meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      (.of_forall fun p => h.bound _)
  simp only [resolve_eq]
  rw [integral_integral_swap hi]
  simp only [integral_const_mul, h.integral_translate, mul_zero, integral_zero]

/-- The contraction. -/
theorem PerMeanZero.resolve {c : ℝ}
    (hc : ∀ z : Plane, ‖z‖ ≤ 4 → z ≠ 0 → c ≤ yukawa 1 z) (h : PerMeanZero f B) :
    PerMeanZero (resolve f) ((1 - c) * B) := by
  have hY := (Bg.YukawaConv.proof 1 one_pos).1 f (Harmonic.resolve f) B
    h.meas.aestronglyMeasurable (.of_forall h.bound) fun x => rfl
  refine ⟨hY.1.continuous.measurable, fun x => ?_, h.resolve_per, h.resolve_mean⟩
  -- it is enough to consider a point of the unit cell
  suffices key : ∀ x ∈ unitCell, |Harmonic.resolve f x| ≤ (1 - c) * B by
    have h1 : x + latticePoint (fun i => -⌊x i⌋) ∈ unitCell := fun i => by
      simp only [latticePoint, PiLp.add_apply, Int.cast_neg]
      exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
    rw [← h.resolve_per x fun i => -⌊x i⌋]
    exact key _ h1
  intro x hx
  have hcm := BgMean.measurableSet_unitCell
  have hcell : volume (unitCell) ≠ ⊤ := fun htop => by
    have := BgMean.volume_real_unitCell
    rw [measureReal_def, htop] at this
    simp at this
  have iK := (Kernels.integrable_yukawa one_pos).comp_sub_left x
  have i1 : Integrable (unitCell.indicator fun _ : Plane => c) :=
    (integrable_indicator_iff hcm).2 (integrableOn_const hcell)
  have i2 : Integrable fun y => unitCell.indicator (fun _ : Plane => c) y * f y :=
    i1.mul_bdd (c := B) h.meas.aestronglyMeasurable (.of_forall h.bound)
  have e0 : ∫ y, unitCell.indicator (fun _ : Plane => c) y * f y = 0 := by
    have : (fun y => unitCell.indicator (fun _ : Plane => c) y * f y) =
        unitCell.indicator fun y => c * f y := by
      funext y
      by_cases hy : y ∈ unitCell
      · simp only [indicator_of_mem hy]
      · simp only [indicator_of_notMem hy, zero_mul]
    rw [this, integral_indicator hcm, integral_const_mul, h.mean, mul_zero]
  have e1 : Harmonic.resolve f x =
      ∫ y, (yukawa 1 (x - y) - unitCell.indicator (fun _ : Plane => c) y) * f y := by
    rw [Harmonic.resolve, ← sub_zero (∫ y, yukawa 1 (x - y) * f y), ← e0,
      ← integral_sub (h.integrable x) i2]
    simp only [sub_mul]
  have e2 : ∫ y, (yukawa 1 (x - y) - unitCell.indicator (fun _ : Plane => c) y) * B =
      (1 - c) * B := by
    rw [integral_mul_const, integral_sub iK i1, integral_sub_left_eq_self (yukawa 1) volume x,
      Kernels.integral_yukawa one_pos, integral_indicator hcm, setIntegral_const,
      BgMean.volume_real_unitCell]
    simp
  rw [e1, ← e2, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((iK.sub i1).mul_const B) ?_
  have hne : ∀ᵐ y : Plane, y ≠ x := Measure.ae_ne volume x
  filter_upwards [hne] with y hy
  have h0 : 0 ≤ yukawa 1 (x - y) - unitCell.indicator (fun _ : Plane => c) y := by
    have hxy : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
    by_cases hyc : y ∈ unitCell
    · rw [indicator_of_mem hyc]
      refine sub_nonneg.2 (hc _ ((norm_sub_le x y).trans ?_) hxy)
      linarith [BgMean.norm_le_of_mem_unitCell hx, BgMean.norm_le_of_mem_unitCell hyc]
    · rw [indicator_of_notMem hyc, sub_zero]
      exact (Kernels.yukawa_pos one_pos hxy).le
  rw [norm_mul, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (h.bound y) h0

end PlanarDrift.Harmonic
