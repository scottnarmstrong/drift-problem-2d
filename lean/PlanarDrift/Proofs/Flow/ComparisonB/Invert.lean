module

public import PlanarDrift.Proofs.Flow.ComparisonB.FreeSol
public import PlanarDrift.Proofs.Flow.Space.Injective
public import PlanarDrift.Proofs.Flow.Series.Weights
public import PlanarDrift.Proofs.Model.Resolvent.Equation
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.Pi.Interval
public import PlanarDrift.Proofs.Process.Particle.Laplace

/-! For `Flow.Close.Stmt`, §7.7: the free bond inverts `1-γ𝖧`. If `w` is bounded and
`g = w - γ𝖧w`, then `w = g + γGg`, and the data of `w` are the sums of `R (z-z')` applied to the
sources `ω g(· + z')`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowClose

/-- A sum of data is determined by the sums of the functions at the points. -/
theorem hasSum_of_pointwise {ι : Type*} [Countable ι] {l : ℝ} (hl : 0 < l) {u : ι → LocalSpace l}
    (hu : Summable u) {h : ι → Plane → ℝ} {W : LocalSpace l}
    (h1 : ∀ i, (u i).fn =ᵐ[volume.restrict (openSquare 0 l)] h i)
    (h2 : ∀ᵐ y ∂volume.restrict (openSquare 0 l), HasSum (fun i => h i y) (W.fn y)) :
    HasSum u W := by
  have hT := hu.hasSum
  suffices e : ∑' i, u i = W by rwa [e] at hT
  refine (Flow.SpaceBasic.proof.1 l hl).1 _ _ ?_
  have h3 := (FlowSpace.dataL2 hl).hasSum hT
  have h4 := (tendstoInMeasure_of_tendsto_Lp h3)
  obtain ⟨ns, hns, h5⟩ := h4.exists_seq_tendsto_ae'
  have h6 : ∀ s : Finset ι, ∀ᵐ x ∂(volume : Measure Plane),
      (∑ i ∈ s, FlowSpace.dataL2 hl (u i) : Lp ℝ 2 (volume : Measure Plane)) x =
        ∑ i ∈ s, (u i).fn x := fun s => by
    have k1 := Lp.coeFn_finsetSum s fun i => FlowSpace.dataL2 hl (u i)
    have k2 : ∀ᵐ x ∂(volume : Measure Plane), ∀ i, FlowSpace.dataL2 hl (u i) x = (u i).fn x :=
      ae_all_iff.2 fun i => FlowSpace.dataL2_ae hl (u i)
    filter_upwards [k1, k2] with x a1 a2
    rw [a1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => a2 i
  have h7 : ∀ᵐ x ∂(volume : Measure Plane), ∀ n,
      (∑ i ∈ ns n, FlowSpace.dataL2 hl (u i) : Lp ℝ 2 (volume : Measure Plane)) x =
        ∑ i ∈ ns n, (u i).fn x := ae_all_iff.2 fun n => h6 _
  filter_upwards [ae_restrict_of_ae h5, ae_restrict_of_ae h7,
    ae_restrict_of_ae (FlowSpace.dataL2_ae hl (∑' i, u i)), h2, ae_all_iff.2 h1]
    with x a1 a2 a3 a4 a5
  rw [← a3]
  refine tendsto_nhds_unique a1 ?_
  simp only [a2, a5]
  exact a4.comp hns

/-- Only finitely many windows are not zero at a point. -/
theorem finite_window {ω : Plane → ℝ} (hω : IsWindow ω) (x : Plane) :
    (Function.support fun k : Fin 2 → ℤ => ω (x - latticePoint k)).Finite := by
  refine (Set.finite_Icc (fun i => ⌊x i⌋ - 1 : Fin 2 → ℤ) fun i => ⌈x i⌉ + 1).subset fun k hk => ?_
  have h1 : x - latticePoint k ∈ openSquare 0 2 := by
    by_contra h
    exact hk (hω.test.eq_zero_of_notMem h)
  have h2 : ∀ i, |x i - k i| < 1 := fun i => by simpa [latticePoint] using h1 i
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h3 : ((⌊x i⌋ - 1 : ℤ) : ℝ) < k i + 1 := by
      push_cast; linarith [Int.floor_le (x i), (abs_lt.1 (h2 i)).2]
    have h4 : (⌊x i⌋ - 1 : ℤ) < k i + 1 := by exact_mod_cast h3
    show ⌊x i⌋ - 1 ≤ k i
    omega
  · have h3 : (k i : ℝ) < ((⌈x i⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith [Int.le_ceil (x i), (abs_lt.1 (h2 i)).1]
    have h4 : k i < ⌈x i⌉ + 1 := by exact_mod_cast h3
    show k i ≤ ⌈x i⌉ + 1
    omega

theorem hasSum_window {ω : Plane → ℝ} (hω : IsWindow ω) (x : Plane) :
    HasSum (fun k : Fin 2 → ℤ => ω (x - latticePoint k)) 1 := by
  have h := finite_window hω x
  rw [← hω.sum x, finsum_eq_sum _ h]
  exact hasSum_sum_of_ne_finset_zero fun k hk => by
    simpa using hk

variable {σ K : ℝ}

theorem abs_freeMean_le {r : ℝ} (hr : 0 < r) {w : Plane → ℝ} {c : ℝ} (hc : ∀ x, |w x| ≤ c)
    (x : Plane) : |resolventMean 0 0 r w x| ≤ c := by
  have := KilledB.isProbabilityMeasure_resolventLaw (η := 0) (b := 0) Resolvent.Law.proof hr
    measurable_zero (by simp) x
  have h := norm_integral_le_of_norm_le_const (μ := resolventLaw 0 0 r x) (f := w)
    (.of_forall hc)
  rw [probReal_univ, mul_one] at h
  exact h

/-- `w = g + γGg` for `g = w - γ𝖧w`, §7.6. -/
theorem free_inverse (hσ : 0 < σ) (hK : 1 ≤ K) {w : Plane → ℝ} (hw : Measurable w) {c : ℝ}
    (hc : ∀ x, |w x| ≤ c) (x : Plane) :
    w x = (w x - (1 - (K ^ 2)⁻¹) * resolventMean 0 0 (√σ) w x) + (1 - (K ^ 2)⁻¹) *
      ∫ y, σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) (x - y) *
        (w y - (1 - (K ^ 2)⁻¹) * resolventMean 0 0 (√σ) w y) := by
  have hs : 0 < √σ := Real.sqrt_pos.2 hσ
  have hK0 : 0 < K := by linarith
  set s := √σ with hsd
  have hss : s ^ 2 = σ := Real.sq_sqrt hσ.le
  have hr : 0 < K * s := by positivity
  have hsr : s ≤ K * s := le_mul_of_one_le_left hs.le hK
  have hrr : ((K * s) ^ 2)⁻¹ = (K ^ 2)⁻¹ / σ := by rw [mul_pow, hss, mul_inv, div_eq_mul_inv]
  have ht : s ^ 2 / (K * s) ^ 2 = (K ^ 2)⁻¹ := by field_simp
  have hγ : 0 ≤ 1 - (K ^ 2)⁻¹ := by
    have := inv_le_one_of_one_le₀ (one_le_pow₀ hK : 1 ≤ K ^ 2); linarith
  have p1 := fun x => KilledB.isProbabilityMeasure_resolventLaw (η := 0) (b := 0)
    Resolvent.Law.proof hr measurable_zero (by simp) x
  have p2 := fun x => KilledB.isProbabilityMeasure_resolventLaw (η := 0) (b := 0)
    Resolvent.Law.proof hs measurable_zero (by simp) x
  have hHm : StronglyMeasurable (resolventMean 0 0 s w) := aesm_freeMean 0 s hw
  have hHb := fun y => abs_freeMean_le hs hc y
  have i1 : Integrable w (resolventLaw 0 0 (K * s) x) :=
    .of_bound hw.aestronglyMeasurable c (.of_forall hc)
  have i1' : Integrable w (resolventLaw 0 0 s x) :=
    .of_bound hw.aestronglyMeasurable c (.of_forall hc)
  have i2 : Integrable (resolventMean 0 0 s w) (resolventLaw 0 0 (K * s) x) :=
    .of_bound hHm.aestronglyMeasurable c (.of_forall hHb)
  -- the resolvent equation
  have hlaw : Measurable (resolventLaw 0 0 s) := by
    obtain ⟨C, c, -, H⟩ := Resolvent.Law.proof 0
    exact (H 0 s 0 le_rfl hs (by simp) measurable_zero (by simp)).1
  have hE := (Resolvent.Equation.proof 0 (K * s) s 0 le_rfl hs hsr measurable_zero (by simp) x).2
  let κ : ProbabilityTheory.Kernel Plane Plane := ⟨resolventLaw 0 0 s, hlaw⟩
  have hκ : ProbabilityTheory.IsMarkovKernel κ := ⟨p2⟩
  have hpb : IsProbabilityMeasure ((resolventLaw 0 0 (K * s) x).bind (resolventLaw 0 0 s)) :=
    isProbabilityMeasure_bind hlaw.aemeasurable (.of_forall p2)
  have hbind : ∫ y, w y ∂((resolventLaw 0 0 (K * s) x).bind (resolventLaw 0 0 s)) =
      ∫ y, resolventMean 0 0 s w y ∂resolventLaw 0 0 (K * s) x :=
    Particle.integral_bind (κ := κ) (.of_bound hw.aestronglyMeasurable c (.of_forall hc))
  have e1 : resolventMean 0 0 (K * s) w x = (K ^ 2)⁻¹ * resolventMean 0 0 s w x +
      (1 - (K ^ 2)⁻¹) * ∫ y, resolventMean 0 0 s w y ∂resolventLaw 0 0 (K * s) x := by
    conv_lhs => rw [resolventMean, hE]
    rw [integral_add_measure (i1'.smul_measure ENNReal.ofReal_ne_top)
      (Integrable.smul_measure (.of_bound hw.aestronglyMeasurable c (.of_forall hc))
        ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure, hbind, ht,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hγ, smul_eq_mul, smul_eq_mul]
    rfl
  have e2 : ∫ y, σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) (x - y) *
      (w y - (1 - (K ^ 2)⁻¹) * resolventMean 0 0 s w y) = resolventMean 0 0 s w x := by
    have h1 := freeMean_eq 0 (K * s) (fun y => w y - (1 - (K ^ 2)⁻¹) * resolventMean 0 0 s w y) x
    rw [hrr] at h1
    have h2 : resolventMean 0 0 (K * s) (fun y => w y - (1 - (K ^ 2)⁻¹) *
        resolventMean 0 0 s w y) x = (K ^ 2)⁻¹ * resolventMean 0 0 s w x := by
      rw [resolventMean, integral_sub i1 (i2.const_mul _), integral_const_mul]
      have : ∫ y, w y ∂resolventLaw 0 0 (K * s) x = resolventMean 0 0 (K * s) w x := rfl
      rw [this, e1]; ring
    rw [h2] at h1
    have h3 : ∀ y, σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) (x - y) *
        (w y - (1 - (K ^ 2)⁻¹) * resolventMean 0 0 s w y) = K ^ 2 * ((K ^ 2)⁻¹ / σ *
          yukawa ((K ^ 2)⁻¹ / σ) (x - y) * (w y - (1 - (K ^ 2)⁻¹) * resolventMean 0 0 s w y)) :=
      fun y => by field_simp
    simp only [h3]
    rw [integral_const_mul, ← h1]
    field_simp
  rw [e2]; ring

/-- The data of `w` are the sums over the sources `ω (w - γ𝖧w)(· + z')`. -/
theorem hasSum_free {ω : Plane → ℝ} (hω : IsWindow ω) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} (hσ : 0 < σ) (hK : 1 ≤ K)
    (hR : IsFreeBond σ K ℓ R) {w : Plane → ℝ} (hw : Measurable w) {c : ℝ}
    (hc : ∀ x, |w x| ≤ c) {S : (Fin 2 → ℤ) → SourceSpace}
    (hS : ∀ z, (S z).fn =ᵐ[volume] fun x => ω x * (w (x + latticePoint z) -
      (1 - (K ^ 2)⁻¹) * resolventMean 0 0 (√σ) w (x + latticePoint z))) (z : Fin 2 → ℤ)
    (hs : Summable fun z' => R (z - z') (S z')) {W : LocalSpace ℓ}
    (hW : W.fn =ᵐ[volume.restrict (openSquare 0 ℓ)] fun y => w (y + latticePoint z)) :
    HasSum (fun z' => R (z - z') (S z')) W := by
  have hsσ : 0 < √σ := Real.sqrt_pos.2 hσ
  set γ := 1 - (K ^ 2)⁻¹ with hγd
  have hK2 : 0 < (K ^ 2)⁻¹ := by positivity
  have hγ : 0 ≤ γ := by
    have := inv_le_one_of_one_le₀ (one_le_pow₀ hK : 1 ≤ K ^ 2); linarith
  have hγ1 : γ ≤ 1 := by linarith
  set g : Plane → ℝ := fun x => w x - γ * resolventMean 0 0 (√σ) w x with hg
  have hgm : Measurable g := hw.sub ((aesm_freeMean 0 _ hw).measurable.const_mul _)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hgb : ∀ x, |g x| ≤ 2 * c := fun x => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hγ]
    have := abs_freeMean_le hsσ hc x
    have h2 := mul_le_mul hγ1 this (abs_nonneg _) zero_le_one
    linarith [hc x]
  set k : Plane → ℝ := fun x => σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) x with hk
  have hθ : 0 < (K ^ 2)⁻¹ / σ := by positivity
  have hki : Integrable k := (Kernels.integrable_yukawa hθ).const_mul _
  have hk0 : ∀ x, 0 ≤ k x := fun x => mul_nonneg (by positivity) (Kernels.yukawa_nonneg _ _)
  have hkm : Measurable k := (Res.measurable_yukawa _).const_mul _
  have hωm : Measurable ω := hω.test.contDiff.continuous.measurable
  refine hasSum_of_pointwise (by exact_mod_cast hℓ) hs
    (h := fun z' y => ω (y + latticePoint z - latticePoint z') * g (y + latticePoint z) +
      γ * ∫ y', k (y + latticePoint z - y') * (ω (y' - latticePoint z') * g y')) (fun z' => ?_) ?_
  · refine (hR (z - z') (S z')).trans ?_
    have h1 : ∀ᵐ y ∂(volume : Measure Plane), (S z').fn (y + latticePoint (z - z')) =
        ω (y + latticePoint (z - z')) * g (y + latticePoint (z - z') + latticePoint z') :=
      (measurePreserving_add_right volume _).quasiMeasurePreserving.ae (hS z')
    filter_upwards [ae_restrict_of_ae h1] with y hy
    have e1 : y + latticePoint (z - z') = y + latticePoint z - latticePoint z' := by
      rw [FlowSeries.latticePoint_sub]; abel
    rw [hy, e1, sub_add_cancel]
    congr 2
    rw [← integral_sub_right_eq_self _ (latticePoint z')]
    have h2 : ∀ᵐ y' ∂(volume : Measure Plane), (S z').fn (y' - latticePoint z') =
        ω (y' - latticePoint z') * g (y' - latticePoint z' + latticePoint z') :=
      (measurePreserving_sub_right volume _).quasiMeasurePreserving.ae (hS z')
    refine integral_congr_ae ?_
    filter_upwards [h2] with y' hy'
    rw [hy', sub_add_cancel, hk]
    simp only
    congr 3
    abel
  · filter_upwards [hW] with y hy
    set x := y + latticePoint z with hx
    rw [hy, free_inverse hσ hK hw hc x]
    refine HasSum.add ?_ (HasSum.mul_left _ ?_)
    · simpa using (hasSum_window hω x).mul_right (g x)
    · have hkx : Integrable fun a => k (x - a) := hki.comp_sub_left x
      refine hasSum_integral_of_dominated_convergence
        (bound := fun z' a => ω (a - latticePoint z') * (k (x - a) * (2 * c))) (fun z' => ?_)
        (fun z' => .of_forall fun a => ?_) (.of_forall fun a =>
          ((hasSum_window hω a).mul_right _).summable) ?_ (.of_forall fun a => ?_)
      · exact ((hkm.comp (measurable_const.sub measurable_id)).mul
          ((hωm.comp (measurable_id.sub_const _)).mul hgm)).aestronglyMeasurable
      · change |k (x - a) * (ω (a - latticePoint z') * g a)| ≤ _
        rw [abs_mul (k (x - a)), abs_mul (ω _), abs_of_nonneg (hk0 _), abs_of_nonneg (hω.nonneg _)]
        have h1 := mul_le_mul_of_nonneg_left (hgb a) (mul_nonneg (hk0 (x - a))
          (hω.nonneg (a - latticePoint z')))
        calc _ = k (x - a) * ω (a - latticePoint z') * |g a| := by ring
          _ ≤ _ := h1
          _ = _ := by ring
      · have e : (fun a => ∑' z', ω (a - latticePoint z') * (k (x - a) * (2 * c))) =
            fun a => k (x - a) * (2 * c) := funext fun a => by
          rw [((hasSum_window hω a).mul_right _).tsum_eq, one_mul]
        rw [e]
        exact hkx.mul_const _
      · have h1 := ((hasSum_window hω a).mul_right (g a)).mul_left (k (x - a))
        rwa [one_mul] at h1

end PlanarDrift.FlowClose
