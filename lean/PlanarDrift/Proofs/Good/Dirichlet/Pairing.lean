module

public import PlanarDrift.Statements.Good.Dirichlet
public import PlanarDrift.Proofs.Good.Dirichlet.L2
public import PlanarDrift.Proofs.Bg.Whitney.Main
public import PlanarDrift.Proofs.Bg.FracNorms.Duality
public import PlanarDrift.Proofs.Elliptic.Restrict
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `Good.WhitneyPairing` (`u.s8.whitney.local`, §8.2): the sum over the Whitney
squares of the pairing of the norms of orders `-1/10` and `1/10`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace WDir

/-- The pairing of the two norms, also if the second one is infinite. -/
lemma pairing_abs {y : Plane} {l : ℝ} (hl : 0 < l) {G Ψ : Plane → Plane}
    (hG : MemLp G 2 (volume.restrict (openSquare y l)))
    (hΨ : MemLp Ψ 2 (volume.restrict (openSquare y l))) :
    ENNReal.ofReal |⨍ x in openSquare y l, ⟪G x, Ψ x⟫| ≤
      negNorm (1 / 10) y l G * posNorm (1 / 10) y l Ψ := by
  obtain ⟨C, hC⟩ := Bg.FracDuality.proof Plane (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := hC y l G hl hG
  rcases ne_or_eq (posNorm (1 / 10) y l Ψ) ∞ with hP | hP
  · exact h1 _ Ψ le_rfl hΨ hP
  rcases eq_or_ne (negNorm (1 / 10) y l G) 0 with hN | hN
  · have h3 : ∀ i, avgNorm 2 y l G ≤ avgNorm 2 y l (fun x => G x - cellMean y l i G x) :=
        fun i => by
      have h4 := NormsGrid.avgNorm_add_le (z := y) (l := l)
        (fun x => G x - cellMean y l i G x) (cellMean y l i G)
      have h5 : avgNorm 2 y l (cellMean y l i G) = 0 := by
        have := h2 i
        rwa [hN, mul_zero, nonpos_iff_eq_zero] at this
      simpa only [sub_add_cancel, h5, add_zero] using h4
    have h0 : avgNorm 2 y l G = 0 := nonpos_iff_eq_zero.1
      (ge_of_tendsto' (NormsGrid.tendsto_avgNorm_sub_cellMean hl hG) h3)
    rw [Norms.setAverage_eq_integral, hN, zero_mul]
    exact (NormsGrid.abs_integral_inner_le hl hG hΨ).trans (by rw [h0, zero_mul])
  · rw [hP, ENNReal.mul_top hN]; exact le_top

/-- The weight of `Good.WhitneyPairing.Stmt`, for the functions and not for their squares. -/
@[expose] noncomputable def wt (U : Set Plane) (x : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 48) : ℝ))

lemma wt_sq (U : Set Plane) (x : Plane) :
    wt U x ^ 2 = ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) := by
  rw [wt, ← ENNReal.ofReal_pow (Real.rpow_nonneg Metric.infDist_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul Metric.infDist_nonneg]
  norm_num

lemma measurable_wt (U : Set Plane) : Measurable (wt U) :=
  ((Metric.continuous_infDist_pt _).measurable.pow_const _).ennreal_ofReal

lemma l2_wt (U : Set Plane) (β : Plane → ℝ≥0∞) : l2 U (fun x => wt U x * β x) =
    (∫⁻ x in U, β x ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ))) ^
      (1 / 2 : ℝ) := by
  simp only [l2, mul_pow, wt_sq, mul_comm]

/-- On a Whitney square the weight is comparable to a power of the side. -/
lemma rpow_side_le {U : Set Plane} {x : Plane} {l : ℝ} (hl : 0 < l) (h1 : l ≤ Metric.infDist x Uᶜ)
    (h2 : Metric.infDist x Uᶜ ≤ 8 * l) :
    ENNReal.ofReal (l ^ (-(1 / 48) : ℝ)) ≤ 8 * wt U x := by
  have hd : 0 < Metric.infDist x Uᶜ := hl.trans_le h1
  rw [wt, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (8 * l) ^ (-(1 / 48) : ℝ) ≤ Metric.infDist x Uᶜ ^ (-(1 / 48) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hd h2 (by norm_num)
  rw [Real.mul_rpow (by norm_num) hl.le] at h3
  have h4 : (8 : ℝ)⁻¹ ≤ 8 ^ (-(1 / 48) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h5 : 0 ≤ l ^ (-(1 / 48) : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h4 h5]

end WDir

open WDir

/-- The sum over the Whitney squares. -/
theorem Good.WhitneyPairing.proof : Good.WhitneyPairing.Stmt := by
  obtain ⟨N, hN⟩ := Bg.Whitney.proof
  refine ⟨8 * (N + 1), by positivity, fun U hU hUb G Ψ α β hG hΨ hα hβ H => ?_⟩
  obtain ⟨S, hSc, hS, hSd, hS0, -, hSs⟩ := hN U hU hUb
  have := hSc.to_subtype
  have hsub : ∀ q : S, openSquare q.1.1 (2 * q.1.2) ⊆ U := fun q =>
    (Hoelder.openSquare_mono q.1.1 (by linarith [(hS q.1 q.2).1])).trans (hS q.1 q.2).2.1
  have hsub1 : ∀ q : S, openSquare q.1.1 q.1.2 ⊆ U := fun q =>
    (Hoelder.openSquare_mono q.1.1 (by linarith [(hS q.1 q.2).1])).trans (hsub q)
  have hint : Integrable (fun x => ⟪G x, Ψ x⟫) (volume.restrict U) :=
    DirichletAux.integrable_inner hG hΨ
  have hUn : (⋃ q ∈ S, openSquare q.1 q.2) = ⋃ q : S, openSquare q.1.1 q.1.2 := by
    rw [iUnion_subtype]
  have hUs : (⋃ q : S, openSquare q.1.1 q.1.2) ⊆ U := iUnion_subset hsub1
  have e1 : ∫ x in U, ⟪G x, Ψ x⟫ = ∑' q : S, ∫ x in openSquare q.1.1 q.1.2, ⟪G x, Ψ x⟫ := by
    rw [← integral_iUnion (ι := S) (s := fun q => openSquare q.1.1 q.1.2)
      (fun q => (Spaces.isOpen_openSquare _ _).measurableSet)
      (fun q q' hq => hSd q.2 q'.2 (fun h => hq (Subtype.ext h))) (hint.mono_measure
        (Measure.restrict_mono_set volume hUs))]
    refine (setIntegral_congr_set ?_).symm
    refine (LE.le.eventuallySubset hUs).antisymm ?_
    rw [hUn] at hS0
    exact (ae_le_set).2 hS0
  have e2 : ∀ q : S, ‖∫ x in openSquare q.1.1 q.1.2, ⟪G x, Ψ x⟫‖ₑ ≤
      l2 (openSquare q.1.1 (2 * q.1.2)) α *
        (8 * l2 (openSquare q.1.1 (2 * q.1.2)) (fun x => wt U x * β x)) := fun q => by
    obtain ⟨hl, h4, hd⟩ := hS q.1 q.2
    obtain ⟨a1, a2⟩ := H q.1.1 q.1.2 hl h4 hd
    have b1 := pairing_abs hl (hG.mono_measure (Measure.restrict_mono_set volume (hsub1 q)))
      (hΨ.mono_measure (Measure.restrict_mono_set volume (hsub1 q)))
    have b2 : ‖∫ x in openSquare q.1.1 q.1.2, ⟪G x, Ψ x⟫‖ₑ =
        ENNReal.ofReal q.1.2 * ENNReal.ofReal q.1.2 *
          ENNReal.ofReal |⨍ x in openSquare q.1.1 q.1.2, ⟪G x, Ψ x⟫| := by
      rw [setAverage_eq, Hoelder.volume_real_openSquare _ hl.le, smul_eq_mul, abs_mul,
        abs_of_pos (by positivity), ← ENNReal.ofReal_mul hl.le,
        ← ENNReal.ofReal_mul (by positivity),
        ← mul_assoc, ← sq, mul_inv_cancel₀ (by positivity), one_mul, Real.enorm_eq_ofReal_abs]
    have b3 : ENNReal.ofReal (q.1.2 ^ (-(1 / 48) : ℝ)) * l2 (openSquare q.1.1 (2 * q.1.2)) β ≤
        8 * l2 (openSquare q.1.1 (2 * q.1.2)) (fun x => wt U x * β x) := by
      rw [← l2_const_mul ENNReal.ofReal_ne_top, ← l2_const_mul (by simp)]
      refine l2_mono (Spaces.isOpen_openSquare _ _).measurableSet fun x hx => ?_
      rw [← mul_assoc]
      exact mul_le_mul' (rpow_side_le hl (hd x hx).1 (hd x hx).2) le_rfl
    calc _ ≤ ENNReal.ofReal q.1.2 * ENNReal.ofReal q.1.2 *
          (negNorm (1 / 10) q.1.1 q.1.2 G * posNorm (1 / 10) q.1.1 q.1.2 Ψ) := by
          rw [b2]; gcongr
      _ = (ENNReal.ofReal q.1.2 * negNorm (1 / 10) q.1.1 q.1.2 G) *
          (ENNReal.ofReal q.1.2 * posNorm (1 / 10) q.1.1 q.1.2 Ψ) := by ring
      _ ≤ (ENNReal.ofReal (q.1.2 ^ (-(1 / 48) : ℝ)) * l2 (openSquare q.1.1 (2 * q.1.2)) α) *
          l2 (openSquare q.1.1 (2 * q.1.2)) β := mul_le_mul' a1 a2
      _ = l2 (openSquare q.1.1 (2 * q.1.2)) α *
          (ENNReal.ofReal (q.1.2 ^ (-(1 / 48) : ℝ)) * l2 (openSquare q.1.1 (2 * q.1.2)) β) := by
          ring
      _ ≤ _ := mul_le_mul' le_rfl b3
  have e3 : ∀ γ : Plane → ℝ≥0∞, AEMeasurable γ (volume.restrict U) →
      (∑' q : S, l2 (openSquare q.1.1 (2 * q.1.2)) γ ^ 2) ^ (1 / 2 : ℝ) ≤
        (N : ℝ≥0∞) ^ (1 / 2 : ℝ) * l2 U γ := fun γ hγ => by
    simp only [l2_sq]
    rw [l2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow (hSs _ (hγ.pow_const 2)).2 (by norm_num)
  have hβ' : AEMeasurable (fun x => wt U x * β x) (volume.restrict U) :=
    (measurable_wt U).aemeasurable.mul hβ
  rw [← Real.enorm_eq_ofReal_abs, e1, ← l2_wt]
  calc _ ≤ ∑' q : S, ‖∫ x in openSquare q.1.1 q.1.2, ⟪G x, Ψ x⟫‖ₑ := enorm_tsum_le_tsum_enorm
    _ ≤ ∑' q : S, 8 * (l2 (openSquare q.1.1 (2 * q.1.2)) α *
        l2 (openSquare q.1.1 (2 * q.1.2)) (fun x => wt U x * β x)) :=
        ENNReal.tsum_le_tsum fun q => (e2 q).trans (by rw [mul_left_comm])
    _ ≤ 8 * (((N : ℝ≥0∞) ^ (1 / 2 : ℝ) * l2 U α) *
        ((N : ℝ≥0∞) ^ (1 / 2 : ℝ) * l2 U (fun x => wt U x * β x))) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact (tsum_mul_le_l2 _ _).trans (mul_le_mul' (e3 _ hα) (e3 _ hβ'))
    _ = 8 * ((N : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 * l2 U α * l2 U (fun x => wt U x * β x) := by ring
    _ ≤ _ := by
        rw [NormsGrid.rpow_half_sq]
        refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num)]
        simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
        gcongr
        exact le_self_add

end PlanarDrift
