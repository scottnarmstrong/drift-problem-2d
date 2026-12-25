module

public import PlanarDrift.Proofs.Flow.Bonds.FreeConv
public import PlanarDrift.Proofs.Flow.ShortBond.Integral

/-! For `Flow.ShortBond.Stmt` (Lemma 7.12, §7.6): the gradient of the kernel `yukawa m` by the
integral `expInt 0`, and the distance from the constants of a finite combination of convolutions
with such kernels, by a bound of the combination of the gradients (Young, then Poincaré). -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient

namespace PlanarDrift.FlowShort

open FlowBonds

theorem gradient_yukawa_eq {m : ℝ} (hm : 0 < m) {z : Plane} (hz : z ≠ 0) :
    ∇ (yukawa m) z =
      (-(2 * Real.pi * ‖z‖ ^ 2)⁻¹ * expInt 0 (m * (‖z‖ ^ 2 / 4))) • z := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hq : 0 < ‖z‖ ^ 2 / 4 := by positivity
  have hp := Real.pi_pos
  rw [(Kernels.gradient_yukawa hm hz).2]
  simp_rw [Kernels.gradient_heat, smul_smul]
  rw [integral_smul_const, expInt, ← integral_inversion _ hq, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  simp only [heat, pow_zero, inv_one, one_mul]
  field_simp

theorem fn_sum {l : ℝ} {ι : Type*} (s : Finset ι) (f : ι → LocalSpace l) :
    (∑ i ∈ s, f i).fn =ᵐ[volume] fun x => ∑ i ∈ s, (f i).fn x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [fn_smul 0 (0 : LocalSpace l)] with x hx
    rw [zero_smul, zero_mul] at hx
    simpa using hx
  | insert i s hi ih =>
    filter_upwards [fn_add (f i) (∑ j ∈ s, f j), ih] with x h1 h2
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h1, h2]

theorem isH1_sum {ι : Type*} (s : Finset ι) {l : ℝ} {f : ι → Plane → ℝ}
    {p : ι → Plane → Plane} (h : ∀ i, IsH1 (openSquare 0 l) (f i) (p i)) :
    IsH1 (openSquare 0 l) (∑ i ∈ s, f i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using LocalSpace.isH1_smul 0
      (LocalSpace.isH1_of_contDiff (contDiff_const (c := (1 : ℝ))) 0 l)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact LocalSpace.isH1_add (h i) ih

/-- The distance of a finite combination of convolutions from the constants. -/
theorem exists_datum_sum (hB : Flow.SpaceBasic.Stmt) : ∃ c : ℝ, 0 < c ∧ ∀ (ι : Type) [Fintype ι]
    (ℓ : ℕ) (θ b : ι → ℝ) (β : ℝ) (a : Plane) (u : SourceSpace) (w : LocalSpace ℓ),
    (∀ i, 0 < θ i) → 3 ≤ ℓ → 0 ≤ β →
    (∀ z ∈ openSquare a (ℓ + 3), z ≠ 0 → ‖∑ i, b i • ∇ (yukawa (θ i)) z‖ ≤ β * ‖z‖⁻¹) →
    (∀ᵐ y, y ∈ openSquare 0 (ℓ : ℝ) → w.fn y = ∑ i, b i * yconv (θ i) u.fn a y) →
    w.osc ≤ c * β * (ℓ : ℝ) ^ 3 * ‖u‖ := by
  obtain ⟨c, hc, h⟩ := exists_conv_le
  obtain ⟨c', hc', ho⟩ := exists_osc_le
  refine ⟨3 * c * c', by positivity, fun ι _ ℓ θ b β a u w hθ hℓ hβ hk hw => ?_⟩
  have hu := isLocalFun_source u
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hn := norm_nonneg u
  have h3 := isH1_sum Finset.univ fun i =>
    LocalSpace.isH1_smul (b i) (isH1_yconv (hθ i) hu a hℓ1)
  have e : w = LocalSpace.ofH1 h3 := by
    refine data_ext hB hℓ ?_
    filter_upwards [hw, fn_ofH1 h3] with y hy1 hy2 hy
    rw [hy1 hy, hy2, indicator_of_mem hy]
    simp
  rw [e]
  refine (ho ℓ hℓ1 _ _ h3).trans ?_
  have hp : eLpNorm (∑ i, b i • yconvGrad (θ i) u.fn a) 2
      (volume.restrict (openSquare 0 (ℓ : ℝ))) ≤
      ENNReal.ofReal (c * (0 + β) * (ℓ : ℝ) ^ 2 * (3 * ‖u‖)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine (h Plane (fun z => ∑ i, b i • ∇ (yukawa (θ i)) z) u.fn a ℓ 0 β hℓ1 le_rfl hβ
      hu.memLp.aestronglyMeasurable hu.zero (fun z hz h0 => (hk z hz h0).trans_eq (by ring)) _
      h3.gradMemLp.aestronglyMeasurable ?_).trans (mul_le_mul_right (eLpNorm_source_le u) _)
    filter_upwards [ae_restrict_of_ae
      (ae_all_iff.2 fun i => ae_integrable_yconvGrad (hθ i) hu a)] with y hy
    simp only [Finset.sum_apply, Pi.smul_apply, yconvGrad, Finset.smul_sum]
    rw [integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_smul]
      exact integral_congr_ae (.of_forall fun y' => smul_comm (b i) (u.fn y') _)
    · exact ((hy i).smul (b i)).congr (.of_forall fun y' => smul_comm (b i) (u.fn y') _)
  calc _ ≤ c' * ℓ * (c * (0 + β) * (ℓ : ℝ) ^ 2 * (3 * ‖u‖)) := by
        gcongr
        exact l2_le (by positivity) hp
    _ = _ := by ring

end PlanarDrift.FlowShort
