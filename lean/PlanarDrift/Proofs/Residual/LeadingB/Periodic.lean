module

public import PlanarDrift.Proofs.Bg.Mean.Cells
public import PlanarDrift.Proofs.Residual.LeadingB.Cell
import PlanarDrift.Proofs.Flow.Bonds.Weights

/-! Integrals of periodic functions for §11.4 and §11.4. If `∑_k f(·-k) = c`, then the integral of
`f m` over the plane, for a periodic `m`, is `c` times the integral over a cell ("it turns the
integral over the plane into one over a period"). The integral of a periodic field with mean zero
against a smooth field is bounded by the second derivatives of the latter, without a periodic
Poisson equation. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.LeadingB

/-- The unfolding of an integral over the plane. -/
lemma integral_unfold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → ℝ}
    (hf : Continuous f) {ρ : ℝ} (hρ : ∀ x, f x ≠ 0 → ‖x‖ ≤ ρ) {c : ℝ}
    (hc : ∀ x, ∑ᶠ k : Fin 2 → ℤ, f (x - latticePoint k) = c) {m : Plane → E}
    (hm : LocallyIntegrable m volume) (hper : ∀ k : Fin 2 → ℤ, ∀ x, m (x + latticePoint k) = m x) :
    ∫ x, f x • m x = c • ∫ x in unitCell, m x := by
  have hcs : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Plane) ρ) fun x hx => by
      by_contra h
      exact hx (by simpa using hρ x h)
  have hi : Integrable fun x => f x • m x := hm.integrable_smul_left_of_hasCompactSupport hf hcs
  set s := near 0 (ρ + 2) with hs
  have h0 : ∀ x ∈ unitCell, ∀ k ∉ s, f (x + latticePoint k) = 0 := by
    intro x hx k hk
    by_contra h
    refine hk (mem_near.2 fun i => ?_)
    have h1 := hρ _ h
    have h2 := BgMean.norm_le_of_mem_unitCell hx
    have h3 : ‖latticePoint k‖ ≤ ρ + 2 := by
      calc _ = ‖(x + latticePoint k) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h2)
    simpa using (FlowBonds.abs_int_le k i).trans h3
  have h1 : ∀ x ∈ unitCell, ∑ k ∈ s, f (x + latticePoint k) = c := by
    intro x hx
    rw [← hc x, ← finsum_comp_equiv (Equiv.neg (Fin 2 → ℤ))]
    simp only [Equiv.neg_apply, FlowBonds.latticePoint_neg, sub_neg_eq_add]
    refine (finsum_eq_sum_of_support_subset _ fun k hk => ?_).symm
    by_contra h
    exact hk (h0 x hx k h)
  have h2 := hasSum_integral_iUnion (f := fun x => f x • m x) (μ := volume)
    BgMean.measurableSet_cellAt BgMean.pairwise_disjoint_cellAt (by
      rw [BgMean.iUnion_cellAt]; exact hi.integrableOn)
  rw [BgMean.iUnion_cellAt, setIntegral_univ] at h2
  have h3 (k : Fin 2 → ℤ) : ∫ x in BgMean.cellAt k, f x • m x =
      ∫ x in unitCell, f (x + latticePoint k) • m x := by
    rw [BgMean.setIntegral_cellAt_eq]
    simp only [hper]
  simp only [h3] at h2
  have h4 : ∀ k ∉ s, ∫ x in unitCell, f (x + latticePoint k) • m x = 0 := fun k hk =>
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [h0 x hx k hk, zero_smul]
  rw [h2.unique (hasSum_sum_of_ne_finset_zero h4), ← integral_smul, ← integral_finsetSum]
  · refine setIntegral_congr_fun BgMean.measurableSet_unitCell fun x hx => ?_
    simp only [← Finset.sum_smul, h1 x hx]
  · intro k _
    have hb : LocallyIntegrable (fun x => f (x + latticePoint k) • m x) volume :=
      hm.continuous_smul (hf.comp (by fun_prop))
    exact BgMean.integrableOn_unitCell hb

/-! ### The averaging kernel -/

/-- An even kernel whose translates sum to one: `(ω + ω(-·))/2`. -/
noncomputable def evenKernel (ω : Plane → ℝ) (x : Plane) : ℝ := (ω x + ω (-x)) / 2

variable {ω : Plane → ℝ}

lemma continuous_profile (h : IsLatticeProfile ω) : Continuous ω := h.test.contDiff.continuous

lemma norm_le_of_profile (h : IsLatticeProfile ω) {x : Plane} (hx : ω x ≠ 0) : ‖x‖ ≤ 2 := by
  have h1 := h.test.support (subset_tsupport _ hx)
  have a (i : Fin 2) : ‖x i‖ ^ 2 ≤ 1 := by
    have h2 : |x i| < 1 := by simpa using h1 i
    rw [Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) h2.le
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by norm_num)]
  linarith [a 0, a 1]

lemma norm_le_of_evenKernel (h : IsLatticeProfile ω) {x : Plane} (hx : evenKernel ω x ≠ 0) :
    ‖x‖ ≤ 2 := by
  by_cases h1 : ω x = 0
  · by_cases h2 : ω (-x) = 0
    · exact absurd (by simp [evenKernel, h1, h2]) hx
    · simpa using norm_le_of_profile h h2
  · exact norm_le_of_profile h h1

lemma continuous_evenKernel (h : IsLatticeProfile ω) : Continuous (evenKernel ω) :=
  ((continuous_profile h).add ((continuous_profile h).comp continuous_neg)).div_const 2

lemma finite_support_translate {f : Plane → ℝ} {ρ : ℝ} (hρ : ∀ x, f x ≠ 0 → ‖x‖ ≤ ρ) (x : Plane) :
    (Function.support fun k : Fin 2 → ℤ => f (x - latticePoint k)).Finite := by
  refine (near x ρ).finite_toSet.subset fun k hk => mem_near.2 fun i => ?_
  have h1 := (PiLp.norm_apply_le (x - latticePoint k) i).trans (hρ _ hk)
  rw [abs_sub_comm]
  simpa [latticePoint] using h1

lemma evenKernel_sum (h : IsLatticeProfile ω) (x : Plane) :
    ∑ᶠ k : Fin 2 → ℤ, evenKernel ω (x - latticePoint k) = 1 := by
  have h1 := h.sum_eq_one x
  have h2 : ∑ᶠ k : Fin 2 → ℤ, ω (-(x - latticePoint k)) = 1 := by
    rw [← h.sum_eq_one (-x), ← finsum_comp_equiv (Equiv.neg (Fin 2 → ℤ))]
    refine finsum_congr fun k => ?_
    simp only [Equiv.neg_apply, FlowBonds.latticePoint_neg]
    congr 1; abel
  have f1 := finite_support_translate (f := ω) (fun y => norm_le_of_profile h) x
  have f2 := finite_support_translate (f := fun y => ω (-y))
    (fun y hy => by simpa using norm_le_of_profile h hy) x
  unfold evenKernel
  simp only [div_eq_mul_inv]
  rw [← finsum_mul, finsum_add_distrib f1 f2, h1, h2]
  norm_num

lemma evenKernel_nonneg (h : IsLatticeProfile ω) (x : Plane) : 0 ≤ evenKernel ω x :=
  div_nonneg (add_nonneg (h.nonneg _) (h.nonneg _)) (by norm_num)

lemma evenKernel_neg (x : Plane) : evenKernel ω (-x) = evenKernel ω x := by
  simp only [evenKernel, neg_neg, add_comm]

/-- Convolution of a periodic odd field with the kernel gives zero. -/
lemma integral_evenKernel_smul (h : IsLatticeProfile ω) {F : Plane → Plane} (hF : Continuous F)
    (hper : ∀ k : Fin 2 → ℤ, ∀ x, F (x + latticePoint k) = F x) (hodd : ∀ x, F (-x) = -F x)
    (y : Plane) : ∫ s, evenKernel ω s • F (y - s) = 0 := by
  have h1 (y : Plane) : ∫ s, evenKernel ω s • F (y - s) = ∫ x in unitCell, F x := by
    have e : ∫ s, evenKernel ω s • F (y - s) = ∫ s, evenKernel ω (s - y) • F s := by
      rw [← integral_sub_left_eq_self _ volume y]
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only [sub_sub_cancel]
      rw [← evenKernel_neg, neg_sub]
    rw [e, integral_unfold (f := fun s => evenKernel ω (s - y)) (ρ := 2 + ‖y‖) (c := 1)
      ((continuous_evenKernel h).comp (by fun_prop)) (fun x hx => ?_) (fun x => ?_)
      hF.locallyIntegrable hper, one_smul]
    · have := norm_le_of_evenKernel h hx
      have h2 := norm_sub_norm_le x y
      linarith
    · rw [← evenKernel_sum h (x - y)]
      refine finsum_congr fun k => ?_
      congr 1; abel
  have h2 : ∫ s, evenKernel ω s • F (0 - s) = -∫ s, evenKernel ω s • F (0 - s) := by
    conv_lhs => rw [← integral_neg_eq_self]
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [evenKernel_neg, sub_neg_eq_add, zero_add, zero_sub, hodd, smul_neg, neg_neg]
  rw [h1 y, ← h1 0]
  have h3 : (2 : ℝ) • ∫ s, evenKernel ω s • F (0 - s) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h2]; exact add_neg_cancel _
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

lemma integral_evenKernel (h : IsLatticeProfile ω) : ∫ s, evenKernel ω s = 1 := by
  have := integral_unfold (continuous_evenKernel h) (fun x => norm_le_of_evenKernel h)
    (evenKernel_sum h) (m := fun _ => (1 : ℝ)) continuous_const.locallyIntegrable
    (fun _ _ => rfl)
  simpa [BgMean.volume_real_unitCell] using this

end PlanarDrift.LeadingB
