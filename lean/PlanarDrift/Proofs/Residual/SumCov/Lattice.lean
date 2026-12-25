module

public import PlanarDrift.Proofs.Residual.LeadingB.Periodic
public import Mathlib.Analysis.Convolution

/-! Sums over `ℤ²` of integrals over the plane, for `u.CU.sumcov`, §11.4: "This first carries
out the sum over `z`". Also the integral over a period cell of a periodic function with the argument
multiplied by an integer: "Since `r₀` is an integer, `β` is also `ℤ²`-periodic, with the same
mean". -/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace PlanarDrift.LatticeCov

/-- The mean over a period is the same for `g(n ·)`. -/
lemma setIntegral_unitCell_smul {g : Plane → ℝ} (hg : Continuous g)
    (hper : ∀ k : Fin 2 → ℤ, ∀ x, g (x + latticePoint k) = g x) {n : ℕ} (hn : 0 < n) :
    ∫ x in unitCell, g ((n : ℝ) • x) = ∫ x in unitCell, g x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set T : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Ico 0 (n : ℤ) with hT
  have e : (n : ℝ) • unitCell = ⋃ k ∈ T, BgMean.cellAt k := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hn0.ne']
    simp only [mem_iUnion, exists_prop]
    have hi (i : Fin 2) : (((n : ℝ)⁻¹ • x) i ∈ Ico (0 : ℝ) 1) ↔ 0 ≤ x i ∧ x i < n := by
      rw [PiLp.smul_apply, smul_eq_mul, mem_Ico, inv_mul_lt_iff₀ hn0, mul_one,
        mul_nonneg_iff_of_pos_left (inv_pos.2 hn0)]
    constructor
    · intro hx
      refine ⟨fun i => ⌊x i⌋, ?_, BgMean.mem_cellAt.2 fun _ => rfl⟩
      simp only [hT, Fintype.mem_piFinset, Finset.mem_Ico]
      intro i
      obtain ⟨h1, h2⟩ := (hi i).1 (hx i)
      exact ⟨Int.floor_nonneg.2 h1, Int.floor_lt.2 (by exact_mod_cast h2)⟩
    · rintro ⟨k, hk, hx⟩ i
      simp only [hT, Fintype.mem_piFinset, Finset.mem_Ico] at hk
      have h1 := BgMean.mem_cellAt.1 hx i
      obtain ⟨h2, h3⟩ := hk i
      rw [← h1] at h2 h3
      exact (hi i).2 ⟨Int.floor_nonneg.1 h2, by exact_mod_cast Int.floor_lt.1 h3⟩
  have hcard : (T.card : ℝ) = (n : ℝ) ^ 2 := by simp [hT]
  rw [Measure.setIntegral_comp_smul_of_pos _ _ _ hn0, e,
    BgMean.setIntegral_biUnion_cellAt hg.locallyIntegrable (fun k => .of_forall (hper k)), hcard,
    finrank_euclideanSpace_fin, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

variable {a f G : Plane → ℝ} {c : Plane × Plane → ℝ} {ρ q : ℝ}

/-- The dominating function. -/
lemma integrable_majorant (ha : Integrable a) (hG : Integrable G) :
    Integrable fun p : Plane × Plane => |a p.1| * G (p.2 - p.1) := by
  have h := Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) ha.abs hG
  exact h.swap

/-- The terms of the sum converge absolutely. -/
lemma integrable_term {M : ℝ} (ha : Continuous a) (hai : Integrable a) (hf : Continuous f)
    (hM : ∀ x, |f x| ≤ M) (hG : Integrable G) (hc : Continuous c)
    (hcG : ∀ x y, |c (x, y)| ≤ G (y - x)) (z : Plane) :
    Integrable fun p : Plane × Plane => a p.1 * f (p.2 - z) * c p := by
  refine ((integrable_majorant hai hG).const_mul M).mono' (by fun_prop) (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |a p.1| * |f (p.2 - z)| * |c p| ≤ |a p.1| * M * G (p.2 - p.1) := by
        gcongr
        · exact mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hM 0))
        · exact hM _
        · exact hcG p.1 p.2
    _ = _ := by ring

/-- The sum over the lattice of the translates of a function with compact support. -/
lemma sum_translates_le {M : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ x, f x ≠ 0 → ‖x‖ ≤ ρ)
    (hM : ∀ x, |f x| ≤ M) (y : Plane) (s : Finset (Fin 2 → ℤ)) :
    ∑ z ∈ s, |f (y - latticePoint z)| ≤ (2 * ρ + 1) ^ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h0 : ∀ z ∉ LeadingB.near y ρ, |f (y - latticePoint z)| = 0 := by
    intro z hz
    by_contra h
    refine hz (LeadingB.mem_near.2 fun i => ?_)
    have h1 := (PiLp.norm_apply_le (y - latticePoint z) i).trans (hρ _ (abs_ne_zero.1 h))
    rw [abs_sub_comm]
    simpa [latticePoint] using h1
  calc ∑ z ∈ s, |f (y - latticePoint z)|
      ≤ ∑ z ∈ s ∪ LeadingB.near y ρ, |f (y - latticePoint z)| :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ => abs_nonneg _
    _ = ∑ z ∈ LeadingB.near y ρ, |f (y - latticePoint z)| :=
        (Finset.sum_subset Finset.subset_union_right fun z _ hz => h0 z hz).symm
    _ ≤ ∑ _z ∈ LeadingB.near y ρ, M := Finset.sum_le_sum fun z _ => hM _
    _ = (LeadingB.near y ρ).card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (LeadingB.card_near_le hρ0) hM0

/-- "This first carries out the sum over `z`", §11.4. -/
lemma hasSum_integral {M : ℝ} (ha : Continuous a) (hai : Integrable a) (hf : Continuous f)
    (hρ0 : 0 ≤ ρ) (hρ : ∀ x, f x ≠ 0 → ‖x‖ ≤ ρ) (hM : ∀ x, |f x| ≤ M)
    (hs : ∀ x, ∑ᶠ k : Fin 2 → ℤ, f (x - latticePoint k) = q)
    (hG : Integrable G) (hc : Continuous c) (hcG : ∀ x y, |c (x, y)| ≤ G (y - x)) :
    HasSum (fun z : Fin 2 → ℤ => ∫ p : Plane × Plane, a p.1 * f (p.2 - latticePoint z) * c p)
      (q * ∫ x, a x * ∫ y, c (x, y)) := by
  have hF := fun z : Fin 2 → ℤ => integrable_term ha hai hf hM hG hc hcG (latticePoint z)
  have hm := integrable_majorant hai hG
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hsum : Summable fun z : Fin 2 → ℤ =>
      ∫ p : Plane × Plane, ‖a p.1 * f (p.2 - latticePoint z) * c p‖ := by
    refine summable_of_sum_le (c := ∫ p : Plane × Plane,
      ((2 * ρ + 1) ^ 2 * M) * (|a p.1| * G (p.2 - p.1)))
      (fun z => integral_nonneg fun p => norm_nonneg _) fun s => ?_
    rw [← integral_finsetSum _ fun z _ => (hF z).norm]
    refine integral_mono (integrable_finsetSum _ fun z _ => (hF z).norm) (hm.const_mul _)
      fun p => ?_
    have h1 := sum_translates_le hρ0 hρ hM p.2 s
    calc ∑ z ∈ s, ‖a p.1 * f (p.2 - latticePoint z) * c p‖
        = (∑ z ∈ s, |f (p.2 - latticePoint z)|) * (|a p.1| * |c p|) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]; ring
      _ ≤ _ := by
          refine mul_le_mul h1 ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (hcG p.1 p.2) (abs_nonneg _)
  have h := hasSum_integral_of_summable_integral_norm hF hsum
  have e : ∫ p : Plane × Plane, ∑' z : Fin 2 → ℤ, a p.1 * f (p.2 - latticePoint z) * c p =
      q * ∫ x, a x * ∫ y, c (x, y) := by
    have e1 (p : Plane × Plane) : ∑' z : Fin 2 → ℤ, a p.1 * f (p.2 - latticePoint z) * c p =
        q * (a p.1 * c p) := by
      have h2 : ∑' z : Fin 2 → ℤ, f (p.2 - latticePoint z) = q := by
        rw [← hs p.2]
        exact tsum_eq_finsum (LeadingB.finite_support_translate hρ p.2)
      rw [tsum_mul_right, tsum_mul_left, h2]; ring
    simp only [e1]
    rw [integral_const_mul]
    congr 1
    have hi : Integrable fun p : Plane × Plane => a p.1 * c p := by
      refine hm.mono' (by fun_prop) (.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hcG p.1 p.2) (abs_nonneg _)
    rw [Measure.volume_eq_prod, integral_prod _ hi]
    exact integral_congr_ae (.of_forall fun x => integral_const_mul (a x) fun y => c (x, y))
  rwa [e] at h

end PlanarDrift.LatticeCov
