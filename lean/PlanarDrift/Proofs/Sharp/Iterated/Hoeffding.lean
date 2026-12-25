module

public import PlanarDrift.Statements.Sharp.Hoeffding
import PlanarDrift.Proofs.Bg.Prob.SeparatedIndep
import PlanarDrift.Proofs.Bg.Sums.Classes
import PlanarDrift.Proofs.Elliptic.NormsBasic
import PlanarDrift.Proofs.Model.SetupMaps
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Moments.SubGaussian

/-! Target `Sharp.Hoeffding.Stmt`: Hoeffding's inequality for variables which are determined by the
drift in the halos of the tiles, (13.2), §13.1. The classes are those of `ℤ²` modulo
`N + 1`; a class is independent by (P2), and the classes are combined by Hölder's inequality for
the exponential moments. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PlanarDrift

namespace Hoeffding

variable {S : Scales}

/-- The halos of two different tiles of one class modulo `N + 1` have a distance of at least one. -/
private lemma one_le_dist_halo (hr : 1 ≤ S.r₀) {z z' : Fin 2 → ℤ} (hne : z ≠ z')
    (hc : (fun i => (z i : ZMod (S.N + 1))) = fun i => (z' i : ZMod (S.N + 1)))
    {x y : Plane} (hx : x ∈ S.haloAt z) (hy : y ∈ S.haloAt z') : 1 ≤ dist x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hdvd : ((S.N + 1 : ℕ) : ℤ) ∣ z i - z' i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hc i).symm
  have hgap : ((S.N + 1 : ℕ) : ℤ) ≤ |z i - z' i| :=
    Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hi)) ((dvd_abs _ _).2 hdvd)
  have hgap' : (S.N : ℝ) + 1 ≤ |(z i : ℝ) - z' i| := by exact_mod_cast hgap
  have hr0 : 0 < S.r₀ := by linarith
  have a1 : |x i - S.r₀ * z i| < S.N * S.r₀ / 2 := hx i
  have a2 : |y i - S.r₀ * z' i| < S.N * S.r₀ / 2 := hy i
  have h5 : S.r₀ * |(z i : ℝ) - z' i| ≤
      |x i - y i| + |x i - S.r₀ * z i| + |y i - S.r₀ * z' i| := by
    rw [← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0]
    have e : S.r₀ * ((z i : ℝ) - z' i) =
        (x i - y i) - (x i - S.r₀ * z i) + (y i - S.r₀ * z' i) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have h6 : |x i - y i| ≤ dist x y := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x - y) i
  have h7 : S.r₀ * ((S.N : ℝ) + 1) ≤ S.r₀ * |(z i : ℝ) - z' i| :=
    mul_le_mul_of_nonneg_left hgap' hr0.le
  linarith

/-- A sub-Gaussian variable is sub-Gaussian with every larger parameter. -/
private lemma subG_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {c d : ℝ≥0}
    (h : HasSubgaussianMGF X c P) (hcd : c ≤ d) : HasSubgaussianMGF X d P := by
  refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.2 ?_)⟩
  have : (c : ℝ) ≤ d := by exact_mod_cast hcd
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (sq_nonneg t)) two_pos.le

/-- Sums of sub-Gaussian variables without independence: the square roots of the parameters add. -/
private lemma subG_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} {V : ι → ℝ≥0} (t : Finset ι)
    (h : ∀ i ∈ t, HasSubgaussianMGF (Y i) (V i) P) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ t, Y i ω) ((∑ i ∈ t, NNReal.sqrt (V i)) ^ 2) P := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [NNReal.sqrt_sq] at h1
    simp only [Finset.sum_insert ha]
    exact h1

end Hoeffding

open Hoeffding in
/-- (13.2), §13.1. -/
theorem Sharp.Hoeffding.proof : Sharp.Hoeffding.Stmt := by
  intro S hμ hr s X B hXm hXB u hu
  have hmeas : ∀ z ∈ s, Measurable (X z) := fun z hz =>
    (hXm z hz).mono (Drift.sigma_le (Norms.isOpen_openSquare _ _).measurableSet) le_rfl
  set col : (Fin 2 → ℤ) → (Fin 2 → ZMod (S.N + 1)) := fun z i => (z i : ZMod (S.N + 1)) with hcol
  set Y : (Fin 2 → ℤ) → Drift → ℝ := fun z b => X z b - ∫ d, X z d ∂S.μ with hY
  -- one class
  have hclass : ∀ c : Fin 2 → ZMod (S.N + 1),
      HasSubgaussianMGF (fun b => ∑ z ∈ s with col z = c, Y z b)
        (∑ z ∈ s with col z = c, ‖B z‖₊ ^ 2) S.μ := by
    intro c
    set t := s.filter fun z => col z = c with ht
    have hmem : ∀ z : t, z.1 ∈ s ∧ col z.1 = c := fun z => Finset.mem_filter.1 z.2
    have hind : iIndepFun (fun z : t => X z.1) S.μ := by
      refine (Bg.SeparatedIndep.proof Drift t S.μ (fun U => Drift.sigma U)
        (fun U U' hU => Drift.sigma_mono U.isOpen.measurableSet U'.isOpen.measurableSet hU)
        (fun U U' hU => hμ.independent U U' U.isOpen U'.isOpen hU)
        (fun z => ⟨S.haloAt z.1, Norms.isOpen_openSquare _ _⟩) ?_).2 (fun _ => ℝ) _
        fun z => hXm z.1 (hmem z).1
      intro z z' hne x hx y hy
      exact one_le_dist_halo hr (fun h => hne (Subtype.ext h))
        ((hmem z).2.trans (hmem z').2.symm) hx hy
    have hind' : iIndepFun (fun z : t => Y z.1) S.μ :=
      hind.comp (fun z x => x - ∫ d, X z.1 d ∂S.μ) fun z => measurable_id.sub_const _
    have hone : ∀ z : t, HasSubgaussianMGF (Y z.1) (‖B z.1‖₊ ^ 2) S.μ := by
      intro z
      have hz := (hmem z).1
      have h := hasSubgaussianMGF_of_mem_Icc (μ := S.μ) (a := -B z.1) (b := B z.1)
        (hmeas _ hz).aemeasurable ((hXB _ hz).mono fun b hb => abs_le.1 hb)
      have e : ‖B z.1 - -B z.1‖₊ / 2 = ‖B z.1‖₊ := by
        rw [sub_neg_eq_add, ← two_mul, nnnorm_mul, Real.nnnorm_two,
          mul_div_cancel_left₀ _ (two_ne_zero' ℝ≥0)]
      rw [e] at h
      exact h
    have h := HasSubgaussianMGF.sum_of_iIndepFun hind' (s := Finset.univ) fun z _ => hone z
    rw [Finset.sum_coe_sort t fun z => ‖B z‖₊ ^ 2] at h
    exact h.congr (.of_forall fun b => Finset.sum_coe_sort t fun z => Y z b)
  -- all classes
  set W : ℝ≥0 := (S.N + 1) ^ 2 * ∑ z ∈ s, ‖B z‖₊ ^ 2 with hW
  have hall : HasSubgaussianMGF (fun b => ∑ z ∈ s, Y z b) W S.μ := by
    have h := subG_mono (subG_sum Finset.univ fun c _ => hclass c) (d := W) ?_
    · exact h.congr (.of_forall fun b => Finset.sum_fiberwise s col fun z => Y z b)
    refine (sq_sum_le_card_mul_sum_sq (α := ℝ≥0)).trans_eq ?_
    simp only [NNReal.sq_sqrt]
    rw [Finset.sum_fiberwise s col, hW, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, Nat.cast_pow]
    push_cast
    rfl
  have hWr : (W : ℝ) = (S.N + 1) ^ 2 * ∑ z ∈ s, B z ^ 2 := by
    simp [hW]
  have h := BgSums.measure_abs_gt_le_two (P := S.μ) (fun b => ∑ z ∈ s, Y z b) (t := u)
    (hall.measure_ge_le hu) (hall.neg.measure_ge_le hu)
  refine h.trans_eq ?_
  rw [hWr, neg_div, ← mul_assoc]

end PlanarDrift
