module

public import PlanarDrift.Proofs.Bg.Elementary.LatticePartition
public import PlanarDrift.Proofs.Residual.Params.DBound
public import PlanarDrift.Proofs.Residual.Params.FewBad
public import PlanarDrift.Proofs.Residual.Params.Linear
public import PlanarDrift.Statements.Model.Continuity
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import PlanarDrift.Proofs.Bg.Basic.Disk

/-! `Residual.Subdivide`, Step 3 of Lemma 11.10, §11.5: a test function at scale `t` is cut by
a partition of unity into pieces at scale `t/K`; the squares with a completion are bounded by
(11.16), and there are at most `M` others. -/

public section

open Filter Topology Set Real MeasureTheory
open scoped ENNReal

namespace PlanarDrift

namespace ResParams

/-- The derivatives of order at most `10` of a compactly supported smooth function are bounded. -/
lemma exists_deriv_bound {ω : Plane → ℝ} (hω : ContDiff ℝ (⊤ : ℕ∞) ω) (hc : HasCompactSupport ω) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i ω y‖ ≤ M := by
  have h : ∀ i : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ i ω y‖ ≤ C := fun i =>
    (hω.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  choose C hC using h
  have hC0 : ∀ i, 0 ≤ C i := fun i => (norm_nonneg _).trans (hC i 0)
  refine ⟨1 + ∑ i ∈ Finset.range 11, C i, le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => hC0 i), fun i hi y => (hC i y).trans ?_⟩
  have := Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  linear_combination this

/-- The piece of `φ` near the point `(τ/4) k`. -/
noncomputable def cutPiece (ω : Plane → ℝ) (τ : ℝ) (k : Fin 2 → ℤ) (φ : Plane → Plane)
    (y : Plane) : Plane :=
  ω ((τ / 4)⁻¹ • y - latticePoint k) • φ y

lemma norm_sub_lt_of_ne_zero {ω : Plane → ℝ} (hω : tsupport ω ⊆ openSquare 0 2) {τ : ℝ}
    (hτ : 0 < τ) {k : Fin 2 → ℤ} {y : Plane}
    (h : ω ((τ / 4)⁻¹ • y - latticePoint k) ≠ 0) : ‖y - (τ / 4) • latticePoint k‖ < τ / 2 := by
  have h1 := hω (subset_tsupport ω h)
  set a := τ / 4 with ha
  have ha0 : 0 < a := by positivity
  have h2 : ∀ i : Fin 2, |(y - a • latticePoint k) i| < a := fun i => by
    have h3 := h1 i
    have e : (y - a • latticePoint k) i = a * ((a⁻¹ • y - latticePoint k) i - (0 : Plane) i) := by
      simp [latticePoint]; field_simp
    rw [e, abs_mul, abs_of_pos ha0]
    exact mul_lt_of_lt_one_right ha0 (by norm_num at h3 ⊢; exact h3)
  exact (norm_le_abs_add _).trans_lt
    ((add_lt_add (h2 0) (h2 1)).trans_eq (by rw [ha]; ring))

/-- The normalized pieces are test functions at the scales `τ` and `2τ`. -/
lemma isTestAt_cutPiece {ω : Plane → ℝ} (hω : ContDiff ℝ (⊤ : ℕ∞) ω)
    (hωs : tsupport ω ⊆ openSquare 0 2) {M : ℝ} (hM : 1 ≤ M)
    (hMb : ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i ω y‖ ≤ M) {τ t : ℝ} (hτ : 0 < τ) (hτt : τ ≤ t)
    {x : Plane} {φ : Plane → Plane} (hφ : IsTestAt t x φ) (k : Fin 2 → ℤ) {l : ℝ}
    (hl : τ ≤ l) (hl2 : l ≤ 2 * τ) :
    IsTestAt l ((τ / 4) • latticePoint k) fun y => (10 ^ 10 * M)⁻¹ • cutPiece ω τ k φ y := by
  have hC0 : (0 : ℝ) < 10 ^ 10 * M := by positivity
  set a := τ / 4 with ha
  have ha0 : 0 < a := by positivity
  set f : Plane → ℝ := fun y => ω (a⁻¹ • y - latticePoint k) with hf
  have hfc : ContDiff ℝ (⊤ : ℕ∞) f := hω.comp ((contDiff_id.const_smul a⁻¹).sub contDiff_const)
  have hcut : ContDiff ℝ (⊤ : ℕ∞) (cutPiece ω τ k φ) := hfc.smul hφ.contDiff
  refine ⟨hcut.const_smul _, ?_, fun j hj y => ?_⟩
  · have hsub : Function.support (fun y => (10 ^ 10 * M)⁻¹ • cutPiece ω τ k φ y) ⊆
        Metric.closedBall (a • latticePoint k) (τ / 2) := fun y hy => by
      have h0 : f y ≠ 0 := fun h => hy (by
        change (10 ^ 10 * M)⁻¹ • (f y • φ y) = 0
        rw [h, zero_smul, smul_zero])
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_sub_lt_of_ne_zero hωs hτ h0).le
    exact (closure_minimal hsub Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (lt_of_lt_of_le (half_lt_self hτ) hl))
  · have hj' : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    have hfi : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f y‖ ≤ a⁻¹ ^ i * M := fun i hi => by
      have h1 : ContDiff ℝ i fun w => ω (w - latticePoint k) :=
        (hω.comp (contDiff_id.sub contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)
      have e : f = fun y => (fun w => ω (w - latticePoint k)) (a⁻¹ • y) := rfl
      rw [e, congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) a⁻¹ h1) y,
        iteratedFDeriv_comp_sub, norm_smul, norm_pow, Real.norm_of_nonneg (inv_nonneg.2 ha0.le)]
      exact mul_le_mul_of_nonneg_left (hMb i (hi.trans hj) _) (by positivity)
    have hφi : ∀ i ≤ j, ‖iteratedFDeriv ℝ i φ y‖ ≤ τ⁻¹ ^ i := fun i hi => by
      have h1 := hφ.bound i (hi.trans hj) y
      have ht : 0 < t := hτ.trans_le hτt
      have h2 : ‖iteratedFDeriv ℝ i φ y‖ ≤ t⁻¹ ^ i := by
        rw [inv_pow, ← one_div, le_div_iff₀' (pow_pos ht i)]; exact h1
      exact h2.trans (pow_le_pow_left₀ (inv_nonneg.2 ht.le) (inv_anti₀ hτ hτt) i)
    have hmain : ‖iteratedFDeriv ℝ j (cutPiece ω τ k φ) y‖ ≤ 5 ^ j * M * τ⁻¹ ^ j := by
      have h1 := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) hfc hφ.contDiff y
        (n := j) hj'
      refine h1.trans ?_
      have e : (5 : ℝ) ^ j * M * τ⁻¹ ^ j =
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((a⁻¹ ^ i * M) * τ⁻¹ ^ (j - i)) := by
        have h5 : (5 : ℝ) ^ j = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * 4 ^ i := by
          rw [show (5 : ℝ) = 4 + 1 by norm_num, add_pow]
          exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm]
        rw [h5, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h4 : a⁻¹ = 4 * τ⁻¹ := by rw [ha, inv_div]; ring
        have h6 : τ⁻¹ ^ j = τ⁻¹ ^ i * τ⁻¹ ^ (j - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hij]
        rw [h4, mul_pow, h6]; ring
      rw [e]
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact mul_le_mul (hfi i hij) (hφi (j - i) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (pow_nonneg (inv_nonneg.2 ha0.le) _) (zero_le_one.trans hM))
    have hl0 : 0 < l := hτ.trans_le hl
    rw [iteratedFDeriv_const_smul_apply' (hcut.of_le hj').contDiffAt, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hC0.le)]
    have h7 : l ^ j * (5 ^ j * M * τ⁻¹ ^ j) ≤ 10 ^ 10 * M := by
      have h8 : l * τ⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hτ]; exact hl2
      have h9 : (5 * (l * τ⁻¹)) ^ j ≤ 10 ^ 10 := by
        have h10 : 5 * (l * τ⁻¹) ≤ 10 := by linear_combination 5 * h8
        have h11 : 0 ≤ 5 * (l * τ⁻¹) := mul_nonneg (by norm_num) (mul_nonneg hl0.le (by positivity))
        exact (pow_le_pow_left₀ h11 h10 j).trans (pow_le_pow_right₀ (by norm_num) hj)
      have e : l ^ j * (5 ^ j * M * τ⁻¹ ^ j) = (5 * (l * τ⁻¹)) ^ j * M := by
        rw [mul_pow, mul_pow]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h9 (zero_le_one.trans hM)
    calc l ^ j * ((10 ^ 10 * M)⁻¹ * ‖iteratedFDeriv ℝ j (cutPiece ω τ k φ) y‖)
        = (10 ^ 10 * M)⁻¹ * (l ^ j * ‖iteratedFDeriv ℝ j (cutPiece ω τ k φ) y‖) := by ring
      _ ≤ (10 ^ 10 * M)⁻¹ * (10 ^ 10 * M) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hC0.le)
          exact (mul_le_mul_of_nonneg_left hmain (pow_nonneg hl0.le _)).trans h7
      _ = 1 := inv_mul_cancel₀ hC0.ne'

/-- `μ(t/K) ≤ K^{-49/50} μ(t)`. -/
lemma weight_div_pow {S : Scales} {t K : ℝ} (ht : 0 < t) (hK : 1 ≤ K) :
    S.weight (t / K) ≤ K ^ (-(49 / 50) : ℝ) * S.weight t := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have h1 : t / K ≤ t := div_le_self ht.le hK
  have h2 : 0 ≤ max (t / K) (S.g ^ (S.P / 8)) := le_max_of_le_left (div_nonneg ht.le hK0.le)
  have e : (t / K) ^ (49 / 50 : ℝ) = K ^ (-(49 / 50) : ℝ) * t ^ (49 / 50 : ℝ) := by
    rw [div_rpow ht.le hK0.le, rpow_neg hK0.le, div_eq_inv_mul]
  rw [Scales.weight, Scales.weight, e, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg ht.le _))
    (rpow_nonneg hK0.le _)
  exact rpow_le_rpow h2 (max_le_max h1 le_rfl) (by norm_num)

/-- `M` is small against `K^{49/50}`, since `K ≥ M²`. -/
lemma bad_small {M K C : ℝ} (hC : 1 ≤ C) (hM : (8 * C) ^ 2 ≤ M) (hK : M ^ 2 ≤ K) :
    M * K ^ (-(49 / 50) : ℝ) * (8 * C) ≤ 1 := by
  have h8 : 1 ≤ 8 * C := one_le_mul_of_one_le_of_one_le (by norm_num) hC
  have hM1 : 1 ≤ M := le_trans (one_le_pow₀ h8) hM
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hK0 : 0 < K := lt_of_lt_of_le (pow_pos hM0 2) hK
  have h1 : 8 * C ≤ M ^ (24 / 25 : ℝ) := by
    have h2 : 8 * C ≤ M ^ (1 / 2 : ℝ) := by
      rw [← sqrt_eq_rpow]
      exact le_sqrt_of_sq_le hM
    exact h2.trans (rpow_le_rpow_of_exponent_le hM1 (by norm_num))
  have h3 : M * (8 * C) ≤ K ^ (49 / 50 : ℝ) := by
    have h4 : (M ^ 2) ^ (49 / 50 : ℝ) ≤ K ^ (49 / 50 : ℝ) :=
      rpow_le_rpow (sq_nonneg _) hK (by norm_num)
    have h5 : (M ^ 2) ^ (49 / 50 : ℝ) = M * M ^ (24 / 25 : ℝ) := by
      rw [← rpow_natCast_mul hM0.le]
      nth_rewrite 2 [← rpow_one M]
      rw [← rpow_add hM0]; norm_num
    exact (mul_le_mul_of_nonneg_left h1 hM0.le).trans (h5 ▸ h4)
  have h6 := rpow_pos_of_pos hK0 (49 / 50 : ℝ)
  rw [rpow_neg hK0.le]
  have e : M * (K ^ (49 / 50 : ℝ))⁻¹ * (8 * C) = M * (8 * C) / K ^ (49 / 50 : ℝ) := by ring
  rw [e, div_le_one h6]
  exact h3

/-- The sum of the pieces: `good` pieces and at most `M` bad ones. -/
lemma sum_pieces {ι : Type*} (F : Finset ι) (bad : ι → Prop) [DecidablePred bad] (f : ι → ℝ)
    {C G B nF nB : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hgood : ∀ i ∈ F, ¬bad i → |f i| ≤ C * G) (hbad : ∀ i ∈ F, bad i → |f i| ≤ C * B)
    (hF : (F.card : ℝ) ≤ nF) (hFb : ((F.filter bad).card : ℝ) ≤ nB) :
    |∑ i ∈ F, f i| ≤ C * (nF * G + nB * B) := by
  have h1 : ∀ i ∈ F, |f i| ≤ C * G + if bad i then C * B else 0 := fun i hi => by
    split
    · exact (hbad i hi ‹_›).trans (le_add_of_nonneg_left (mul_nonneg hC hG))
    · rw [add_zero]; exact hgood i hi ‹_›
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_right hF (mul_nonneg hC hG)
  have h3 := mul_le_mul_of_nonneg_right hFb (mul_nonneg hC hB)
  exact (add_le_add h2 h3).trans_eq (by ring)

/-- The points `(τ/4) k` near `x` lie in a box. -/
lemma mem_box_floor {a R : ℝ} (ha : 0 < a) {x : Plane} {k : Fin 2 → ℤ} {B : ℕ}
    (h : ‖a • latticePoint k - x‖ < R) (hR : R + 2 * a ≤ a * B) :
    k ∈ box (fun i => ⌊x i / a⌋) B := by
  refine mem_box_of_norm (R := R + 2 * a) ha ?_ hR
  have h1 := near_floor ha x
  have := norm_sub_le_norm_sub_add_norm_sub (a • latticePoint k) x
    (a • latticePoint fun i => ⌊x i / a⌋)
  rw [norm_sub_rev x] at this
  exact this.trans_lt (add_lt_add_of_lt_of_le h h1)
where
  near_floor {a : ℝ} (ha : 0 < a) (x : Plane) :
      ‖a • latticePoint (fun i => ⌊x i / a⌋) - x‖ ≤ 2 * a := by
    set v := a • latticePoint (fun i => ⌊x i / a⌋) - x with hv
    have h1 : ∀ i : Fin 2, |v i| ≤ a := fun i => by
      have e : v i = a * (⌊x i / a⌋ - x i / a) := by
        simp [hv, latticePoint]; field_simp
      rw [e, abs_mul, abs_of_pos ha]
      refine mul_le_of_le_one_right ha.le (abs_le.2 ⟨?_, ?_⟩)
      · linear_combination (Int.lt_floor_add_one (x i / a)).le
      · linear_combination Int.floor_le (x i / a)
    exact (norm_le_abs_add v).trans ((add_le_add (h1 0) (h1 1)).trans_eq (two_mul a).symm)

end ResParams

open ResParams in
/-- `u.CU.subdivide`, Step 3 of Lemma 11.10, from `Residual.DBound`, (b), and `Bg.LatticePartition`
at the scale `τ/4`. -/
theorem Residual.Subdivide.proof_of (hF : Flow.Running.Stmt) (hTD : Residual.TestsDensity.Stmt)
    (hCS : Residual.ComparisonSize.Stmt) (hC : Model.Continuous.Stmt) :
    Residual.Subdivide.Stmt := by
  intro μ _ Q hμ C₁ hC₁
  obtain ⟨ω, hωt, hω0, hω1, -⟩ := Bg.LatticePartition.proof
  obtain ⟨M, hM1, hMb⟩ := exists_deriv_bound hωt.contDiff hωt.compact
  obtain ⟨kD, AD, hD⟩ := Residual.DBound.proof_of hF hTD hCS μ Q hμ C₁ hC₁
  obtain ⟨Cp, -, hpar⟩ := Residual.Params.proof_of hF μ Q hμ
  obtain ⟨c0, hc0⟩ : ∃ c : ℝ, c = 10 ^ 10 * M := ⟨_, rfl⟩
  have hc01 : 1 ≤ c0 := by
    rw [hc0]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM1
  refine ⟨kD + 8, max AD (max 100 ((8 * c0) ^ 2)), fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  obtain ⟨hAD, hA100, hAc⟩ := hA
  obtain ⟨PD, hD⟩ := hD A hAD
  obtain ⟨P1, hpar⟩ := hpar A (1 / 1000) hA100 (by norm_num)
  refine ⟨max PD (max P1 1), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨hPD, hP1, hP2⟩ := hP
  obtain ⟨LD, eD, hLD, heD, hD⟩ := hD Cst P hCst hPD
  obtain ⟨L1, e1, -, he1, hpar⟩ := hpar Cst P hCst hP1
  obtain ⟨L, hL1, hLc⟩ : ∃ L : ℝ, 1 ≤ L ∧
      c0 * (441 * (4 * A ^ 4 * (A * P + 2) ^ 8)) * (2 * LD) ≤ L :=
    ⟨max 1 _, le_max_left _ _, le_max_right _ _⟩
  refine ⟨L, min 1 (min eD e1), hL1, lt_min one_pos (lt_min heD he1), ?_⟩
  intro η hη R hR hInd r hr κ m b a hdy ha hb hfew hall j x φ hj hjg hx hφ
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨n0, nD, n1⟩ := hη
  have hR1 : 1 ≤ R :=
    (one_le_rpow_of_pos_of_le_one_of_nonpos hη0 n0 (by norm_num)).trans hR
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (hR1.trans hr.1)
  have hD := hD η ⟨hη0, nD⟩ R hR hInd r hr
  have hreg0 := hpar η ⟨hη0, n1⟩ R hR hInd r hr
  obtain ⟨S, hS⟩ : ∃ S : Scales, S = ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩ := ⟨_, rfl⟩
  have eη : S.η = η := by rw [hS]
  have eA : S.A = A := by rw [hS]
  have eP : S.P = P := by rw [hS]
  have er : S.r = r := by rw [hS]
  rw [← hS] at hD hreg0 hb hfew hall hdy hjg hx ⊢
  have hg : 0 < S.g := hreg0.g_pos
  have hg1 : S.g ≤ 1 := hreg0.g_le.trans (by norm_num)
  have hl1 : 1 ≤ log S.g⁻¹ := (by norm_num : (1 : ℝ) ≤ (1 / 1000)⁻¹).trans hreg0.le_log
  set l := log S.g⁻¹ with hl
  have hη0' : 0 < S.η := eη ▸ hη0
  have hr0' : 0 < S.r := er ▸ hr0
  have hρ : Continuous (density S.η b S.r) := by
    have h1 := (hC S.η S.r hη0'.le hr0').1
    have h2 := h1.comp (continuous_const.prodMk continuous_id : Continuous fun y : Plane => (b, y))
    exact h2
  -- the scales
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 / 2) ^ j := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ κ := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (1 / 2) ^ (j + κ) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; exact_mod_cast Nat.one_le_two_pow
  have hτK : τ = t / K := by
    rw [hτ, ht, hK, pow_add, Nat.cast_pow, Nat.cast_ofNat]
    simp only [div_eq_mul_inv, one_mul, inv_pow]
  have hτt : τ ≤ t := hτK ▸ div_le_self ht0.le hK1
  have htg : t ≤ S.g ^ (1 / 40 : ℝ) := ht ▸ hjg
  have ht1 : t ≤ 1 := htg.trans (rpow_le_one hg.le hg1 (by norm_num))
  have htτ : (K : ℝ) * τ = t := by
    rw [hτK, mul_div_cancel₀ _ (zero_lt_one.trans_le hK1).ne']
  have hN1 : (1 : ℝ) ≤ S.N := by exact_mod_cast hreg0.odd_N.pos
  rw [← ht] at hφ ⊢
  -- the pieces
  obtain ⟨F, hFdef⟩ : ∃ F : Finset (Fin 2 → ℤ),
      F = (box (fun i => ⌊x i / (τ / 4)⌋) (8 * K + 2)).filter
        fun k => ‖(τ / 4) • latticePoint k - x‖ < 2 * t := ⟨_, rfl⟩
  have hFmem : ∀ k, ‖(τ / 4) • latticePoint k - x‖ < 2 * t → k ∈ F := fun k hk => by
    rw [hFdef, Finset.mem_filter]
    refine ⟨mem_box_floor (by positivity) hk (le_of_eq ?_), hk⟩
    rw [← htτ]; push_cast; ring
  have hsum : φ = fun y => ∑ k ∈ F, cutPiece ω τ k φ y := by
    funext y
    simp only [cutPiece]
    rw [← Finset.sum_smul]
    rcases eq_or_ne (φ y) 0 with h0 | h0
    · rw [h0, smul_zero]
    have hy : ‖y - x‖ < t := by
      have := hφ.support (subset_tsupport φ h0)
      rwa [Metric.mem_ball, dist_eq_norm] at this
    have h1 : ∑ k ∈ F, ω ((τ / 4)⁻¹ • y - latticePoint k) = 1 := by
      rw [← hω1 ((τ / 4)⁻¹ • y)]
      refine (finsum_eq_sum_of_support_subset _ fun k hk => ?_).symm
      refine hFmem k ?_
      have h2 := norm_sub_lt_of_ne_zero hωt.support hτ0 hk
      have h3 := norm_sub_le_norm_sub_add_norm_sub ((τ / 4) • latticePoint k) y x
      rw [norm_sub_rev _ y] at h3
      exact h3.trans_lt ((add_lt_add h2 hy).trans_le
        (by linear_combination (1 / 2 : ℝ) * hτt + (1 / 2 : ℝ) * ht0.le))
    rw [h1, one_smul]
  have hψ : ∀ k ∈ F, ContDiff ℝ 1 (cutPiece ω τ k φ) ∧ HasCompactSupport (cutPiece ω τ k φ) := by
    intro k _
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (cutPiece ω τ k φ) :=
      (hωt.contDiff.comp ((contDiff_id.const_smul _).sub contDiff_const)).smul hφ.contDiff
    refine ⟨h1.of_le (by exact_mod_cast le_top), ?_⟩
    have h2 : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x t)
        ((subset_tsupport φ).trans (hφ.support.trans Metric.ball_subset_closedBall))
    change HasCompactSupport ((fun y : Plane => ω ((τ / 4)⁻¹ • y - latticePoint k)) • φ)
    exact h2.smul_left
  -- the normalized pieces
  have hrhs : ∀ k ∈ F, S.rhs b (cutPiece ω τ k φ) =
      c0 * S.rhs b fun y => c0⁻¹ • cutPiece ω τ k φ y := by
    intro k hk
    rw [rhs_smul ((hψ k hk).1.differentiable one_ne_zero), mul_inv_cancel_left₀]
    exact (zero_lt_one.trans_le hc01).ne'
  rw [rhs_sum hρ F (fun k => cutPiece ω τ k φ) φ hψ hsum, Finset.sum_congr rfl hrhs]
  classical
  let bad : (Fin 2 → ℤ) → Prop := fun k => ¬∃ d, IsCompletion S.μ S.Q S.η S.P S.N S.δ
    (τ * S.r) (S.r • (τ / 4) • latticePoint k) b d
  set E := Real.exp (‖x‖ / 8) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hexp : ∀ k ∈ F, Real.exp (‖(τ / 4) • latticePoint k‖ / 8) ≤ 2 * E := fun k hk => by
    rw [hFdef, Finset.mem_filter] at hk
    have h1 : ‖(τ / 4) • latticePoint k‖ ≤ ‖x‖ + 2 := by
      exact (norm_le_norm_add_norm_sub' ((τ / 4) • latticePoint k) x).trans
        (add_le_add le_rfl (hk.2.le.trans (mul_le_of_le_one_right zero_le_two ht1)))
    have h2 : Real.exp (1 / 4) ≤ 2 := by
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
      exact this.trans (by norm_num)
    calc _ ≤ Real.exp (1 / 4 + ‖x‖ / 8) :=
          Real.exp_le_exp.2 (by linear_combination (1 / 8 : ℝ) * h1)
      _ ≤ 2 * E := by
          rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hw0 : 0 ≤ S.weight τ := le_trans hτ0.le (le_scaleWeight hτ0)
  have hwt0 : 0 ≤ S.weight t := le_trans ht0.le (le_scaleWeight ht0)
  have hwK : S.weight τ ≤ (K : ℝ) ^ (-(49 / 50) : ℝ) * S.weight t :=
    hτK ▸ weight_div_pow ht0 hK1
  have hwt : S.weight τ ≤ S.weight t :=
    hwK.trans (mul_le_of_le_one_left hwt0 (rpow_le_one_of_one_le_of_nonpos hK1 (by norm_num)))
  have hlam0 : 0 ≤ S.lam kD LD :=
    mul_nonneg (zero_le_one.trans hLD) (pow_nonneg (zero_le_one.trans hl1) _)
  have hδ0 : 0 ≤ S.δ := hreg0.δ_pos.le
  have hgood : ∀ k ∈ F, ¬bad k → |S.rhs b fun y => c0⁻¹ • cutPiece ω τ k φ y| ≤
      1 * (S.lam kD LD * S.δ * (1 + a) * (2 * E) * S.weight τ) := by
    intro k hk hk'
    obtain ⟨d, hd⟩ := not_not.1 hk'
    have hmτ : (1 / 2 : ℝ) ^ m ≤ τ := by
      rw [hτ]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have h1 := (hD b d a τ ((τ / 4) • latticePoint k) ha hb hall (hdy.le_tau.trans hmτ)
      (hτt.trans htg) hd).2 (fun y => c0⁻¹ • cutPiece ω τ k φ y)
      (hc0 ▸ isTestAt_cutPiece hωt.contDiff hωt.support hM1 hMb hτ0 hτt hφ k
        (le_mul_of_one_le_left hτ0.le one_le_two) le_rfl)
    rw [one_mul]
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp k hk)
      (mul_nonneg (mul_nonneg hlam0 hδ0) (add_nonneg zero_le_one ha))) hw0
  have hbad : ∀ k ∈ F, bad k → |S.rhs b fun y => c0⁻¹ • cutPiece ω τ k φ y| ≤
      1 * (a * S.weight τ * (2 * E)) := by
    intro k hk _
    have h1 := hall (j + κ) ((τ / 4) • latticePoint k) (fun y => c0⁻¹ • cutPiece ω τ k φ y)
      (hτ ▸ hc0 ▸ isTestAt_cutPiece hωt.contDiff hωt.support hM1 hMb hτ0 hτt hφ k
        le_rfl (le_mul_of_one_le_left hτ0.le one_le_two))
    rw [← hτ] at h1
    rw [one_mul]
    exact h1.trans (mul_le_mul_of_nonneg_left (hexp k hk) (mul_nonneg ha hw0))
  have hFcard : (F.card : ℝ) ≤ 441 * (K : ℝ) ^ 2 := by
    have h1 : F.card ≤ (2 * (8 * K + 2) + 1) ^ 2 := by
      rw [hFdef]
      exact (Finset.card_filter_le _ _).trans (card_box _ _).le
    have h2 : (F.card : ℝ) ≤ (2 * (8 * (K : ℝ) + 2) + 1) ^ 2 := by exact_mod_cast h1
    refine h2.trans ?_
    have h3 : 2 * (8 * (K : ℝ) + 2) + 1 ≤ 21 * K := by linear_combination 5 * hK1
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow] at h4
    exact h4.trans_eq (by norm_num)
  have hFbad : ((F.filter bad).card : ℝ) ≤ S.M := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 2 → ℤ, i = fun l => ⌊x l / (t / 4)⌋ := ⟨_, rfl⟩
    have hix : ‖(t / 4) • latticePoint i - x‖ ≤ t / 2 := by
      have := mem_box_floor.near_floor (show 0 < t / 4 by positivity) x
      rw [← hi] at this
      exact this.trans_eq (by ring)
    have hiN : ‖(t / 4) • latticePoint i‖ < 2 * S.N := by
      have := norm_le_norm_add_norm_sub' ((t / 4) • latticePoint i) x
      linear_combination this + hx + hix + (1 / 2 : ℝ) * ht1 + hN1
    have h1 := hfew.small j hj (ht ▸ htg) i (ht ▸ hiN)
    rw [← ht, ← hτ] at h1
    refine le_trans ?_ h1
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun k hk => ?_) ?_)
    · rw [Finset.coe_filter] at hk
      obtain ⟨hkF, hkb⟩ := hk
      rw [hFdef, Finset.mem_filter] at hkF
      refine ⟨?_, hkb⟩
      have := norm_sub_le_norm_sub_add_norm_sub ((τ / 4) • latticePoint k) x
        ((t / 4) • latticePoint i)
      rw [norm_sub_rev x] at this
      exact this.trans_lt ((add_lt_add_of_lt_of_le hkF.2 hix).trans_le
        (by linear_combination (1 / 2 : ℝ) * ht0.le))
    · refine (box (fun l => ⌊((t / 4) • latticePoint i) l / (τ / 4)⌋) (12 * K + 2)).finite_toSet
        |>.subset fun k hk => ?_
      refine mem_box_floor (by positivity) hk.1 (le_of_eq ?_)
      rw [← htτ]; push_cast; ring
  have hc00 : 0 ≤ c0 := zero_le_one.trans hc01
  have hsumb := sum_pieces F bad (fun k => c0 * S.rhs b fun y => c0⁻¹ • cutPiece ω τ k φ y)
    (C := c0) (G := S.lam kD LD * S.δ * (1 + a) * (2 * E) * S.weight τ)
    (B := a * S.weight τ * (2 * E)) (nF := 441 * (K : ℝ) ^ 2) (nB := S.M)
    hc00
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam0 hδ0) (add_nonneg zero_le_one ha))
      (by positivity)) hw0)
    (mul_nonneg (mul_nonneg ha hw0) (by positivity))
    (fun k hk h => by
      rw [abs_mul, abs_of_nonneg hc00]
      exact mul_le_mul_of_nonneg_left ((hgood k hk h).trans_eq (one_mul _)) hc00)
    (fun k hk h => by
      rw [abs_mul, abs_of_nonneg hc00]
      exact mul_le_mul_of_nonneg_left ((hbad k hk h).trans_eq (one_mul _)) hc00)
    hFcard hFbad
  refine hsumb.trans ?_
  -- the constants
  have hA0 : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 100).trans hA100
  have hMA : (8 * c0) ^ 2 ≤ S.M := by
    have h1 : (1 : ℝ) ≤ (S.N : ℝ) ^ 2 := one_le_pow₀ hN1
    refine hAc.trans ?_
    rw [Scales.M, eA]
    exact le_mul_of_one_le_right hA0 h1
  have hMK : S.M ^ 2 ≤ (K : ℝ) := by rw [hK]; exact_mod_cast hdy.le_K
  have hKM : (K : ℝ) ≤ 2 * S.M ^ 2 := by rw [hK]; exact_mod_cast hdy.K_lt.le
  have hbs := bad_small hc01 hMA hMK
  have hK2 : (K : ℝ) ^ 2 ≤ 4 * A ^ 4 * (A * P + 2) ^ 8 * l ^ 8 := by
    have hN : (S.N : ℝ) ≤ (A * P + 2) * l := by
      have h1 := hreg0.N_le
      rw [← hl, eA, eP] at h1
      exact h1.trans ((add_le_add le_rfl (le_mul_of_one_le_right zero_le_two hl1)).trans_eq
        (by ring))
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 8
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKM 2
    refine h3.trans ?_
    have e : (2 * S.M ^ 2) ^ 2 = 4 * A ^ 4 * (S.N : ℝ) ^ 8 := by rw [Scales.M, eA]; ring
    rw [e, mul_assoc (4 * A ^ 4), ← mul_pow (A * P + 2)]
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (pow_nonneg hA0 _))
  have hfin : c0 * (441 * (K : ℝ) ^ 2) * (2 * S.lam kD LD) ≤ S.lam (kD + 8) L := by
    have h1 : c0 * (441 * (K : ℝ) ^ 2) * (2 * S.lam kD LD) ≤
        c0 * (441 * (4 * A ^ 4 * (A * P + 2) ^ 8 * l ^ 8)) * (2 * S.lam kD LD) := by
      gcongr
    have e : c0 * (441 * (4 * A ^ 4 * (A * P + 2) ^ 8 * l ^ 8)) * (2 * S.lam kD LD) =
        (c0 * (441 * (4 * A ^ 4 * (A * P + 2) ^ 8)) * (2 * LD)) * l ^ (kD + 8) := by
      simp only [Scales.lam, ← hl, pow_add]; ring
    refine h1.trans (e.le.trans ?_)
    exact mul_le_mul_of_nonneg_right hLc (pow_nonneg (zero_le_one.trans hl1) _)
  have hM0 : 0 ≤ S.M := le_trans (sq_nonneg _) hMA
  exact step_arith (K2 := 441 * (K : ℝ) ^ 2) hc00 (by positivity) hlam0 hδ0 ha hE0.le
    hM0 (rpow_nonneg (Nat.cast_nonneg K) _) hw0 hwt hwK hwt0 hfin hbs
where
  step_arith {c0 K2 lD lam δ a E M q w wt : ℝ} (hc : 0 ≤ c0) (hK : 0 ≤ K2) (hlD : 0 ≤ lD)
      (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hE : 0 ≤ E) (hM : 0 ≤ M) (hq : 0 ≤ q) (hw0 : 0 ≤ w) (hw : w ≤ wt)
      (hwq : w ≤ q * wt) (hwt : 0 ≤ wt) (h1 : c0 * K2 * (2 * lD) ≤ lam)
      (h2 : M * q * (8 * c0) ≤ 1) :
      c0 * (K2 * (lD * δ * (1 + a) * (2 * E) * w) + M * (a * w * (2 * E))) ≤
        (lam * δ * (1 + a) + a / 4) * wt * E := by
    have h3 : c0 * (K2 * (lD * δ * (1 + a) * (2 * E) * w)) ≤ lam * δ * (1 + a) * wt * E := by
      have e : c0 * (K2 * (lD * δ * (1 + a) * (2 * E) * w)) =
          (c0 * K2 * (2 * lD)) * (δ * (1 + a) * E * w) := by ring
      have e2 : lam * δ * (1 + a) * wt * E = lam * (δ * (1 + a) * E * wt) := by ring
      have h4 : 0 ≤ δ * (1 + a) * E :=
        mul_nonneg (mul_nonneg hδ (add_nonneg zero_le_one ha)) hE
      have h5 : 0 ≤ lam := le_trans (mul_nonneg (mul_nonneg hc hK) (mul_nonneg zero_le_two hlD)) h1
      rw [e, e2]
      refine (mul_le_mul_of_nonneg_right h1 ?_).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw h4) h5)
      exact mul_nonneg h4 hw0
    have h6 : c0 * (M * (a * w * (2 * E))) ≤ a / 4 * wt * E := by
      have h7 : c0 * (M * (a * w * (2 * E))) ≤ c0 * (M * (a * (q * wt) * (2 * E))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwq ha) (mul_nonneg zero_le_two hE)) hM) hc
      have e : c0 * (M * (a * (q * wt) * (2 * E))) = (M * q * (8 * c0)) * (a / 4 * wt * E) := by
        ring
      refine h7.trans (e.le.trans (mul_le_of_le_one_left ?_ h2))
      exact mul_nonneg (mul_nonneg (div_nonneg ha zero_le_four) hwt) hE
    rw [mul_add]
    exact (add_le_add h3 h6).trans_eq (by ring)

end PlanarDrift
