module

public import PlanarDrift.Statements.Sharp.Hoeffding
import PlanarDrift.Proofs.Sharp.Basic
import PlanarDrift.Proofs.Sharp.Iterated.Hoeffding
import PlanarDrift.Proofs.Sharp.Iterated.Power
import PlanarDrift.Proofs.Model.SetupMaps
import PlanarDrift.Proofs.Elliptic.NormsBasic

/-! Target `Sharp.LocalSums.Stmt`: a sum of local variables with `N² ∑ b_z² ≤ C g^{1+c}` is
`o(g^{1/2})` almost surely along the powers of two, §13.1 and §13.1. From `Sharp.Hoeffding`, the
summability of `g^a`, `a > 1`, and the lemma of Borel and Cantelli. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PlanarDrift

namespace LocalSums

open SharpIterated

/-- `r₀ ≥ 1` for all large powers of two. -/
private lemma eventually_one_le_floor {η Q : ℝ} (hη : 0 < η) (hQ : 0 < Q) :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ ⌊coupling η Q (2 ^ n) ^ (1 / 10 : ℝ) * 2 ^ n⌋₊ := by
  set c := (η ^ 2 * Q / (4 * Real.pi))⁻¹ with hc
  filter_upwards [eventually_ge_atTop (⌈c⌉₊ + 1)] with n hn
  have hg := coupling_two_pow_pos hη hQ n
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
  have hcn : c ≤ n :=
    (Nat.le_ceil c).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 1) hn)
  have h1 : (coupling η Q (2 ^ n))⁻¹ ≤ ((2 : ℝ) ^ n) ^ 10 := by
    have h2 : (coupling η Q (2 ^ n))⁻¹ ≤ 2 * n := by
      rw [inv_coupling_two_pow, ← hc, two_mul]
      refine add_le_add hcn (mul_le_of_le_one_right n.cast_nonneg ?_)
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      linarith
    refine h2.trans ?_
    have h3 : 2 * n ≤ (2 ^ n) ^ 10 := by
      have h4 : n < 2 ^ n := Nat.lt_two_pow_self
      calc 2 * n ≤ 2 * 2 ^ n := by omega
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (n * 10) := Nat.pow_le_pow_right two_pos (by omega)
        _ = _ := pow_mul _ _ _
    exact_mod_cast h3
  have h5 : (1 : ℝ) ≤ coupling η Q (2 ^ n) ^ (1 / 10 : ℝ) * 2 ^ n := by
    have h6 : (((2 : ℝ) ^ n) ^ 10)⁻¹ ≤ coupling η Q (2 ^ n) := by
      rw [inv_le_comm₀ (by positivity) hg]; exact h1
    have h7 := Real.rpow_le_rpow (by positivity) h6 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have h8 : ((((2 : ℝ) ^ n) ^ 10)⁻¹) ^ (1 / 10 : ℝ) = ((2 : ℝ) ^ n)⁻¹ := by
      rw [Real.inv_rpow (by positivity), one_div,
        show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
        Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
    rw [h8] at h7
    have h9 := mul_le_mul_of_nonneg_right h7 (show (0 : ℝ) ≤ 2 ^ n by positivity)
    rwa [inv_mul_cancel₀ (by positivity)] at h9
  exact_mod_cast Nat.le_floor (by exact_mod_cast h5)

/-- `exp(-a g^{-c}) ≤ m! a^{-m} g^{cm}`. -/
private lemma exp_neg_le {a g c : ℝ} (ha : 0 < a) (hg : 0 < g) (m : ℕ) :
    Real.exp (-(a * g ^ (-c))) ≤ m.factorial / a ^ m * g ^ (c * m) := by
  have hx : 0 < a * g ^ (-c) := mul_pos ha (Real.rpow_pos_of_pos hg _)
  have h := Real.pow_div_factorial_le_exp _ hx.le m
  have h1 := inv_anti₀ (div_pos (pow_pos hx m) (Nat.cast_pos.2 m.factorial_pos)) h
  rw [← Real.exp_neg, inv_div] at h1
  refine h1.trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hg.le, neg_mul, Real.rpow_neg hg.le]
  field_simp

end LocalSums

open LocalSums SharpIterated in
/-- §13.1 and §13.1. -/
theorem Sharp.LocalSums.proof : Sharp.LocalSums.Stmt := by
  intro μ _ Q A Cst P η hμ hη S s X B K c hc hX hV
  have hQ : 0 < Q := hμ.nondegenerate
  have hg : ∀ n : ℕ, 0 < (S (2 ^ n)).g := fun n => coupling_two_pow_pos hη hQ n
  have hr : ∀ᶠ n : ℕ in atTop, 1 ≤ (S (2 ^ n)).r₀ := eventually_one_le_floor hη hQ
  -- one level `ε`
  have key : ∀ ε : ℝ, 0 < ε → ∀ᵐ b ∂μ, ∀ᶠ n in atTop,
      |∑ z ∈ s n, (X n z b - ∫ d, X n z d ∂μ)| ≤ ε * √(S (2 ^ n)).g := by
    intro ε hε
    set K' := max K 1 with hK'
    have hK0 : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
    set a := ε ^ 2 / (2 * K') with ha
    have ha0 : 0 < a := by positivity
    set m := ⌈2 / c⌉₊ with hm
    have hcm : 1 < c * m := by
      have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (2 / c)) hc.le
      rw [mul_div_cancel₀ _ hc.ne', ← hm] at h1
      linarith
    set f : ℕ → ℝ := fun n => 2 * (m.factorial / a ^ m * (S (2 ^ n)).g ^ (c * m)) with hf
    have hf0 : ∀ n, 0 ≤ f n := fun n => by
      have := Real.rpow_nonneg (hg n).le (c * m)
      positivity
    have hfs : Summable f :=
      ((Sharp.PowerSum.proof η Q (c * m) hη hQ hcm).mul_left _).mul_left _
    set E : ℕ → Set Drift := fun n =>
      {b | ε * √(S (2 ^ n)).g < |∑ z ∈ s n, (X n z b - ∫ d, X n z d ∂μ)|} with hE
    have hbound : ∀ᶠ n in atTop, μ (E n) ≤ ENNReal.ofReal (f n) := by
      filter_upwards [hX, hV, hr] with n hXn hVn hrn
      set V := ∑ z ∈ s n, B n z ^ 2 with hVdef
      have hV0 : 0 ≤ V := Finset.sum_nonneg fun z _ => sq_nonneg _
      rcases hV0.eq_or_lt with h0 | hVpos
      · have hz : ∀ᵐ b ∂μ, ∀ z ∈ s n, X n z b = 0 := by
          refine (Finset.eventually_all (s n)).2 fun z hz => ?_
          have hB : B n z = 0 := pow_eq_zero_iff two_ne_zero |>.1
            ((Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg _).1 h0.symm z hz)
          filter_upwards [(hXn z hz).2] with b hb
          rw [hB] at hb
          exact abs_nonpos_iff.1 hb
        have hi : ∀ z ∈ s n, ∫ d, X n z d ∂μ = 0 := fun z hz' =>
          integral_eq_zero_of_ae (hz.mono fun b hb => hb z hz')
        have : μ (E n) = 0 := by
          refine measure_eq_zero_iff_ae_notMem.2 (hz.mono fun b hb h => ?_)
          have h1 : ∑ z ∈ s n, (X n z b - ∫ d, X n z d ∂μ) = 0 :=
            Finset.sum_eq_zero fun z hz' => by rw [hb z hz', hi z hz', sub_zero]
          change ε * √(S (2 ^ n)).g < |∑ z ∈ s n, (X n z b - ∫ d, X n z d ∂μ)| at h
          rw [h1, abs_zero] at h
          exact h.not_ge (mul_nonneg hε.le (Real.sqrt_nonneg _))
        rw [this]
        exact zero_le
      have h := Sharp.Hoeffding.proof (S (2 ^ n)) hμ hrn (s n) (X n) (B n)
        (fun z hz => (hXn z hz).1) (fun z hz => (hXn z hz).2)
        (ε * √(S (2 ^ n)).g) (mul_nonneg hε.le (Real.sqrt_nonneg _))
      refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ two_pos.le))
      refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) (exp_neg_le ha0 (hg n) m)
      have hN : (0 : ℝ) < ((S (2 ^ n)).N + 1 : ℝ) ^ 2 := by positivity
      have hle : ((S (2 ^ n)).N + 1 : ℝ) ^ 2 * V ≤ K' * (S (2 ^ n)).g ^ (1 + c) :=
        hVn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (hg n).le _))
      rw [mul_pow, Real.sq_sqrt (hg n).le, ← hVdef, mul_assoc 2,
        le_div_iff₀ (mul_pos two_pos (mul_pos hN hVpos))]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle two_pos.le)
        (mul_nonneg ha0.le (Real.rpow_nonneg (hg n).le _))).trans_eq ?_
      rw [Real.rpow_add (hg n), Real.rpow_one, Real.rpow_neg (hg n).le, ha]
      have := (Real.rpow_pos_of_pos (hg n) c).ne'
      field_simp
    filter_upwards [SharpBasic.ae_eventually_notMem_of_le hfs hf0 hbound] with b hb
    exact hb.mono fun n h => not_lt.1 h
  have hall : ∀ᵐ b ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop,
      |∑ z ∈ s n, (X n z b - ∫ d, X n z d ∂μ)| ≤ 1 / ((k : ℝ) + 1) * √(S (2 ^ n)).g :=
    ae_all_iff.2 fun k => key _ (by positivity)
  filter_upwards [hall] with b hb ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hb k] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right hk.le (Real.sqrt_nonneg _))

end PlanarDrift
