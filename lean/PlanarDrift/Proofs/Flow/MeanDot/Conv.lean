module

public import PlanarDrift.Proofs.Flow.Bonds.Osc

/-! The convolution of a bond with a family of sources, measured by the distance from the constants
(`docs/mean-resolvent.md`): the crude bound, the bound with the subtraction for an even
family of integrals, and the absorption of a small multiple of the unknown. -/

public section

open Filter Topology

namespace PlanarDrift.FlowMeanDot

open FlowBonds

variable {ℓ : ℝ} {Q : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} {ν : (Fin 2 → ℤ) → SourceSpace}
  {S : LocalSpace ℓ} {x : Fin 2 → ℤ} {p n m : (Fin 2 → ℤ) → ℝ} {c d e A B B' F : ℝ}

theorem osc_conv (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : ∀ z, 0 ≤ p z)
    (hQ : ∀ z v, (Q z v).osc ≤ c * p z * ‖v‖) (hν : ∀ y, ‖ν y‖ ≤ d * n y)
    (hs : (Summable fun y => p (x - y) * n y) ∧ ∑' y, p (x - y) * n y ≤ B)
    (hS : HasSum (fun y => Q (x - y) (ν y)) S) : S.osc ≤ c * d * B := by
  refine (osc_hasSum_le hS (fun y => ?_) (hs.1.mul_left (c * d)).hasSum).trans ?_
  · calc _ ≤ c * p (x - y) * ‖ν y‖ := hQ _ _
      _ ≤ c * p (x - y) * (d * n y) :=
        mul_le_mul_of_nonneg_left (hν y) (mul_nonneg hc (hp _))
      _ = _ := by ring
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hc hd)

/-- An odd family has the sum zero. -/
theorem hasSum_zero_of_odd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin 2 → ℤ) → V} (hf : Summable f) (h : ∀ y, f (-y) = -f y) : HasSum f 0 := by
  have h1 := (Equiv.neg (Fin 2 → ℤ)).hasSum_iff.2 hf.hasSum
  have h2 : HasSum (fun y => -f y) (∑' y, f y) := hasSum_congr' h1 fun y => (h y).symm
  have h3 := h2.unique hf.hasSum.neg
  have h4 : ∑' y, f y = 0 := by
    have h5 := eq_neg_iff_add_eq_zero.1 h3
    rw [← two_smul ℝ] at h5
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  rw [← h4]
  exact hf.hasSum

/-- The convolution of a bond with an even family. The part of the first order of the bond at `-y`
gives zero after the summation. -/
theorem osc_conv_near {I : SourceSpace →L[ℝ] ℝ} {α : Fin 2 → (Fin 2 → ℤ) → ℝ}
    {w : Fin 2 → LocalSpace ℓ} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hF : 0 ≤ F)
    (hp : ∀ z, 0 ≤ p z) (hm : ∀ z, 0 ≤ m z)
    (hQ : ∀ z v, (Q z v - I v • ∑ j, α j z • w j).osc ≤ c * p z * ‖v‖)
    (hα : ∀ j y, |α j (x - y) - α j (-y)| ≤ e * m y) (hodd : ∀ j y, α j (-y) = -α j y)
    (hA : ∀ j y, |α j y| ≤ A) (hI : ∀ v, |I v| ≤ F * ‖v‖) (hw : ∀ j, (w j).osc ≤ F)
    (hν : ∀ y, ‖ν y‖ ≤ d * n y) (heven : ∀ y, I (ν (-y)) = I (ν y)) (hn : Summable n)
    (hs : (Summable fun y => p (x - y) * n y) ∧ ∑' y, p (x - y) * n y ≤ B)
    (hs' : (Summable fun y => m y * n y) ∧ ∑' y, m y * n y ≤ B')
    (hS : HasSum (fun y => Q (x - y) (ν y)) S) :
    S.osc ≤ c * d * B + 2 * F ^ 2 * e * d * B' := by
  set f : (Fin 2 → ℤ) → LocalSpace ℓ := fun y => I (ν y) • ∑ j, α j (-y) • w j with hf
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 0)
  have h0 : HasSum f 0 := by
    refine hasSum_zero_of_odd (Summable.of_norm_bounded
      (hn.mul_left (F * d * ∑ j, A * ‖w j‖)) fun y => ?_) fun y => ?_
    · rw [hf, norm_smul, Real.norm_eq_abs]
      have h1 : ‖∑ j, α j (-y) • w j‖ ≤ ∑ j, A * ‖w j‖ := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hA j _) (norm_nonneg _))
      have h2 : |I (ν y)| ≤ F * (d * n y) := (hI _).trans (by gcongr; exact hν y)
      calc _ ≤ F * (d * n y) * ∑ j, A * ‖w j‖ :=
            mul_le_mul h2 h1 (norm_nonneg _) ((abs_nonneg _).trans h2)
        _ = _ := by ring
    · simp only [hf, heven, hodd, neg_neg, neg_smul, Finset.sum_neg_distrib, smul_neg]
  have h1 := hS.sub h0
  rw [sub_zero] at h1
  refine (osc_hasSum_le h1 (fun y => ?_)
    ((hs.1.mul_left (c * d)).add (hs'.1.mul_left (2 * F ^ 2 * e * d))).hasSum).trans ?_
  · have e1 : Q (x - y) (ν y) - f y = (Q (x - y) (ν y) - I (ν y) • ∑ j, α j (x - y) • w j) +
        I (ν y) • ∑ j, (α j (x - y) - α j (-y)) • w j := by
      simp only [hf, sub_smul, Finset.sum_sub_distrib, smul_sub]; abel
    rw [e1]
    refine (osc_add_le _ _).trans (add_le_add ?_ ?_)
    · calc _ ≤ c * p (x - y) * ‖ν y‖ := hQ _ _
        _ ≤ c * p (x - y) * (d * n y) :=
          mul_le_mul_of_nonneg_left (hν y) (mul_nonneg hc (hp _))
        _ = _ := by ring
    · have h2 : (∑ j, (α j (x - y) - α j (-y)) • w j).osc ≤ 2 * (e * m y * F) := by
        refine (osc_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ => e * m y * F) fun j _ => ?_).trans_eq
          (by simp)
        exact (osc_smul_le _ _).trans (mul_le_mul (hα j y) (hw j) (osc_nonneg _)
          (mul_nonneg he (hm y)))
      have h3 : |I (ν y)| ≤ F * (d * n y) := (hI _).trans (by gcongr; exact hν y)
      calc _ ≤ |I (ν y)| * (2 * (e * m y * F)) :=
            (osc_smul_le _ _).trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ ≤ F * (d * n y) * (2 * (e * m y * F)) :=
          mul_le_mul_of_nonneg_right h3 (by have := hm y; positivity)
        _ = _ := by ring
  · rw [(hs.1.mul_left _).tsum_add (hs'.1.mul_left _), tsum_mul_left, tsum_mul_left]
    have := hs.2
    have := hs'.2
    gcongr

/-- Absorption: a finite bound which improves itself. -/
theorem absorb {ι : Type*} {f w : ι → ℝ} {a t₀ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t₀)
    (hw : ∀ i, 0 ≤ w i)
    (h0 : ∀ i, f i ≤ t₀ * w i)
    (step : ∀ t, 0 ≤ t → (∀ i, f i ≤ t * w i) → ∀ i, f i ≤ (a + t / 2) * w i) (i : ι) :
    f i ≤ 2 * a * w i := by
  have h : ∀ (n : ℕ) (i : ι), f i ≤ (2 * a + t₀ * (1 / 2) ^ n) * w i := by
    intro n
    induction n with
    | zero =>
      intro i
      refine (h0 i).trans (mul_le_mul_of_nonneg_right ?_ (hw i))
      rw [pow_zero]; linarith
    | succ n ih =>
      intro i
      refine (step _ (by positivity) ih i).trans_eq ?_
      rw [pow_succ]; ring
  have h1 : Tendsto (fun n : ℕ => (2 * a + t₀ * (1 / 2) ^ n) * w i) atTop
      (𝓝 ((2 * a + t₀ * 0) * w i)) :=
    ((tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).const_mul t₀)).mul_const _)
  rw [mul_zero, add_zero] at h1
  exact ge_of_tendsto' h1 fun n => h n i

end PlanarDrift.FlowMeanDot
