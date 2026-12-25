module

public import PlanarDrift.Proofs.Elliptic.SmallA.ChainTail
public import PlanarDrift.Proofs.Elliptic.SmallA.Linear
import PlanarDrift.Proofs.Elliptic.SmallB.Concentration
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! `BC.LinearResidual` (`u.BC.residual`, Step 2, §5.1): the norm of `r 𝐞_r^lin` in
`C^{.99}` of a square of side `r` has a Gaussian tail at the scale `η`. From the tails of
`Linear.lean` by the chaining of `ChainTail.lean`, for each component. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

open SmallA in
theorem BC.LinearResidual.proof : BC.LinearResidual.Stmt := by
  have h := BC.ConcentrationL2.proof
  obtain ⟨C₀, c, N, hC₀, hc, hN, htail⟩ := exists_linear_tails h
  obtain ⟨C₁, hC₁, hchain⟩ := exists_chain_tail hC₀ hc
  obtain ⟨D, hD, hlev⟩ := exists_level_constant hC₀
  set m := √(D / c) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  refine ⟨2 * (m * N + 2 * (C₁ * N)) + 2 * (C₁ * N), by positivity,
    fun μ _ Q η r hμ hη hr z q hq => ?_⟩
  set H := C₁ * (N * η) * √q with hH
  set M := m * √q * (N * η) with hM
  have hH0 : 0 ≤ H := by positivity
  have hM0 : 0 ≤ M := by positivity
  set A : Fin 2 → Set Drift := fun i => {b | M < |r * linearResidual μ η r b z i|} with hA
  set E : Fin 2 → Set Drift := fun i => {b | ¬ ∀ x ∈ openSquare z r, ∀ y ∈ openSquare z r,
    |r * linearResidual μ η r b x i - r * linearResidual μ η r b y i| ≤
      H * (‖x - y‖ / r) ^ (99 / 100 : ℝ)} with hE
  have hAi (i : Fin 2) : μ (A i) ≤ ENNReal.ofReal (Real.exp (-q) / 4) := by
    refine ((htail μ Q η r hμ hη hr i z z (m * √q) (by positivity)).1).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 := hlev q 0 hq
    have h2 : c * (m * √q) ^ 2 = D * q := by
      rw [mul_pow, hm, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
      field_simp
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, pow_zero] at h1
    rw [h2]
    linarith [Real.exp_pos (-q)]
  have hEi (i : Fin 2) : μ (E i) ≤ ENNReal.ofReal (Real.exp (-q) / 4) :=
    hchain μ (fun b x => r * linearResidual μ η r b x i) z r (N * η) hr (by positivity)
      (fun b => continuous_const.mul ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp
        (continuous_linearResidual hη.le hr b)))
      (fun x y t ht => (htail μ Q η r hμ hη hr i x y t ht).2) q hq
  have hsub : {b : Drift | ENNReal.ofReal ((2 * (m * N + 2 * (C₁ * N)) + 2 * (C₁ * N)) * η * √q) <
      holderNorm (99 / 100) z r fun x => r • linearResidual μ η r b x} ⊆
      (A 0 ∪ A 1) ∪ (E 0 ∪ E 1) := by
    intro b hb
    by_contra hno
    simp only [mem_union, not_or] at hno
    have ha (i : Fin 2) : |r * linearResidual μ η r b z i| ≤ M := by
      fin_cases i
      · exact not_lt.1 hno.1.1
      · exact not_lt.1 hno.1.2
    have he (i : Fin 2) : ∀ x ∈ openSquare z r, ∀ y ∈ openSquare z r,
        |r * linearResidual μ η r b x i - r * linearResidual μ η r b y i| ≤
          H * (‖x - y‖ / r) ^ (99 / 100 : ℝ) := by
      fin_cases i
      · exact not_not.1 hno.2.1
      · exact not_not.1 hno.2.2
    have hz : z ∈ openSquare z r := fun i => by simpa using hr
    have hle := holderNorm_le (f := fun x => r • linearResidual μ η r b x) (α := 99 / 100)
      (M := 2 * (M + 2 * H)) (H := 2 * H) (z := z) (by norm_num) hr (by positivity)
      (by positivity)
      (fun x hx => Basic.norm_le_two_mul fun i => by
        have h1 := he i x hx z hz
        have h2 : (‖x - z‖ / r) ^ (99 / 100 : ℝ) ≤ 2 := by
          calc _ ≤ (2 : ℝ) ^ (99 / 100 : ℝ) := by
                refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
                rw [div_le_iff₀ hr]; exact norm_sub_le_of_mem hx hz
            _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have h3 : H * (‖x - z‖ / r) ^ (99 / 100 : ℝ) ≤ H * 2 := mul_le_mul_of_nonneg_left h2 hH0
        have h4 := abs_sub_abs_le_abs_sub (r * linearResidual μ η r b x i)
          (r * linearResidual μ η r b z i)
        change |r * linearResidual μ η r b x i| ≤ _
        linarith [ha i])
      (fun x hx y hy => by
        refine (Basic.norm_le_two_mul fun i => ?_).trans (le_of_eq (mul_assoc _ _ _).symm)
        exact he i x hx y hy)
    refine absurd hb (not_lt.2 (hle.trans (le_of_eq ?_)))
    congr 1
    rw [hM, hH]; ring
  calc _ ≤ μ ((A 0 ∪ A 1) ∪ (E 0 ∪ E 1)) := measure_mono hsub
    _ ≤ (μ (A 0) + μ (A 1)) + (μ (E 0) + μ (E 1)) := (measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ ≤ (ENNReal.ofReal (Real.exp (-q) / 4) + ENNReal.ofReal (Real.exp (-q) / 4)) +
        (ENNReal.ofReal (Real.exp (-q) / 4) + ENNReal.ofReal (Real.exp (-q) / 4)) :=
        add_le_add (add_le_add (hAi 0) (hAi 1)) (add_le_add (hEi 0) (hEi 1))
    _ = _ := by
        have h0 : 0 ≤ Real.exp (-q) / 4 := by positivity
        rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end PlanarDrift
