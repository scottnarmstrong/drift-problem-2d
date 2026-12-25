module

public import PlanarDrift.Proofs.Flow.Bonds.KernelConv
public import PlanarDrift.Proofs.Flow.Bonds.Weights
public import PlanarDrift.Proofs.Bg.Kernels.YukawaMass
public import PlanarDrift.Proofs.Bg.Kernels.YukawaModulus
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! The bounds (7.19), §7.6, of the kernel of `(θ-σΔ)⁻¹`, `θ = K⁻²`, near the points of
`ℤ²`, with the weights of `Statements/Flow/Bonds.lean`, and those of the difference between `K` and
`K' ∈ [K, 2K]` (difference V2). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient

namespace PlanarDrift.FlowBonds

/-- The number `θ/σ` with `θ = K⁻²`. -/
@[expose] noncomputable def mass (σ K : ℝ) : ℝ := (K ^ 2)⁻¹ / σ

theorem mass_pos {σ K : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) : 0 < mass σ K := by
  have := hσ.1
  unfold mass; positivity

theorem le_sqrt_mass {σ K : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) :
    1 / (2 * K) ≤ √(mass σ K) ∧ (√(mass σ K))⁻¹ ≤ 2 * K ∧
      1 / 4 / K ≤ √(mass σ K) / 2 - 1 / 10 / K := by
  have h1 := hσ.1
  have h2 := hσ.2
  have hK0 : 0 < K := by linarith
  have h3 : 7 / 10 / K ≤ √(mass σ K) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h4 : (7 / 10 : ℝ) ^ 2 ≤ σ⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by linarith)]
      linarith
    have h5 : 0 ≤ (K ^ 2)⁻¹ := by positivity
    calc _ = (K ^ 2)⁻¹ * (7 / 10 : ℝ) ^ 2 := by rw [div_pow, div_eq_mul_inv, mul_comm]
      _ ≤ (K ^ 2)⁻¹ * σ⁻¹ := mul_le_mul_of_nonneg_left h4 h5
      _ = _ := by rw [mass, div_eq_mul_inv]
  have h0 : 0 < K⁻¹ := by positivity
  have h4 : 1 / (2 * K) ≤ √(mass σ K) := by
    refine le_trans ?_ h3
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; nlinarith
  refine ⟨h4, ?_, ?_⟩
  · have := inv_anti₀ (by positivity) h4
    simpa using this
  · have e : ∀ c : ℝ, c / K = c * K⁻¹ := fun c => div_eq_mul_inv c K
    rw [e] at h3
    rw [e, e]
    linarith

theorem norm_square_le {z a : Plane} {l : ℝ} (hz : z ∈ openSquare a l) : ‖z - a‖ ≤ 3 / 4 * l := by
  have h0 := hz 0
  have h1 := hz 1
  have hl : 0 ≤ l := by linarith [abs_nonneg (z 0 - a 0)]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg (z 0 - a 0), abs_nonneg (z 1 - a 1)]

/-- The decay of the kernel near the point `x`, §7.3, with the length `K + ℓ`. -/
theorem exp_le_weight {σ K : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (x : Fin 2 → ℤ) {z : Plane} (hz : z ∈ openSquare (latticePoint x) (ℓ + 3)) :
    Real.exp (-(√(mass σ K) * ‖z‖ / 2)) ≤ 3 * Bg.weight 0 (1 / 4) (K + ℓ) x := by
  have hK0 : 0 < K := by linarith
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 := (le_sqrt_mass hσ hK).2.2
  have h2 := norm_square_le hz
  have h3 : ‖latticePoint x‖ ≤ ‖z‖ + 3 / 4 * (ℓ + 3) := by
    have := norm_sub_le z (z - latticePoint x)
    rw [sub_sub_cancel] at this
    linarith
  have h4 : 1 / 4 * ‖latticePoint x‖ / (K + ℓ) ≤ √(mass σ K) * ‖z‖ / 2 + 1 := by
    have h5 : 1 / 4 / (K + ℓ) ≤ √(mass σ K) / 2 := by
      have h6 : 1 / 4 / (K + ℓ) ≤ 1 / 4 / K := by gcongr; linarith
      have h7 : 0 < 1 / 10 / K := by positivity
      linarith
    have h8 : 1 / 4 / (K + ℓ) * (3 / 4 * (ℓ + 3)) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
    calc _ = 1 / 4 / (K + ℓ) * ‖latticePoint x‖ := by ring
      _ ≤ 1 / 4 / (K + ℓ) * (‖z‖ + 3 / 4 * (ℓ + 3)) := by gcongr
      _ = 1 / 4 / (K + ℓ) * ‖z‖ + 1 / 4 / (K + ℓ) * (3 / 4 * (ℓ + 3)) := by ring
      _ ≤ √(mass σ K) / 2 * ‖z‖ + 1 := by gcongr
      _ = _ := by ring
  rw [Bg.weight, pow_zero, div_one]
  calc _ ≤ Real.exp (1 + -(1 / 4 * ‖latticePoint x‖ / (K + ℓ))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 1 * Real.exp (-(1 / 4 * ‖latticePoint x‖ / (K + ℓ))) := Real.exp_add _ _
    _ ≤ _ := by gcongr; exact Real.exp_one_lt_three.le

/-- The logarithm of the kernel. -/
theorem posLog_le {σ K : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) {t : ℝ} (ht : 0 < t) :
    Real.posLog (√(mass σ K) * t)⁻¹ ≤ 1 + Real.log K + t⁻¹ := by
  have hK0 : 0 < K := by linarith
  have hm := Real.sqrt_pos.2 (mass_pos hσ hK)
  have h0 : 0 ≤ Real.log K := Real.log_nonneg hK
  rw [mul_inv]
  refine Real.posLog_mul.trans (add_le_add ?_ ?_)
  · rw [Real.posLog_def]
    refine max_le (by change (0 : ℝ) ≤ _; linarith) ?_
    refine (Real.log_le_log (by positivity) (le_sqrt_mass hσ hK).2.1).trans ?_
    rw [Real.log_mul (by norm_num) hK0.ne']
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  · rw [Real.posLog_def]
    have h1 : 0 < t⁻¹ := by positivity
    exact max_le h1.le ((Real.log_le_sub_one_of_pos h1).trans (by linarith))

/-- All bounds of the kernel at one length: the function, the gradient and the second derivatives,
with the decay `e`. -/
theorem exists_kernel_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ K : ℝ) (z : Plane), σ ∈ Icc (1 / 2 : ℝ) 2 →
    1 ≤ K → z ≠ 0 →
    ‖yukawa (mass σ K) z‖ ≤
      C * (1 + Real.log K) * (1 + ‖z‖⁻¹) * Real.exp (-(√(mass σ K) * ‖z‖ / 2)) ∧
    ‖∇ (yukawa (mass σ K)) z‖ ≤ C * ‖z‖⁻¹ * Real.exp (-(√(mass σ K) * ‖z‖ / 2)) ∧
    ‖fderiv ℝ (∇ (yukawa (mass σ K))) z‖ ≤
      C * (‖z‖ ^ 2)⁻¹ * Real.exp (-(√(mass σ K) * ‖z‖ / 2)) := by
  obtain ⟨-, ⟨C, hC⟩, h3⟩ := Bg.YukawaDeriv.proof
  obtain ⟨C₁, hC₁⟩ := h3 1 le_rfl
  obtain ⟨C₂, hC₂⟩ := h3 2 (by norm_num)
  refine ⟨1 + 2 * |C| + |C₁| + |C₂|, by linarith [abs_nonneg C, abs_nonneg C₁, abs_nonneg C₂],
    fun σ K z hσ hK hz => ?_⟩
  have hm := mass_pos hσ hK
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h0 := Real.log_nonneg hK
  have hi : 0 < ‖z‖⁻¹ := by positivity
  have a0 := abs_nonneg C
  have a1 := abs_nonneg C₁
  have a2 := abs_nonneg C₂
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.norm_of_nonneg (Kernels.yukawa_nonneg _ z)]
    refine (hC _ z hm hz).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h5 := posLog_le hσ hK hz'
    have h6 : 0 ≤ Real.posLog (√(mass σ K) * ‖z‖)⁻¹ := Real.posLog_nonneg
    calc C * (1 + Real.posLog (√(mass σ K) * ‖z‖)⁻¹)
        ≤ |C| * (1 + (1 + Real.log K + ‖z‖⁻¹)) := by
          gcongr
          exact le_abs_self C
      _ ≤ |C| * (2 * ((1 + Real.log K) * (1 + ‖z‖⁻¹))) := by
          gcongr
          nlinarith [mul_nonneg h0 hi.le]
      _ ≤ (1 + 2 * |C| + |C₁| + |C₂|) * ((1 + Real.log K) * (1 + ‖z‖⁻¹)) := by
          have h7 : 0 ≤ (1 + Real.log K) * (1 + ‖z‖⁻¹) := by positivity
          nlinarith [mul_nonneg a1 h7, mul_nonneg a2 h7]
      _ = _ := by ring
  · rw [Basic.norm_gradient_eq_iteratedFDeriv]
    refine (hC₁ _ z hm hz).trans ?_
    rw [pow_one, div_eq_mul_inv]
    gcongr
    linarith [le_abs_self C₁]
  · rw [Kernels.norm_fderiv_gradient]
    refine (hC₂ _ z hm hz).trans ?_
    rw [div_eq_mul_inv]
    gcongr
    linarith [le_abs_self C₂]

theorem mass_le {σ K K' : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K) (h : K ≤ K') :
    mass σ K' ≤ mass σ K ∧ mass σ K - mass σ K' ≤ 2 * (K ^ 2)⁻¹ := by
  have h1 := hσ.1
  have hK0 : 0 < K := by linarith
  have h2 : mass σ K' ≤ mass σ K := by unfold mass; gcongr
  refine ⟨h2, ?_⟩
  have h3 : 0 ≤ mass σ K' := (mass_pos hσ (hK.trans h)).le
  have h4 : mass σ K ≤ 2 * (K ^ 2)⁻¹ := by
    unfold mass
    rw [div_le_iff₀ (by linarith)]
    have : 0 < (K ^ 2)⁻¹ := by positivity
    nlinarith
  linarith

/-- The bounds of the difference of the kernels at the lengths `K ≤ K'`. -/
theorem exists_kernel_sub_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ K K' : ℝ) (z : Plane),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → z ≠ 0 →
    ‖∇ (yukawa (mass σ K')) z - ∇ (yukawa (mass σ K)) z‖ ≤
      C * (K ^ 2)⁻¹ * (1 + Real.log K') * (1 + ‖z‖) * Real.exp (-(√(mass σ K') * ‖z‖ / 2)) ∧
    ‖fderiv ℝ (fun w => ∇ (yukawa (mass σ K')) w - ∇ (yukawa (mass σ K)) w) z‖ ≤
      C * (K ^ 2)⁻¹ * (1 + Real.log K') * (1 + ‖z‖⁻¹) *
        Real.exp (-(√(mass σ K') * ‖z‖ / 2)) := by
  obtain ⟨-, -, -, C, hC⟩ := Bg.YukawaMass.proof
  refine ⟨1 + 4 * |C|, by linarith [abs_nonneg C], fun σ K K' z hσ hK hKK hz => ?_⟩
  have hK' := hK.trans hKK
  have hm := mass_pos hσ hK
  have hm' := mass_pos hσ hK'
  obtain ⟨hle, hd⟩ := mass_le hσ hK hKK
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h0 := Real.log_nonneg hK'
  have a0 := abs_nonneg C
  have hK2 : 0 < (K ^ 2)⁻¹ := by positivity
  have hgrad : ∀ w : Plane, w ≠ 0 → ∇ (fun y => yukawa (mass σ K') y - yukawa (mass σ K) y) w =
      ∇ (yukawa (mass σ K')) w - ∇ (yukawa (mass σ K)) w := fun w hw => by
    have h1 := (Kernels.differentiableAt_yukawa hm' hw).hasFDerivAt.sub
      (Kernels.differentiableAt_yukawa hm hw).hasFDerivAt
    rw [gradient, gradient, gradient, ← map_sub]
    congr 1
    exact h1.fderiv
  have h5 := posLog_le hσ hK' hz'
  have h6 : 0 ≤ Real.posLog (√(mass σ K') * ‖z‖)⁻¹ := Real.posLog_nonneg
  have key : ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      ‖iteratedFDeriv ℝ n (fun y => yukawa (mass σ K') y - yukawa (mass σ K) y) z‖ ≤
        2 * |C| * (K ^ 2)⁻¹ * (‖z‖ ^ 2 / ‖z‖ ^ n * (2 + Real.log K' + ‖z‖⁻¹)) *
          Real.exp (-(√(mass σ K') * ‖z‖ / 2)) := by
    intro n h1 h3
    refine (hC _ _ z n hm' hle hz h1 h3).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    calc C * (mass σ K - mass σ K') * ‖z‖ ^ 2 / ‖z‖ ^ n *
          (1 + Real.posLog (√(mass σ K') * ‖z‖)⁻¹)
        ≤ |C| * (2 * (K ^ 2)⁻¹) * ‖z‖ ^ 2 / ‖z‖ ^ n * (1 + (1 + Real.log K' + ‖z‖⁻¹)) := by
          have : 0 ≤ mass σ K - mass σ K' := by linarith
          gcongr
          exact le_abs_self C
      _ = _ := by ring
  have hc : 0 ≤ 2 * |C| * (K ^ 2)⁻¹ := by positivity
  constructor
  · rw [← hgrad z hz, Basic.norm_gradient_eq_iteratedFDeriv]
    refine (key 1 le_rfl (by norm_num)).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have e : ‖z‖ ^ 2 / ‖z‖ ^ 1 * (2 + Real.log K' + ‖z‖⁻¹) = (2 + Real.log K') * ‖z‖ + 1 := by
      field_simp
    rw [e]
    have h7 : (2 + Real.log K') * ‖z‖ + 1 ≤ 2 * ((1 + Real.log K') * (1 + ‖z‖)) := by
      nlinarith [mul_nonneg h0 hz'.le]
    calc _ ≤ 2 * |C| * (K ^ 2)⁻¹ * (2 * ((1 + Real.log K') * (1 + ‖z‖))) := by gcongr
      _ ≤ (1 + 4 * |C|) * (K ^ 2)⁻¹ * ((1 + Real.log K') * (1 + ‖z‖)) := by
        have h8 : 0 ≤ (K ^ 2)⁻¹ * ((1 + Real.log K') * (1 + ‖z‖)) := by positivity
        nlinarith
      _ = _ := by ring
  · have e2 : (fun w => ∇ (yukawa (mass σ K')) w - ∇ (yukawa (mass σ K)) w) =ᶠ[nhds z]
        ∇ (fun y => yukawa (mass σ K') y - yukawa (mass σ K) y) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact (hgrad w hw).symm
    rw [e2.fderiv_eq, Kernels.norm_fderiv_gradient]
    refine (key 2 (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [div_self (by positivity), one_mul]
    have hi : 0 < ‖z‖⁻¹ := by positivity
    have h7 : 2 + Real.log K' + ‖z‖⁻¹ ≤ 2 * ((1 + Real.log K') * (1 + ‖z‖⁻¹)) := by
      nlinarith [mul_nonneg h0 hi.le]
    calc _ ≤ 2 * |C| * (K ^ 2)⁻¹ * (2 * ((1 + Real.log K') * (1 + ‖z‖⁻¹))) := by gcongr
      _ ≤ (1 + 4 * |C|) * (K ^ 2)⁻¹ * ((1 + Real.log K') * (1 + ‖z‖⁻¹)) := by
        have h8 : 0 ≤ (K ^ 2)⁻¹ * ((1 + Real.log K') * (1 + ‖z‖⁻¹)) := by positivity
        nlinarith
      _ = _ := by ring

end PlanarDrift.FlowBonds
