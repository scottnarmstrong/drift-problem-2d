module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PlanarDrift.Statements.Flow.Bonds
public import PlanarDrift.Proofs.Flow.CouplingB.Approx
public import PlanarDrift.Proofs.Flow.CouplingB.SlopeShift
public import PlanarDrift.Proofs.Flow.CouplingB.Source
public import PlanarDrift.Proofs.Flow.Series.Data
public import PlanarDrift.Proofs.Flow.Bonds.Osc

/-! Step 4 of Proposition 7.10, §7.6: the bond `𝖱̄` between points with the difference `x`, where
`x` is close to `s` or to `-s`, at the lengths `K` and `K'`. Its leading part for `|s| > 10ℓ` is a
linear function with the slope `± γ ∇G(s)`, times the integral of the source; for `|s| ≤ 10ℓ` we
take zero. Everything is measured by the distance from the constants. -/

public section

open MeasureTheory Set
open PlanarDrift.FlowBonds (osc_le_norm)
open PlanarDrift.FlowSeries (norm_coord_le)

namespace PlanarDrift.CouplingB

/-- The slope `∂_j G(s)` for `|s| > 10ℓ`, and zero for the other points. -/
@[expose] noncomputable def farSlope (σ K : ℝ) (ℓ : ℕ) (j : Fin 2) (s : Fin 2 → ℤ) : ℝ :=
  {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}.indicator
    (fun x => freeSlope σ K j (latticePoint x)) s

/-- The operator `u ↦ (∫ u) ∑_j t_j x_j`. -/
@[expose] noncomputable def slopeBond (ℓ : ℕ) (I : SourceSpace →L[ℝ] ℝ) (t : Fin 2 → ℝ) :
    SourceSpace →L[ℝ] LocalSpace ℓ :=
  I.smulRight (∑ j, t j • LocalSpace.coord ℓ j)

theorem slopeBond_apply (ℓ : ℕ) (I : SourceSpace →L[ℝ] ℝ) (t : Fin 2 → ℝ) (u : SourceSpace) :
    slopeBond ℓ I t u = I u • ∑ j, t j • LocalSpace.coord ℓ j := rfl

theorem slopeBond_sub (ℓ : ℕ) (I : SourceSpace →L[ℝ] ℝ) (t t' : Fin 2 → ℝ) (u : SourceSpace) :
    slopeBond ℓ I t u - slopeBond ℓ I t' u = slopeBond ℓ I (fun j => t j - t' j) u := by
  simp only [slopeBond_apply, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_smul]

theorem osc_slopeBond_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (I : SourceSpace →L[ℝ] ℝ) {t : Fin 2 → ℝ} {B : ℝ}
    (ht : ∀ j, |t j| ≤ B) (u : SourceSpace) :
    (slopeBond ℓ I t u).osc ≤ 4 * (‖I‖ * ℓ * B) * ‖u‖ := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hB : 0 ≤ B := (abs_nonneg _).trans (ht 0)
  refine (osc_le_norm _).trans ?_
  rw [slopeBond_apply, norm_smul]
  have h1 : ‖∑ j, t j • LocalSpace.coord ℓ j‖ ≤ 2 * (B * (2 * ℓ)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two, two_mul]
    refine add_le_add ?_ ?_ <;>
    · rw [norm_smul]
      exact mul_le_mul (ht _) (norm_coord_le hℓ' _) (norm_nonneg _) hB
  calc _ ≤ ‖I‖ * ‖u‖ * (2 * (B * (2 * ℓ))) :=
        mul_le_mul (I.le_opNorm u) h1 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The weight at a point near `s`. -/
theorem weight_shift (a : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {M : ℝ} (hM : (ℓ : ℝ) ≤ M) {x s : Fin 2 → ℤ}
    (h : |‖latticePoint x‖ - ‖latticePoint s‖| ≤ 3 * ℓ) :
    Bg.weight a (1 / 10) M x ≤ 3 * (4 * ℓ) ^ a * Bg.weight a (1 / 10) M s ∧
      1 + ‖latticePoint x‖ ≤ 4 * ℓ * (1 + ‖latticePoint s‖) := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hM0 : 0 < M := by linarith
  set p := ‖latticePoint x‖
  set q := ‖latticePoint s‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine ⟨?_, by nlinarith⟩
  have e1 : Real.exp (-(1 / 10 * p / M)) ≤ 3 * Real.exp (-(1 / 10 * q / M)) := by
    have : Real.exp (-(1 / 10 * p / M)) ≤ Real.exp 1 * Real.exp (-(1 / 10 * q / M)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : 1 / 10 * q / M ≤ 1 + 1 / 10 * p / M := by
        rw [div_le_iff₀ hM0, add_mul, div_mul_cancel₀ _ hM0.ne']
        linarith
      linarith
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith [Real.exp_one_lt_d9]
  have e2 : 1 + q ≤ 4 * ℓ * (1 + p) := by nlinarith
  simp only [Bg.weight]
  rw [div_le_iff₀ (by positivity)]
  have e3 : (1 + q) ^ a ≤ (4 * ℓ) ^ a * (1 + p) ^ a := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e2 a
  have e4 : 1 ≤ (4 * (ℓ : ℝ)) ^ a * (1 + p) ^ a / (1 + q) ^ a :=
    (one_le_div (by positivity)).2 e3
  calc _ ≤ 3 * Real.exp (-(1 / 10 * q / M)) * 1 := by rw [mul_one]; exact e1
    _ ≤ 3 * Real.exp (-(1 / 10 * q / M)) * ((4 * (ℓ : ℝ)) ^ a * (1 + p) ^ a / (1 + q) ^ a) := by
        gcongr
    _ = _ := by ring

/-- From bounds of the distance from the constants to bounds in the operator norm. -/
theorem norm_comp_le {ℓ : ℕ} {B : LocalSpace ℓ →L[ℝ] SourceSpace} {a N : ℝ} (ha : ‖B‖ ≤ a)
    (h1 : B (LocalSpace.one ℓ) = 0) {X : SourceSpace →L[ℝ] LocalSpace ℓ}
    (hN : 0 ≤ N) (hX : ∀ u, (X u).osc ≤ N * ‖u‖) : ‖B.comp X‖ ≤ a * N := by
  have ha0 := (norm_nonneg B).trans ha
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine (norm_le_osc h1 ha (X u)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hX u) ha0

/-- A bond at the lengths `K` and `K'` with its leading part, in terms of the distance from the
constants. -/
structure OscApprox {ℓ : ℕ} (S δ ρ : ℝ) (X X' Y Y' : SourceSpace →L[ℝ] LocalSpace ℓ) : Prop where
  val : ∀ u, (X u).osc ≤ S * ‖u‖
  val' : ∀ u, (X' u).osc ≤ S * ‖u‖
  main : ∀ u, (Y u).osc ≤ S * ‖u‖
  main' : ∀ u, (Y' u).osc ≤ S * ‖u‖
  err : ∀ u, (X u - Y u).osc ≤ S * δ * ‖u‖
  err' : ∀ u, (X' u - Y' u).osc ≤ S * δ * ‖u‖
  dval : ∀ u, (X' u - X u).osc ≤ S * ρ * ‖u‖
  dmain : ∀ u, (Y' u - Y u).osc ≤ S * ρ * ‖u‖
  derr : ∀ u, (X' u - Y' u - (X u - Y u)).osc ≤ S * δ * ρ * ‖u‖

/-- An operator which vanishes on constants, after a bond. -/
theorem OscApprox.comp {ℓ : ℕ} {S δ ρ : ℝ} {X X' Y Y' : SourceSpace →L[ℝ] LocalSpace ℓ}
    (h : OscApprox S δ ρ X X' Y Y') (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    {B : LocalSpace ℓ →L[ℝ] SourceSpace} {a : ℝ} (ha : ‖B‖ ≤ a)
    (h1 : B (LocalSpace.one ℓ) = 0) :
    Approx (a * S) δ ρ (B.comp X) (B.comp X') (B.comp Y) (B.comp Y') := by
  refine ⟨norm_comp_le ha h1 hS h.val, norm_comp_le ha h1 hS h.val', norm_comp_le ha h1 hS h.main,
    norm_comp_le ha h1 hS h.main', ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_sub, mul_assoc]
    exact norm_comp_le ha h1 (by positivity) h.err
  · rw [← ContinuousLinearMap.comp_sub, mul_assoc]
    exact norm_comp_le ha h1 (by positivity) h.err'
  · rw [← ContinuousLinearMap.comp_sub, mul_assoc]
    exact norm_comp_le ha h1 (by positivity) h.dval
  · rw [← ContinuousLinearMap.comp_sub, mul_assoc]
    exact norm_comp_le ha h1 (by positivity) h.dmain
  · rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.comp_sub, mul_assoc, mul_assoc, ← mul_assoc S]
    exact norm_comp_le ha h1 (by positivity) h.derr

/-- The relative change between `K` and `K'` of a bond of length `|s|`. -/
@[expose] noncomputable def rate (K : ℝ) (s : Fin 2 → ℤ) : ℝ :=
  (K ^ 2)⁻¹ * (1 + ‖latticePoint s‖) ^ 2

/-- The relative error of the leading part of a bond of length `|s|`; `e = εK`. -/
@[expose] noncomputable def relErr (e : ℝ) (ℓ : ℕ) (s : Fin 2 → ℤ) : ℝ :=
  e + 11 * ℓ / (1 + ‖latticePoint s‖)

theorem rate_nonneg (K : ℝ) (s : Fin 2 → ℤ) : 0 ≤ rate K s := by unfold rate; positivity

theorem relErr_nonneg {e : ℝ} (he : 0 ≤ e) (ℓ : ℕ) (s : Fin 2 → ℤ) : 0 ≤ relErr e ℓ s := by
  unfold relErr; positivity

theorem abs_norm_sub_le {ℓ : ℕ} {x s : Fin 2 → ℤ} (h : ‖x - s‖ ≤ 2 * ℓ) :
    ‖latticePoint x - latticePoint s‖ ≤ 3 * ℓ := by
  have h1 : ∀ i, ((x i : ℝ) - s i) ^ 2 ≤ (2 * ℓ) ^ 2 := fun i => by
    have h2 := (norm_le_pi_norm (x - s) i).trans h
    rw [Pi.sub_apply, Int.norm_eq_abs] at h2
    push_cast at h2
    exact sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [latticePoint, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [h1 0, h1 1, sq_nonneg (ℓ : ℝ)]

end PlanarDrift.CouplingB
