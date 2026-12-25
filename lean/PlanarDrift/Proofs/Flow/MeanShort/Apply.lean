module

public import PlanarDrift.Proofs.Flow.MeanShort.Pair
public import PlanarDrift.Proofs.Flow.Clusters.Weights

/-! One factor `T` between two bonds (`docs/mean-resolvent.md`, second part, "One factor"):
the datum on the right is a linear function up to a remainder, and `T` maps the linear functions to
odd sources. Also the sums of two parts, and the weights at `x - y` for `|x| ≤ ℓ`. -/

public section

open Filter Topology
open PlanarDrift.FlowSeries (latticePoint_sub)

namespace PlanarDrift.FlowMeanShort

open FlowBonds FlowMeanDot

/-- The data of the mean correction: its size, and its values at the coordinates. -/
structure Corr {ℓ : ℝ} (F a : ℝ) (I : SourceSpace →L[ℝ] ℝ) (ρ : SourceSpace → SourceSpace)
    (T : LocalSpace ℓ →L[ℝ] SourceSpace) : Prop where
  F_ge : 1 ≤ F
  a_nonneg : 0 ≤ a
  T_le : ∀ v, ‖T v‖ ≤ a * v.osc
  T_coord : ∀ j, ρ (T (LocalSpace.coord ℓ j)) = -T (LocalSpace.coord ℓ j)
  I_le : ∀ v, |I v| ≤ F * ‖v‖
  I_odd : ∀ v, ρ v = -v → I v = 0
  coord_le : ∀ j, (LocalSpace.coord ℓ j).osc ≤ F

variable {ℓ F a : ℝ} {I : SourceSpace →L[ℝ] ℝ} {ρ : SourceSpace → SourceSpace}
  {T : LocalSpace ℓ →L[ℝ] SourceSpace}

namespace Corr

variable (h : Corr F a I ρ T)
include h

theorem coord_norm (j : Fin 2) : ‖T (LocalSpace.coord ℓ j)‖ ≤ a * F :=
  (h.T_le _).trans (mul_le_mul_of_nonneg_left (h.coord_le j) h.a_nonneg)

omit h in
theorem split (D : LocalSpace ℓ) (c : Fin 2 → ℝ) :
    T D = T (D - lin ℓ c) + ∑ j, c j • T (LocalSpace.coord ℓ j) := by
  simp only [lin, map_sub, map_sum, map_smul]; abel

/-- The bound without parity. -/
theorem apply_le {Q : SourceSpace →L[ℝ] LocalSpace ℓ} {D : LocalSpace ℓ} {c : Fin 2 → ℝ}
    {p₀ p₁ r b : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (h0 : ∀ v, (Q v).osc ≤ p₀ * ‖v‖)
    (h1 : ∀ v, ρ v = -v → (Q v).osc ≤ p₁ * ‖v‖) (hD : (D - lin ℓ c).osc ≤ r)
    (hc : ∀ j, |c j| ≤ b) : (Q (T D)).osc ≤ p₀ * (a * r) + 2 * (b * (p₁ * (a * F))) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hc 0)
  rw [split D c, map_add, map_sum]
  refine (osc_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (h0 _).trans (mul_le_mul_of_nonneg_left ((h.T_le _).trans
      (mul_le_mul_of_nonneg_left hD h.a_nonneg)) hp₀)
  · refine (osc_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => b * (p₁ * (a * F)))
      fun j _ => ?_).trans_eq (by simp))
    rw [map_smul]
    exact (osc_smul_le _ _).trans (mul_le_mul (hc j) ((h1 _ (h.T_coord j)).trans
      (mul_le_mul_of_nonneg_left (h.coord_norm j) hp₁)) (osc_nonneg _) hb)

/-- The part which is odd in the position, for an even source. -/
theorem apply_sub_le {Q : SourceSpace →L[ℝ] LocalSpace ℓ} {D : LocalSpace ℓ} {c : Fin 2 → ℝ}
    {α : Fin 2 → ℝ} {Γ : SourceSpace → Fin 2 → ℝ} {e₂ e₃ r b : ℝ} (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃)
    (h2 : ∀ v, (Q v - I v • lin ℓ α).osc ≤ e₂ * ‖v‖)
    (h3 : ∀ v, ρ v = -v → (Q v - lin ℓ (Γ v)).osc ≤ e₃ * ‖v‖) (hD : (D - lin ℓ c).osc ≤ r)
    (hc : ∀ j, |c j| ≤ b) :
    (Q (T D) - (I (T D) • lin ℓ α + ∑ j, c j • lin ℓ (Γ (T (LocalSpace.coord ℓ j))))).osc ≤
      e₂ * (a * r) + 2 * (b * (e₃ * (a * F))) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hc 0)
  have hI : I (T D) = I (T (D - lin ℓ c)) := by
    rw [split D c, map_add, map_sum, Finset.sum_eq_zero fun j _ => ?_, add_zero]
    rw [map_smul, h.I_odd _ (h.T_coord j), smul_zero]
  have e : Q (T D) - (I (T D) • lin ℓ α + ∑ j, c j • lin ℓ (Γ (T (LocalSpace.coord ℓ j)))) =
      (Q (T (D - lin ℓ c)) - I (T (D - lin ℓ c)) • lin ℓ α) +
        ∑ j, c j • (Q (T (LocalSpace.coord ℓ j)) - lin ℓ (Γ (T (LocalSpace.coord ℓ j)))) := by
    rw [hI]
    conv_lhs => rw [split D c]
    simp only [map_add, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [e]
  refine (osc_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (h2 _).trans (mul_le_mul_of_nonneg_left ((h.T_le _).trans
      (mul_le_mul_of_nonneg_left hD h.a_nonneg)) he₂)
  · refine (osc_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => b * (e₃ * (a * F)))
      fun j _ => ?_).trans_eq (by simp))
    exact (osc_smul_le _ _).trans (mul_le_mul (hc j) ((h3 _ (h.T_coord j)).trans
      (mul_le_mul_of_nonneg_left (h.coord_norm j) he₃)) (osc_nonneg _) hb)

end Corr

/-- A family which is odd up to small errors: the odd parts at `y` and `-y` cancel. -/
theorem osc_hasSum_odd {f g : (Fin 2 → ℤ) → LocalSpace ℓ} {S : LocalSpace ℓ}
    {b : (Fin 2 → ℤ) → ℝ} {B : ℝ} (hS : HasSum f S) (hg : ∀ y, g (-y) = -g y)
    (hb : ∀ y, (f y - g y).osc ≤ b y) (hB : HasSum b B) : S.osc ≤ B := by
  have h1 := hS.add ((Equiv.neg (Fin 2 → ℤ)).hasSum_iff.2 hS)
  have h2 := hB.add ((Equiv.neg (Fin 2 → ℤ)).hasSum_iff.2 hB)
  have h3 := osc_hasSum_le h1 (fun y => ?_) h2
  · have h4 := osc_smul_le (1 / 2) (S + S)
    rw [show (1 / 2 : ℝ) • (S + S) = S by module, abs_of_pos (by norm_num)] at h4
    linarith
  · have e : f y + (f ∘ Equiv.neg (Fin 2 → ℤ)) y = (f y - g y) + (f (-y) - g (-y)) := by
      rw [hg]; simp only [Function.comp, Equiv.neg_apply]; abel
    rw [e]
    exact (osc_add_le _ _).trans (add_le_add (hb y) (hb (-y)))

/-- The weights at `x - y` and at `y`, for a bounded `x`. -/
structure Near (F M : ℝ) (x : Fin 2 → ℤ) : Prop where
  weight : ∀ (b : ℕ) (κ : ℝ) (y : Fin 2 → ℤ), b ≤ 2 → 0 ≤ κ → κ ≤ 1 / 4 →
    Bg.weight b κ M (x - y) ≤ F * Bg.weight b κ M y
  size_le : ∀ y, size (x - y) ≤ F * size y
  inv : ∀ (y : Fin 2 → ℤ) (n : ℕ), n ≤ 3 → (size (x - y))⁻¹ ^ n ≤ F * (size y)⁻¹ ^ n

theorem near_of {ℓ : ℕ} {F M : ℝ} (hℓ : 3 ≤ ℓ) (hM : ℓ ≤ M) (hF : 54 * (ℓ : ℝ) ^ 3 ≤ F)
    {x : Fin 2 → ℤ} (hx : ‖x‖ ≤ ℓ) : Near F M x := by
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hM0 : 0 < M := by linarith
  have hx' : ‖latticePoint x‖ ≤ 2 * ℓ :=
    (FlowDiff.norm_lattice_le x).trans (by linarith)
  have sx : size x ≤ 3 * ℓ := by unfold size; linarith
  have one : 1 ≤ 3 * (ℓ : ℝ) := by linarith
  have h1 : ∀ y, size (x - y) ≤ 3 * ℓ * size y := fun y => by
    have a1 := one_le_size y
    have a2 : size (x - y) ≤ ‖latticePoint x‖ + size y := by
      have := norm_sub_le (latticePoint x) (latticePoint y)
      rw [size, size, latticePoint_sub]; linarith
    nlinarith
  have h2 : ∀ y, size y ≤ 3 * ℓ * size (x - y) := fun y => by
    have := h1 (x - y); rwa [sub_sub_cancel] at this
  have h3 : ∀ y, (size (x - y))⁻¹ ≤ 3 * ℓ * (size y)⁻¹ := fun y => by
    rw [← div_eq_mul_inv, le_div_iff₀ (size_pos y), inv_mul_le_iff₀ (size_pos _), mul_comm]
    exact h2 y
  have h4 : ∀ (y : Fin 2 → ℤ) (n : ℕ), n ≤ 3 →
      (size (x - y))⁻¹ ^ n ≤ 27 * (ℓ : ℝ) ^ 3 * (size y)⁻¹ ^ n := fun y n hn => by
    have a1 := (inv_size (x - y)).1.le
    have a2 := (inv_size y).1.le
    calc _ ≤ (3 * ℓ * (size y)⁻¹) ^ n := pow_le_pow_left₀ a1 (h3 y) n
      _ = (3 * (ℓ : ℝ)) ^ n * (size y)⁻¹ ^ n := mul_pow _ _ _
      _ ≤ (3 * (ℓ : ℝ)) ^ 3 * (size y)⁻¹ ^ n := by gcongr
      _ = _ := by ring
  have p1 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have p0 : 0 ≤ (ℓ : ℝ) ^ 3 := by positivity
  refine ⟨fun b κ y hb h0 hκ => ?_, fun y => (h1 y).trans ?_, fun y n hn => (h4 y n hn).trans ?_⟩
  · have e : ∀ z : Fin 2 → ℤ, Bg.weight b κ M z =
        Real.exp (-(κ * ‖latticePoint z‖ / M)) * (size z)⁻¹ ^ b := fun z => by
      rw [Bg.weight, div_eq_mul_inv, inv_pow, size]
    have a1 : Real.exp (-(κ * ‖latticePoint (x - y)‖ / M)) ≤
        2 * Real.exp (-(κ * ‖latticePoint y‖ / M)) := by
      have b1 : ‖latticePoint y‖ ≤ 2 * M + ‖latticePoint (x - y)‖ := by
        have := norm_sub_le (latticePoint x) (latticePoint (x - y))
        rw [← latticePoint_sub, sub_sub_cancel] at this
        linarith
      have b2 : κ * ‖latticePoint y‖ / M ≤ 1 / 2 + κ * ‖latticePoint (x - y)‖ / M := by
        rw [div_le_iff₀ hM0, add_mul, div_mul_cancel₀ _ hM0.ne']
        nlinarith
      have b3 : Real.exp (1 / 2) ≤ 2 := by
        rw [← Real.le_log_iff_exp_le two_pos]
        linarith [Real.one_sub_inv_le_log_of_pos (zero_lt_two (α := ℝ))]
      calc _ ≤ Real.exp (1 / 2 + -(κ * ‖latticePoint y‖ / M)) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (1 / 2) * Real.exp (-(κ * ‖latticePoint y‖ / M)) := Real.exp_add _ _
        _ ≤ _ := by gcongr
    rw [e, e]
    have a2 := (inv_size (x - y)).1.le
    have a3 := (inv_size y).1.le
    calc _ ≤ 2 * Real.exp (-(κ * ‖latticePoint y‖ / M)) *
          (27 * (ℓ : ℝ) ^ 3 * (size y)⁻¹ ^ b) := by
            gcongr
            exact h4 y b (by omega)
      _ = 54 * (ℓ : ℝ) ^ 3 * (Real.exp (-(κ * ‖latticePoint y‖ / M)) * (size y)⁻¹ ^ b) := by ring
      _ ≤ _ := by gcongr
  · have := (size_pos y).le
    gcongr
    linarith
  · have := (inv_size y).1.le
    gcongr
    linarith

end PlanarDrift.FlowMeanShort
