module

public import PlanarDrift.Defs.Flow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The class `Λ` of constants, for the proofs of `Statements/Flow/Bonds.lean`: one number `Z`, a
power of `1 + log g⁻¹`, dominates all parameters of `IsRange` except `K`, and `Z^n ε K ≤ 1`, if `g`
is small (`ε = g^{49/100}`, `K ≤ 3 g^{-1/3}`; §7.2). -/

public section

open Filter Topology Set Real

namespace PlanarDrift.FlowBonds

/-- The common bound `Z` of the parameters, for all `K` in the range. -/
structure Dominates (Z ε : ℝ) (D₀ : ℕ) (K : ℝ) (ℓ : ℕ) (A : ℝ) : Prop where
  two_le : 2 ≤ Z
  const_le : (D₀ : ℝ) ≤ Z
  side_le : (ℓ : ℝ) ≤ Z
  log_le : 1 + log K ≤ Z
  log_sum_le : log (2 * (K + ℓ)) ≤ Z
  sum_le : K + ℓ ≤ Z * K
  size_le : A ≤ Z * ε

theorem tendsto_power (m : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun g : ℝ => (1 + log g⁻¹) ^ m * g ^ s) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, one_mul]
    have h := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
    rw [Real.zero_rpow hs.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : 0 < s / m := by positivity
  have h1 := tendsto_log_mul_rpow_nhdsGT_zero hr
  have h2 : Tendsto (fun g : ℝ => g ^ (s / m)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (s / m) (Or.inr hr.le)).tendsto
    rw [Real.zero_rpow hr.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 := (h2.sub h1).pow m
  rw [sub_zero, zero_pow hm.ne'] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg0 : (0 : ℝ) < g := hg
  have e : (g ^ (s / m)) ^ m = g ^ s := by
    rw [← rpow_natCast, ← rpow_mul hg0.le, div_mul_cancel₀ _ hm'.ne']
  rw [← e, ← mul_pow, log_inv]
  ring

/-- For given powers `L` in the data there is a number `Z`, depending on `g` only, with the
properties above; every power of it is of the class `Λ`, and `Z^n ε K ≤ 1` for small `g`. -/
theorem exists_scale (L D₀ n : ℕ) : ∃ (C : ℕ) (g₀ : ℝ) (Z : ℝ → ℝ), 0 < g₀ ∧
    ∀ (g σ K A : ℝ) (ℓ : ℕ), g ≤ g₀ → IsRange L g σ K ℓ A →
      Dominates (Z g) (g ^ (49 / 100 : ℝ)) D₀ K ℓ A ∧ Z g ^ n ≤ logs C g ∧
        Z g ^ n * (g ^ (49 / 100 : ℝ) * K) ≤ 1 := by
  set D : ℕ := L + D₀ + 10 with hD
  have h1 := (tendsto_power (D * n) (s := 49 / 100 - 1 / 3) (by norm_num)).const_mul
    ((D : ℝ) ^ n * 3)
  rw [mul_zero] at h1
  have h2 := h1.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨g₀, hg₀, h3⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h2
  refine ⟨D ^ n + D * n, g₀, fun g => D * (1 + log g⁻¹) ^ D, hg₀, fun g σ K A ℓ hg h => ?_⟩
  have hg1 := h.g_mem.1
  have hg2 : 0 ≤ log g⁻¹ := log_nonneg ((one_le_inv₀ hg1).2 h.g_mem.2.le)
  have hK := h.length_mem.1
  have hK0 : 0 < K := by linarith only [hK]
  set t := 1 + log g⁻¹ with ht
  have ht1 : 1 ≤ t := by linarith only [ht, hg2]
  have hDr : (D : ℝ) = L + D₀ + 10 := by push_cast [hD]; ring
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg _
  have hp1 : ∀ k : ℕ, 1 ≤ t ^ k := fun k => one_le_pow₀ ht1
  have hLD : t ^ L ≤ t ^ D := pow_le_pow_right₀ ht1 (by omega)
  have ht' : t ≤ t ^ D := le_self_pow₀ ht1 (by omega)
  have htD : 0 ≤ t ^ D := zero_le_one.trans (hp1 D)
  have cU (c : ℝ) (hc : c ≤ D) : c * t ^ D ≤ D * t ^ D := mul_le_mul_of_nonneg_right hc htD
  have hℓ : (ℓ : ℝ) ≤ L * t ^ L := h.side_le
  have hℓ' : (ℓ : ℝ) ≤ L * t ^ D := hℓ.trans (mul_le_mul_of_nonneg_left hLD hL0)
  have hℓ3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast h.three_le
  have hlogK : log K ≤ 2 + t := by
    have h5 : log K ≤ log (3 * g ^ (-(1 / 3) : ℝ)) := log_le_log hK0 h.length_mem.2
    rw [log_mul (by norm_num) (rpow_pos_of_pos hg1 _).ne', log_rpow hg1] at h5
    have h6 : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    rw [log_inv] at hg2 ht
    linarith
  have hε : 0 < g ^ (49 / 100 : ℝ) := rpow_pos_of_pos hg1 _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · linarith only [hp1 D, cU 2 (by linarith only [hDr, hL0, hD0])]
  · exact (le_mul_of_one_le_right hD0 (hp1 D)).trans (cU _ (by linarith only [hDr, hL0]))
  · exact hℓ'.trans (cU _ (by linarith only [hDr, hD0]))
  · linarith only [hlogK, ht', hp1 D, cU 4 (by linarith only [hDr, hL0, hD0])]
  · have h5 : 2 * (K + ℓ) ≤ 4 * K * ℓ := by
      have h1 : K ≤ K * ℓ := le_mul_of_one_le_right hK0.le (by linarith only [hℓ3])
      have h2 : (ℓ : ℝ) ≤ K * ℓ := le_mul_of_one_le_left (Nat.cast_nonneg ℓ) hK
      linarith only [h1, h2]
    have h6 := log_le_log (by positivity) h5
    rw [log_mul (x := 4 * K) (by positivity) (by positivity), log_mul (by norm_num) hK0.ne'] at h6
    have h7 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have h8 : log ℓ ≤ ℓ := by
      linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < ℓ by linarith only [hℓ3])]
    have h9 := cU (L + 6) (by linarith only [hDr, hD0])
    linarith only [h6, h7, h8, h9, hlogK, hℓ', ht', hp1 D]
  · have h5 : 1 + (ℓ : ℝ) ≤ D * t ^ D := by
      have h9 := cU (L + 1) (by linarith only [hDr, hD0])
      linarith only [h9, hℓ', hp1 D]
    have h6 : (ℓ : ℝ) ≤ ℓ * K := le_mul_of_one_le_right (Nat.cast_nonneg ℓ) hK
    exact (show K + ℓ ≤ (1 + ℓ) * K by linarith only [h6]).trans
      (mul_le_mul_of_nonneg_right h5 hK0.le)
  · refine h.size_le.trans (mul_le_mul_of_nonneg_right ?_ hε.le)
    simp only [logs]
    have : (L : ℝ) ≤ D := by linarith only [hDr, hD0]
    exact mul_le_mul this hLD (zero_le_one.trans (hp1 L)) (Nat.cast_nonneg D)
  · simp only [logs]
    rw [mul_pow, ← pow_mul]
    push_cast
    have h5 : (0 : ℝ) ≤ (D : ℝ) * n := by positivity
    calc (D : ℝ) ^ n * t ^ (D * n) ≤ ((D : ℝ) ^ n + D * n) * t ^ (D * n) := by
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h5)
            (zero_le_one.trans (hp1 _))
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by omega)) (by positivity)
  · have h5 : (D : ℝ) ^ n * 3 * (t ^ (D * n) * g ^ (49 / 100 - 1 / 3 : ℝ)) < 1 :=
      h3 ⟨hg1, hg⟩
    refine le_trans ?_ h5.le
    have h6 : g ^ (49 / 100 : ℝ) * K ≤ 3 * g ^ (49 / 100 - 1 / 3 : ℝ) := by
      calc _ ≤ g ^ (49 / 100 : ℝ) * (3 * g ^ (-(1 / 3) : ℝ)) := by gcongr; exact h.length_mem.2
        _ = 3 * (g ^ (49 / 100 : ℝ) * g ^ (-(1 / 3) : ℝ)) := by ring
        _ = _ := by rw [← rpow_add hg1]; congr 2
    calc (D * t ^ D) ^ n * (g ^ (49 / 100 : ℝ) * K)
        ≤ (D * t ^ D) ^ n * (3 * g ^ (49 / 100 - 1 / 3 : ℝ)) := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]; ring

end PlanarDrift.FlowBonds
