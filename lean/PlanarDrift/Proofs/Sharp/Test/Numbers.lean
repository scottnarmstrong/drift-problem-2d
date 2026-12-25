module

public import PlanarDrift.Statements.Sharp.Test

/-! Section 13: the powers of `g` which occur in the assembly of l.SH.test. With `t = g^{2/25}`,
every error of the proof is at most a constant times `t g^{1/2}`. -/

public section

open Set

namespace PlanarDrift.SharpTest

/-- The bounds by `t = g^{2/25}`. -/
structure Sizes (S : Scales) (t : ℝ) : Prop where
  t_pos : 0 < t
  h_pos : 0 < S.h
  δ_pos : 0 < S.δ
  g_le : S.g ≤ t
  h_le : S.h ≤ t
  δ_le : S.δ ≤ t
  ratio : S.δ / S.h ^ 2 ≤ 4 * t
  ratio_sq : (S.δ / S.h ^ 2) ^ 2 ≤ 16 * (t * √S.g)
  hδ : S.h * S.δ ≤ t * √S.g
  g_le' : S.g ≤ t * √S.g
  Nδ : S.N * S.δ ≤ t
  δ_le' : S.δ ≤ t * S.g ^ (2 / 5 : ℝ)

lemma sizes {S : Scales} (h : Sharp.IsLarge S (1 / 100)) : Sizes S (S.g ^ (2 / 25 : ℝ)) := by
  have hg := h.g_pos
  have hg1 : S.g ≤ 1 := h.g_le.trans (by norm_num)
  have mono : ∀ {a b : ℝ}, b ≤ a → S.g ^ a ≤ S.g ^ b := fun hab =>
    Real.rpow_le_rpow_of_exponent_ge hg hg1 hab
  have hsq : 0 < √S.g := Real.sqrt_pos.2 hg
  have hδ0 : 0 < S.δ := hsq.trans_le (h.sqrt_le.trans h.D_le)
  have hh0 : 0 < S.h := (by positivity : 0 < S.g ^ (1 / 10 : ℝ) / 2).trans_le h.le_h
  have hδ : S.δ ≤ S.g ^ (49 / 100 : ℝ) := h.δ_le.trans_eq (by norm_num)
  have hh2 : S.g ^ (1 / 5 : ℝ) / 4 ≤ S.h ^ 2 := by
    calc _ = (S.g ^ (1 / 10 : ℝ) / 2) ^ 2 := by
          rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h.le_h 2
  have hr : S.δ / S.h ^ 2 ≤ 4 * S.g ^ (29 / 100 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc S.δ ≤ S.g ^ (49 / 100 : ℝ) := hδ
      _ = 4 * S.g ^ (29 / 100 : ℝ) * (S.g ^ (1 / 5 : ℝ) / 4) := by
        rw [show (49 / 100 : ℝ) = 29 / 100 + 1 / 5 by norm_num, Real.rpow_add hg]; ring
      _ ≤ _ := by gcongr
  have hts : S.g ^ (2 / 25 : ℝ) * √S.g = S.g ^ (29 / 50 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hg]; norm_num
  have hg' : S.g ^ (1 : ℝ) = S.g := Real.rpow_one _
  refine ⟨by positivity, hh0, hδ0, ?_, h.h_le.trans (mono (by norm_num)),
    hδ.trans (mono (by norm_num)), hr.trans ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc S.g = S.g ^ (1 : ℝ) := hg'.symm
      _ ≤ _ := mono (by norm_num)
  · have := mono (show (2 / 25 : ℝ) ≤ 29 / 100 by norm_num)
    linarith
  · rw [hts]
    calc _ ≤ (4 * S.g ^ (29 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hr 2
      _ = _ := by rw [mul_pow, ← Real.rpow_natCast (S.g ^ _), ← Real.rpow_mul hg.le]; norm_num
  · rw [hts]
    calc _ ≤ S.g ^ (1 / 10 : ℝ) * S.g ^ (49 / 100 : ℝ) :=
          mul_le_mul h.h_le hδ hδ0.le (by positivity)
      _ = S.g ^ (59 / 100 : ℝ) := by rw [← Real.rpow_add hg]; norm_num
      _ ≤ _ := mono (by norm_num)
  · rw [hts]
    calc S.g = S.g ^ (1 : ℝ) := hg'.symm
      _ ≤ _ := mono (by norm_num)
  · have hN : (S.N : ℝ) ≤ S.g ^ (-(1 / 100) : ℝ) := by linarith [h.N_le]
    calc _ ≤ S.g ^ (-(1 / 100) : ℝ) * S.g ^ (49 / 100 : ℝ) :=
          mul_le_mul hN hδ hδ0.le (by positivity)
      _ = S.g ^ (12 / 25 : ℝ) := by rw [← Real.rpow_add hg]; norm_num
      _ ≤ _ := mono (by norm_num)
  · rw [← Real.rpow_add hg]
    exact hδ.trans (mono (by norm_num))

/-- `t = g^{2/25}` is as small as we like. -/
lemma t_le {S : Scales} {a : ℝ} (ha : 0 < a) (h : Sharp.IsLarge S (a ^ (25 / 2 : ℝ))) :
    S.g ^ (2 / 25 : ℝ) ≤ a := by
  calc _ ≤ (a ^ (25 / 2 : ℝ)) ^ (2 / 25 : ℝ) :=
        Real.rpow_le_rpow h.g_pos.le h.g_le (by norm_num)
    _ = a := by rw [← Real.rpow_mul ha.le]; norm_num

/-- The side of `□` is between `L₀` and `3 L₀`. -/
lemma side_mem {S : Scales} {L₀ : ℝ} (hL : 0 < L₀) (h0 : 0 < S.h) (h : 3 * S.h ≤ L₀) :
    (2 * (S.halfTiles L₀ : ℝ) + 1) * S.h ∈ Icc L₀ (3 * L₀) := by
  have h1 : L₀ / S.h ≤ S.halfTiles L₀ := Nat.le_ceil _
  have h2 : (S.halfTiles L₀ : ℝ) < L₀ / S.h + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ h0] at h1
  have h3 : (S.halfTiles L₀ : ℝ) * S.h < L₀ + S.h := by
    calc _ < (L₀ / S.h + 1) * S.h := by gcongr
      _ = _ := by field_simp
  constructor <;> nlinarith

end PlanarDrift.SharpTest
