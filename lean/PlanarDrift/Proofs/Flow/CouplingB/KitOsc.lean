module

public import PlanarDrift.Proofs.Flow.CouplingB.KitOscAux
import PlanarDrift.Proofs.Flow.Bonds.Weights

/-! Step 4 of Proposition 7.10, §7.6: the bounds for the mean bond between points with a
difference close to `± s` and for its leading part, `OscApprox`, from `Flow.LongBond.Stmt`,
`Flow.MeanBond.Stmt` and `Flow.MeanDot.Stmt`. -/

public section

open MeasureTheory Set

namespace PlanarDrift.CouplingB

theorem weight_zero_eq (κ M : ℝ) (s : Fin 2 → ℤ) :
    Bg.weight 0 κ M s = Bg.weight 1 κ M s * (1 + ‖latticePoint s‖) := by
  simp only [Bg.weight, pow_zero, pow_one, div_one]
  rw [div_mul_cancel₀ _ (by positivity)]

theorem weight_two_eq (κ M : ℝ) (s : Fin 2 → ℤ) :
    Bg.weight 2 κ M s = Bg.weight 1 κ M s * (1 + ‖latticePoint s‖)⁻¹ := by
  simp only [Bg.weight, pow_one]
  field_simp

/-- One constant for the class `Λ`: all constants are at most `Q`. -/
theorem exists_constant (L C₁ : ℕ) (C₂ C₃ : ℝ) : ∃ N : ℕ, ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
    (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ), IsTwoLengths L g σ K K' ℓ A R R' →
    3 ≤ logs N g ∧ logs C₁ g ≤ logs N g ∧ C₂ ≤ logs N g ∧ C₃ ≤ logs N g ∧ (ℓ : ℝ) ≤ logs N g ∧
      1 + Real.log K' ≤ logs N g := by
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge C₂
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge C₃
  refine ⟨C₁ + N₂ + N₃ + L + 3, fun g σ K K' A ℓ R R' hT => ?_⟩
  set N := C₁ + N₂ + N₃ + L + 3 with hN
  have hg01 := hT.range.g_mem
  have hlam := one_le_lam hg01
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have q0 : (N : ℝ) ≤ logs N g := by
    rw [logs_eq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlam)
  refine ⟨hNR.trans q0, logs_mono hg01 (by omega),
    hN₂.trans (le_trans (by exact_mod_cast (by omega : N₂ ≤ N)) q0),
    hN₃.trans (le_trans (by exact_mod_cast (by omega : N₃ ≤ N)) q0),
    hT.range.side_le.trans (logs_mono hg01 (by omega)), ?_⟩
  refine (log_le_lam hg01 hT.range'.length_mem).trans ?_
  calc 3 * lam g = 3 * lam g ^ 1 := by rw [pow_one]
    _ ≤ _ := le_logs hg01 hNR (by omega)

/-- A power of a constant of the class `Λ`. -/
theorem mul_logs_pow_le (N a m : ℕ) {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1) :
    a * logs N g ^ m ≤ logs (a * N ^ m + m * N) g := by
  have : (a : ℝ) * logs N g ^ m = ((a * N ^ m : ℕ) : ℝ) * lam g ^ (N * m) := by
    rw [logs_eq, mul_pow, ← pow_mul]; push_cast; ring
  rw [this]
  refine le_logs hg (by exact_mod_cast (by omega)) ?_
  rw [mul_comm N m]; omega

/-- The geometry: `x` is close to `c s`, `c = ± 1`. -/
theorem sign_facts {ℓ : ℕ} {s x : Fin 2 → ℤ} {c : ℝ}
    (hc : c = 1 ∧ ‖x - s‖ ≤ 2 * ℓ ∨ c = -1 ∧ ‖x + s‖ ≤ 2 * ℓ) :
    c * c = 1 ∧ |c| = 1 ∧ ‖c • latticePoint x - latticePoint s‖ ≤ 3 * ℓ ∧
      |‖latticePoint x‖ - ‖latticePoint s‖| ≤ 3 * ℓ ∧
      ∀ (σ k : ℝ) (j : Fin 2), freeSlope σ k j (c • latticePoint x) =
        c * freeSlope σ k j (latticePoint x) := by
  have hcabs : |c| = 1 := by rcases hc with h | h <;> rw [h.1] <;> norm_num
  have hxs : ‖c • latticePoint x - latticePoint s‖ ≤ 3 * ℓ := by
    rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [one_smul]; exact abs_norm_sub_le h
    · have := abs_norm_sub_le (x := -x) (s := s) (by
        rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm]; exact h)
      rwa [FlowBonds.latticePoint_neg, ← neg_one_smul ℝ] at this
  refine ⟨by rcases hc with h | h <;> rw [h.1] <;> norm_num, hcabs, hxs, ?_, fun σ k j => ?_⟩
  · have := abs_norm_sub_norm_le (c • latticePoint x) (latticePoint s)
    rw [norm_smul, Real.norm_eq_abs, hcabs, one_mul] at this
    exact this.trans hxs
  · rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [one_smul, one_mul]
    · rw [neg_one_smul, freeSlope_neg, neg_one_mul]

/-- The bounds of `exists_slope_shift` for the two signs. -/
theorem sign_slopes {C : ℝ}
    (h4 : ∀ (σ K K' : ℝ) (ℓ : ℕ) (i : Fin 2) (s : Fin 2 → ℤ)
      (x : Plane), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → K' ≤ 2 * K → 1 ≤ ℓ →
      10 * (ℓ : ℝ) < ‖latticePoint s‖ → ‖x - latticePoint s‖ ≤ 3 * ℓ →
      |freeSlope σ K i (latticePoint s)| ≤ C * Bg.weight 1 (1 / 10) (K' + ℓ) s ∧
      |freeSlope σ K' i (latticePoint s)| ≤ C * Bg.weight 1 (1 / 10) (K' + ℓ) s ∧
      |freeSlope σ K i x - freeSlope σ K i (latticePoint s)| ≤
        C * ℓ * Bg.weight 2 (1 / 10) (K' + ℓ) s ∧
      |freeSlope σ K' i x - freeSlope σ K' i (latticePoint s)| ≤
        C * ℓ * Bg.weight 2 (1 / 10) (K' + ℓ) s ∧
      |freeSlope σ K' i (latticePoint s) - freeSlope σ K i (latticePoint s)| ≤
        C * (1 + Real.log K') * (K ^ 2)⁻¹ *
          ((1 + ‖latticePoint s‖) * Bg.weight 0 (1 / 10) (K' + ℓ) s) ∧
      |(freeSlope σ K' i x - freeSlope σ K i x) -
          (freeSlope σ K' i (latticePoint s) - freeSlope σ K i (latticePoint s))| ≤
        C * ℓ * (1 + Real.log K') * (K ^ 2)⁻¹ * Bg.weight 0 (1 / 10) (K' + ℓ) s)
    {σ K K' : ℝ} {ℓ : ℕ} {s x : Fin 2 → ℤ} {c Q : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hK : 1 ≤ K)
    (hKK : K ≤ K') (hK2 : K' ≤ 2 * K) (hℓ : 1 ≤ ℓ) (hs : 10 * (ℓ : ℝ) < ‖latticePoint s‖)
    (hc : c = 1 ∧ ‖x - s‖ ≤ 2 * ℓ ∨ c = -1 ∧ ‖x + s‖ ≤ 2 * ℓ) (hQ : 1 ≤ Q) (hCQ : C ≤ Q)
    (hℓQ : (ℓ : ℝ) ≤ Q) (hlQ : 1 + Real.log K' ≤ Q) (j : Fin 2) :
    let w := Bg.weight 1 (1 / 10) (K' + ℓ) s
    let n := 1 + ‖latticePoint s‖
    |c * freeSlope σ K j (latticePoint s)| ≤ Q * w ∧
    |c * freeSlope σ K' j (latticePoint s)| ≤ Q * w ∧
    |freeSlope σ K j (latticePoint x) - c * freeSlope σ K j (latticePoint s)| ≤
      Q ^ 2 * (w * n⁻¹) ∧
    |freeSlope σ K' j (latticePoint x) - c * freeSlope σ K' j (latticePoint s)| ≤
      Q ^ 2 * (w * n⁻¹) ∧
    |c * freeSlope σ K' j (latticePoint s) - c * freeSlope σ K j (latticePoint s)| ≤
      Q ^ 2 * (K ^ 2)⁻¹ * (n * (w * n)) ∧
    |(freeSlope σ K' j (latticePoint x) - freeSlope σ K j (latticePoint x)) -
      (c * freeSlope σ K' j (latticePoint s) - c * freeSlope σ K j (latticePoint s))| ≤
      Q ^ 3 * (K ^ 2)⁻¹ * (w * n) := by
  obtain ⟨hc2, hcabs, hxs, -, hfc⟩ := sign_facts hc
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h4 σ K K' ℓ j s (c • latticePoint x) hσ hK hKK hK2 hℓ hs hxs
  simp only [hfc] at a3 a4 a6
  rw [weight_two_eq] at a3 a4
  rw [weight_zero_eq] at a5 a6
  intro w n
  have hw : 0 ≤ w := weight_nonneg _ _ _ _
  have hn : 0 < n := by positivity
  have hQ0 : 0 < Q := one_pos.trans_le hQ
  have hl : 0 ≤ Real.log K' := Real.log_nonneg (hK.trans hKK)
  have hcm : ∀ y z : ℝ, |y - c * z| = |c * y - z| := fun y z => by
    have : c * y - z = c * (y - c * z) := by rw [mul_sub, ← mul_assoc, hc2, one_mul]
    rw [this, abs_mul, hcabs, one_mul]
  have hK0 : 0 ≤ (K ^ 2)⁻¹ := by positivity
  have hCℓ : C * ℓ ≤ Q * Q := mul_le_mul hCQ hℓQ (Nat.cast_nonneg _) hQ0.le
  have hl1 : 0 ≤ 1 + Real.log K' := add_nonneg zero_le_one hl
  have hwn : C * ℓ * (w * n⁻¹) ≤ Q ^ 2 * (w * n⁻¹) := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hCℓ (mul_nonneg hw (inv_nonneg.2 hn.le))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, hcabs, one_mul]; exact a1.trans (mul_le_mul_of_nonneg_right hCQ hw)
  · rw [abs_mul, hcabs, one_mul]; exact a2.trans (mul_le_mul_of_nonneg_right hCQ hw)
  · rw [hcm]; exact a3.trans hwn
  · rw [hcm]; exact a4.trans hwn
  · rw [← mul_sub, abs_mul, hcabs, one_mul, sq]; refine a5.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hCQ hlQ hl1 hQ0.le) hK0)
      (mul_nonneg hn.le (mul_nonneg hw hn.le))
  · rw [← mul_sub, hcm, mul_sub c, pow_succ, sq]; refine a6.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hCℓ hlQ hl1 (mul_nonneg hQ0.le hQ0.le)) hK0)
      (mul_nonneg hw hn.le)

theorem exists_oscApprox (hL : Flow.LongBond.Stmt) (hM : Flow.MeanBond.Stmt)
    (hD : Flow.MeanDot.Stmt) {I : SourceSpace →L[ℝ] ℝ} (hI : ∀ u, I u = u.integral) (L : ℕ) :
    ∃ (C : ℕ) (g₀ : ℝ), 0 < g₀ ∧ ∀ (g σ K K' A : ℝ) (ℓ : ℕ)
      (R R' : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ) (T : LocalSpace ℓ →L[ℝ] SourceSpace),
      g ≤ g₀ → IsTwoLengths L g σ K K' ℓ A R R' → IsMeanCorrection ℓ A T →
      ∀ (s x : Fin 2 → ℤ) (c : ℝ), (c = 1 ∧ ‖x - s‖ ≤ 2 * ℓ ∨ c = -1 ∧ ‖x + s‖ ≤ 2 * ℓ) →
        OscApprox (logs C g * Bg.weight 1 (1 / 10) (K' + ℓ) s)
          (relErr (2 * (g ^ (49 / 100 : ℝ) * K)) ℓ s) (rate K s)
          (meanBond (1 - (K ^ 2)⁻¹) R T x) (meanBond (1 - (K' ^ 2)⁻¹) R' T x)
          (slopeBond ℓ I fun j => (1 - (K ^ 2)⁻¹) * (c * farSlope σ K ℓ j s))
          (slopeBond ℓ I fun j => (1 - (K' ^ 2)⁻¹) * (c * farSlope σ K' ℓ j s)) := by
  obtain ⟨C₁, g₁, hg₁, h1⟩ := hL L
  obtain ⟨C₂, g₂, hg₂, h2⟩ := hM L
  obtain ⟨C₃, g₃, hg₃, h3⟩ := hD L
  obtain ⟨C₄, -, h4⟩ := exists_slope_shift
  obtain ⟨N, hN⟩ := exists_constant L (C₁ + C₂ + C₃) C₄ ‖I‖
  refine ⟨104 * N ^ 5 + 5 * N, min g₁ (min g₂ g₃), by positivity,
    fun g σ K K' A ℓ R R' T hg hT hTm s x c hc => ?_⟩
  obtain ⟨hQ3, q0, q4, q5, q6, q7⟩ := hN g σ K K' A ℓ R R' hT
  have hr := hT.range
  have hg01 := hr.g_mem
  set Q := logs N g with hQ
  have q1 : logs C₁ g ≤ Q := (logs_mono hg01 (by omega)).trans q0
  have q2 : logs C₂ g ≤ Q := (logs_mono hg01 (by omega)).trans q0
  have q3 : logs C₃ g ≤ Q := (logs_mono hg01 (by omega)).trans q0
  have hQ1 : 1 ≤ Q := le_trans (by norm_num) hQ3
  have hQ0 : 0 < Q := one_pos.trans_le hQ1
  have qfin : 104 * Q ^ 5 ≤ logs (104 * N ^ 5 + 5 * N) g := by
    exact_mod_cast mul_logs_pow_le N 104 5 hg01
  have hℓ : 1 ≤ ℓ := by have := hr.three_le; omega
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hK := hr.length_mem.1
  have hK0 : 0 < K := one_pos.trans_le hK
  have hKK := hT.le
  have hK2 := hT.le_two
  have hK0' : 0 < K' := hK0.trans_le hKK
  have hθ0 : 0 ≤ (K ^ 2)⁻¹ := by positivity
  set ε := g ^ (49 / 100 : ℝ) with hε
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hg01.1.le _
  obtain ⟨-, -, -, hxn, -⟩ := sign_facts hc
  set w := Bg.weight 1 (1 / 10) (K' + ℓ) s with hw
  have hw0 : 0 ≤ w := weight_nonneg _ _ _ _
  set n := 1 + ‖latticePoint s‖ with hn
  have hn1 : 1 ≤ n := le_add_of_nonneg_right (norm_nonneg _)
  have hn0 : 0 < n := one_pos.trans_le hn1
  have hMℓ : (ℓ : ℝ) ≤ K' + ℓ := le_add_of_nonneg_left hK0'.le
  obtain ⟨s0, sn⟩ := weight_shift 0 hℓ hMℓ hxn
  have s1 := (weight_shift 1 hℓ hMℓ hxn).1
  have s2 := (weight_shift 2 hℓ hMℓ hxn).1
  rw [weight_zero_eq _ _ s, ← hw, ← hn, pow_zero, mul_one] at s0
  rw [← hw, pow_one] at s1
  rw [weight_two_eq _ _ s, ← hw, ← hn] at s2
  rw [← hn] at sn
  have hℓ4 : 4 * (ℓ : ℝ) ≤ 4 * Q := mul_le_mul_of_nonneg_left q6 zero_le_four
  have h3ℓ : 3 * (4 * (ℓ : ℝ)) ≤ 3 * (4 * Q) := mul_le_mul_of_nonneg_left hℓ4 zero_le_three
  replace s1 : Bg.weight 1 (1 / 10) (K' + ℓ) x ≤ 12 * Q * w :=
    s1.trans ((mul_le_mul_of_nonneg_right h3ℓ hw0).trans_eq (by ring))
  replace s2 : Bg.weight 2 (1 / 10) (K' + ℓ) x ≤ 48 * Q ^ 2 * (w * n⁻¹) :=
    s2.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hℓ4 2) zero_le_three)
      (mul_nonneg hw0 (inv_nonneg.2 hn0.le))).trans_eq (by ring))
  replace sn : 1 + ‖latticePoint x‖ ≤ 4 * Q * n :=
    sn.trans (mul_le_mul_of_nonneg_right hℓ4 hn0.le)
  have x1 := weight_nonneg 1 (1 / 10) (K' + ℓ) x
  have x2 := weight_nonneg 2 (1 / 10) (K' + ℓ) x
  have x0 := weight_nonneg 0 (1 / 10) (K' + ℓ) x
  have y1 := weight_nonneg 1 (1 / 10) (K + ℓ) x
  have y2 := weight_nonneg 2 (1 / 10) (K + ℓ) x
  have wK : ∀ a, Bg.weight a (1 / 10) (K + ℓ) x ≤ Bg.weight a (1 / 10) (K' + ℓ) x := fun a =>
    weight_mono a (by norm_num) le_rfl (add_pos_of_pos_of_nonneg hK0 (Nat.cast_nonneg _))
      (add_le_add hKK le_rfl) x
  have hdn : 2 * (ε * K) + n⁻¹ ≤ relErr (2 * (ε * K)) ℓ s := by
    rw [relErr, ← hn, div_eq_mul_inv]
    exact add_le_add le_rfl (le_mul_of_one_le_left (inv_nonneg.2 hn0.le)
      (one_le_mul_of_one_le_of_one_le (by norm_num) hℓ1))
  have up : ∀ {a b c : ℝ} (u : SourceSpace), a ≤ b * ‖u‖ → b ≤ c → a ≤ c * ‖u‖ :=
    fun u h1 h2 => h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))
  -- the bounds which hold for all `s`
  have b1 := (h2 g σ K A ℓ R T (hg.trans ((min_le_right _ _).trans (min_le_left _ _))) hr hT.free
    hTm).2.2.2.2.1
  have b2 := (h2 g σ K' A ℓ R' T (hg.trans ((min_le_right _ _).trans (min_le_left _ _))) hT.range'
    hT.free' hTm).2.2.2.2.1
  have b3 := fun u => (h3 g σ K K' A ℓ R R' T
    (hg.trans ((min_le_right _ _).trans (min_le_right _ _))) hT hTm x u).1
  have v0 : Q * Bg.weight 1 (1 / 10) (K' + ℓ) x ≤ 12 * Q ^ 2 * w := by
    exact (mul_le_mul_of_nonneg_left s1 hQ0.le).trans_eq (by ring)
  have val : ∀ u, (meanBond (1 - (K ^ 2)⁻¹) R T x u).osc ≤ 12 * Q ^ 2 * w * ‖u‖ := fun u =>
    up u (b1.osc_le x u) ((mul_le_mul q2 (wK 1) y1 hQ0.le).trans v0)
  have val' : ∀ u, (meanBond (1 - (K' ^ 2)⁻¹) R' T x u).osc ≤ 12 * Q ^ 2 * w * ‖u‖ := fun u =>
    up u (b2.osc_le x u) ((mul_le_mul_of_nonneg_right q2 x1).trans v0)
  have dval : ∀ u, (meanBond (1 - (K' ^ 2)⁻¹) R' T x u - meanBond (1 - (K ^ 2)⁻¹) R T x u).osc ≤
      12 * Q ^ 2 * w * ((K ^ 2)⁻¹ * n ^ 2) * ‖u‖ := fun u => up u (b3 u) (by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right q3 hθ0) (mul_le_mul sn s0 x0 (by positivity))
      (mul_nonneg (add_nonneg zero_le_one (norm_nonneg _)) x0)
      (mul_nonneg hQ0.le hθ0)).trans_eq ?_
    ring)
  by_cases hfar : 10 * (ℓ : ℝ) < ‖latticePoint s‖
  swap
  · -- the points with `|s| ≤ 10ℓ`
    have e0 : ∀ k j, farSlope σ k ℓ j s = 0 := fun k j => by
      rw [farSlope]
      exact indicator_of_notMem (show s ∉ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖}
        from hfar) _
    have hzero : ∀ γ : ℝ, ∀ k, slopeBond ℓ I (fun j => γ * (c * farSlope σ k ℓ j s)) = 0 := by
      intro γ k
      ext1 u
      simp [slopeBond_apply, e0]
    have hd1 : 1 ≤ relErr (2 * (ε * K)) ℓ s := by
      rw [relErr, ← hn]
      have h5 : 1 ≤ 11 * (ℓ : ℝ) / n :=
        (one_le_div hn0).2 (by rw [hn]; linarith only [not_lt.1 hfar, hℓ1])
      have h6 : 0 ≤ 2 * (ε * K) := mul_nonneg zero_le_two (mul_nonneg hε0 hK0.le)
      exact h5.trans (le_add_of_nonneg_left h6)
    rw [hzero, hzero]
    have hS : 0 ≤ 12 * Q ^ 2 * w := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Q)) hw0
    exact (OscApprox.of_zero hS hd1 (rate_nonneg K s) val val' dval).mono hS
      (mul_le_mul_of_nonneg_right
        ((pow_term_le hQ1 (by norm_num) (by norm_num)).trans qfin) hw0) (zero_le_one.trans hd1)
        le_rfl (rate_nonneg K s)
  -- the points with `|s| > 10ℓ`
  have e1 : ∀ k j, farSlope σ k ℓ j s = freeSlope σ k j (latticePoint s) := fun k j => by
    rw [farSlope]
    exact indicator_of_mem (show s ∈ {x : Fin 2 → ℤ | 10 * (ℓ : ℝ) < ‖latticePoint x‖} from hfar) _
  simp only [e1]
  have hx4 : 4 * (ℓ : ℝ) < ‖latticePoint x‖ := by linarith only [hfar, (abs_le.1 hxn).1]
  have hsum : ∀ (γ : ℝ) (f : Fin 2 → ℝ) (u : SourceSpace), (γ * u.integral) •
      ∑ j, f j • LocalSpace.coord ℓ j = slopeBond ℓ I (fun j => γ * f j) u := fun γ f u => by
    rw [slopeBond_apply, hI, mul_comm γ, mul_smul, Finset.smul_sum]
    simp only [smul_smul]
  have h1' := fun u => h1 g σ K K' A ℓ R R' T (hg.trans (min_le_left _ _)) hT hTm x u hx4
  have hTT : IsTwoLengths L g σ K' K' ℓ A R' R' :=
    ⟨hT.range', hT.range', le_rfl, le_mul_of_one_le_left hK0'.le one_le_two, hT.free',
      hT.free'⟩
  have h1'' := fun u => h1 g σ K' K' A ℓ R' R' T (hg.trans (min_le_left _ _)) hTT hTm x u hx4
  have errk : ∀ B : ℝ, B ≤ 2 * (ε * K) → 0 ≤ B → Q * (B * Bg.weight 1 (1 / 10) (K' + ℓ) x +
      Bg.weight 2 (1 / 10) (K' + ℓ) x) ≤ 48 * Q ^ 3 * w * (2 * (ε * K) + n⁻¹) := by
    intro B hB hB0
    have hQ23 : 12 * Q ^ 2 ≤ 48 * Q ^ 3 :=
      mul_le_mul (by norm_num) (pow_le_pow_right₀ hQ1 (by norm_num)) (by positivity) (by norm_num)
    calc _ ≤ Q * (2 * (ε * K) * (12 * Q * w) + 48 * Q ^ 2 * (w * n⁻¹)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hB s1 x1
            (mul_nonneg zero_le_two (mul_nonneg hε0 hK0.le))) s2) hQ0.le
      _ = 12 * Q ^ 2 * (w * (2 * (ε * K))) + 48 * Q ^ 3 * (w * n⁻¹) := by ring
      _ ≤ 48 * Q ^ 3 * (w * (2 * (ε * K))) + 48 * Q ^ 3 * (w * n⁻¹) :=
          add_le_add (mul_le_mul_of_nonneg_right hQ23
            (mul_nonneg hw0 (mul_nonneg zero_le_two (mul_nonneg hε0 hK0.le)))) le_rfl
      _ = _ := by ring
  have sl := fun j => sign_slopes h4 hr.sigma_mem hK hKK hK2 hℓ hfar hc hQ1 q4 q6 q7 j
  have sb := fun j => slope_bounds hQ1 hw0 hn1 (θ := (K ^ 2)⁻¹) (θ' := (K' ^ 2)⁻¹) (by positivity)
    (inv_anti₀ (pow_pos hK0 2) (pow_le_pow_left₀ hK0.le hKK 2))
    (inv_le_one_of_one_le₀ (one_le_pow₀ hK))
    (sl j).1 (sl j).2.1 (sl j).2.2.1 (sl j).2.2.2.1 (sl j).2.2.2.2.1 (sl j).2.2.2.2.2
  have main := OscApprox.of_slopes hℓ hQ1 hw0 hn1 (E := 2 * (ε * K))
    (mul_nonneg zero_le_two (mul_nonneg hε0 hK0.le)) hθ0 q5 q6
    val val' dval
    (fun u => by
      have h5 := (h1' u).1
      rw [hsum] at h5
      have hεK := mul_nonneg hε0 hK0.le
      refine up u h5 (le_trans ?_
        (errk (ε * K) (le_mul_of_one_le_left hεK one_le_two) hεK))
      exact mul_le_mul q1 (add_le_add (mul_le_mul_of_nonneg_left (wK 1) hεK) (wK 2))
        (add_nonneg (mul_nonneg hεK y1) y2) hQ0.le)
    (fun u => by
      have h5 := (h1'' u).1
      rw [hsum] at h5
      have hεK' := mul_nonneg hε0 hK0'.le
      refine up u h5 (le_trans ?_ (errk (ε * K')
        (by linarith only [mul_le_mul_of_nonneg_left hK2 hε0]) hεK'))
      exact mul_le_mul_of_nonneg_right q1 (add_nonneg (mul_nonneg hεK' x1) x2))
    (fun u => by
      have h5 := (h1' u).2
      rw [← hI, ← slopeBond_apply] at h5
      refine up u h5 ?_
      have hεK := mul_nonneg hε0 hK0.le
      have e : n⁻¹ * n = 1 := inv_mul_cancel₀ hn0.ne'
      calc _ ≤ Q * (K ^ 2)⁻¹ * (ε * K * (4 * Q * n) + 1 * (4 * Q)) * (3 * (w * n)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right q1 hθ0)
              (add_le_add (mul_le_mul_of_nonneg_left sn hεK) (by linarith only [hQ1]))
              (add_nonneg (mul_nonneg hεK (add_nonneg zero_le_one (norm_nonneg _))) zero_le_one)
              (mul_nonneg hQ0.le hθ0)) s0 x0 (mul_nonneg (mul_nonneg hQ0.le hθ0)
              (add_nonneg (mul_nonneg hεK (mul_nonneg (mul_nonneg zero_le_four hQ0.le) hn0.le))
                (mul_nonneg zero_le_one (mul_nonneg zero_le_four hQ0.le))))
        _ = 12 * Q ^ 2 * w * (ε * K + n⁻¹) * ((K ^ 2)⁻¹ * n ^ 2) := by
            linear_combination -(12 * Q ^ 2 * w * (K ^ 2)⁻¹ * n) * e
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (le_mul_of_one_le_left hεK one_le_two) le_rfl)
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Q)) hw0))
            (mul_nonneg hθ0 (sq_nonneg n)))
    (fun j => (sb j).1) (fun j => (sb j).2.1) (fun j => (sb j).2.2.1) (fun j => (sb j).2.2.2.1)
    (fun j => (sb j).2.2.2.2.1) (fun j => (sb j).2.2.2.2.2)
  exact main.mono (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hQ0.le 5)) hw0)
    (mul_le_mul_of_nonneg_right qfin hw0)
    (add_nonneg (mul_nonneg zero_le_two (mul_nonneg hε0 hK0.le)) (inv_nonneg.2 hn0.le)) hdn
    (rate_nonneg K s)

end PlanarDrift.CouplingB
