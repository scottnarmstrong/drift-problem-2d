module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Statements.Density.Auxiliary
public import PlanarDrift.Statements.Density.Shell

/-! Target `Density.ShellLengths.Stmt` (`x.s910.shells`, §9.3): the
arithmetic of the lengths of a shell, from `Density.Coupling.Stmt` and
`Density.CouplingLength.Stmt`. -/

public section

open MeasureTheory Set Metric Filter Topology

namespace PlanarDrift

namespace DensShell

lemma nextPowerTwo_spec {t : ℝ} (ht : 1 ≤ t) : t ≤ nextPowerTwo t ∧ nextPowerTwo t < 2 * t := by
  have h0 : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) ht
  have e : (2 : ℝ) ^ Real.logb 2 t = t :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  unfold nextPowerTwo
  rw [← Real.rpow_natCast]
  constructor
  · conv_lhs => rw [← e]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  · calc _ < (2 : ℝ) ^ (Real.logb 2 t + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.ceil_lt_add_one h0)
      _ = 2 * t := by rw [Real.rpow_add (by norm_num), e, Real.rpow_one, mul_comm]

/-- `g^{-n}` as a real power and as a natural power. -/
lemma rpow_neg_ofNat {g : ℝ} (hg : 0 < g) (n : ℕ) : g ^ (-(n : ℝ)) = (g ^ n)⁻¹ := by
  rw [Real.rpow_neg hg.le, Real.rpow_natCast]

lemma rpow_neg_ten {g : ℝ} (hg : 0 < g) : g ^ (-10 : ℝ) = (g ^ 10)⁻¹ := by
  exact_mod_cast rpow_neg_ofNat hg 10

lemma rpow_neg_five {g : ℝ} (hg : 0 < g) : g ^ (-5 : ℝ) = (g ^ 5)⁻¹ := by
  exact_mod_cast rpow_neg_ofNat hg 5

lemma rpow_neg_four {g : ℝ} (hg : 0 < g) : g ^ (-4 : ℝ) = (g ^ 4)⁻¹ := by
  exact_mod_cast rpow_neg_ofNat hg 4

lemma rpow_neg_two {g : ℝ} (hg : 0 < g) : g ^ (-2 : ℝ) = (g ^ 2)⁻¹ := by
  exact_mod_cast rpow_neg_ofNat hg 2

lemma one_le_shellRadius (η Q : ℝ) (j : ℕ) : 1 ≤ shellRadius η Q j := by
  cases j <;> · simp only [shellRadius, nextPowerTwo]; exact one_le_pow₀ (by norm_num)

lemma shellRadius_eq_pow (η Q : ℝ) (j : ℕ) : ∃ i : ℕ, shellRadius η Q j = 2 ^ i := by
  cases j <;> · simp only [shellRadius, nextPowerTwo]; exact ⟨_, rfl⟩

/-- What is used of `Density.Coupling.Stmt`: couplings of comparable lengths. -/
structure Comparable (η Q : ℝ) : Prop where
  pos : ∀ t, 0 < coupling η Q t
  small : ∀ t, coupling η Q t ≤ 1 / 1000000
  anti : ∀ s t, s ≤ t → coupling η Q t ≤ coupling η Q s
  comp : ∀ s t, 1 ≤ s → s ≤ t → t / s ≤ (coupling η Q t ^ 17)⁻¹ ∨
    t / s ≤ (coupling η Q s ^ 17)⁻¹ →
    coupling η Q s ≤ 2 * coupling η Q t ∧ coupling η Q s ^ 10 ≤ 2 * coupling η Q t ^ 10
  mono : MonotoneOn (fun t : ℝ => t * coupling η Q t ^ (10 : ℕ)) (Ici 1)

lemma exists_comparable (hC : Density.Coupling.Stmt) (hM : Density.CouplingLength.Stmt) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ η Q : ℝ, 0 < η → 0 < Q → coupling η Q 1 ≤ γ → Comparable η Q := by
  obtain ⟨h1, h2, -⟩ := hC
  obtain ⟨γ, hγ, h2⟩ := h2 17 10 (by norm_num) (by norm_num)
  refine ⟨min γ (1 / 1000000), by positivity, fun η Q hη hQ h => ?_⟩
  obtain ⟨-, h3, h4, -, -⟩ := h1 η Q hη hQ
  have hs := h.trans (min_le_right _ _)
  refine ⟨fun t => (h3 t).1, fun t => (h3 t).2.trans hs, h4, fun s t hs1 hst hr => ?_,
    hM η Q hη hQ (by linarith)⟩
  have e : ∀ u, coupling η Q u ^ (-17 : ℝ) = (coupling η Q u ^ 17)⁻¹ := fun u => by
    exact_mod_cast rpow_neg_ofNat (h3 u).1 17
  obtain ⟨-, h5, h6⟩ := h2 η Q s t hη hQ (h.trans (min_le_left _ _)) hs1 hst
    (by rw [e, e]; exact hr)
  exact ⟨h5, by exact_mod_cast h6⟩

section

variable {η Q : ℝ} (H : Comparable η Q)
include H

lemma Comparable.radius_succ (j : ℕ) :
    (shellCoupling η Q j ^ 10)⁻¹ * shellRadius η Q j ≤ shellRadius η Q (j + 1) ∧
      shellRadius η Q (j + 1) < 2 * (shellCoupling η Q j ^ 10)⁻¹ * shellRadius η Q j := by
  have h := H.pos (shellRadius η Q j)
  have h1 : 1 ≤ coupling η Q (shellRadius η Q j) ^ (-10 : ℝ) * shellRadius η Q j := by
    rw [rpow_neg_ten h]
    exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ (by positivity)).2
      (pow_le_one₀ h.le (by linarith [H.small (shellRadius η Q j)]))) (one_le_shellRadius η Q j)
  have h2 := nextPowerTwo_spec h1
  rw [show shellRadius η Q (j + 1) = nextPowerTwo (coupling η Q (shellRadius η Q j) ^ (-10 : ℝ) *
    shellRadius η Q j) from rfl]
  rw [rpow_neg_ten h] at h2 ⊢
  exact ⟨h2.1, by unfold shellCoupling; linarith [h2.2]⟩

lemma Comparable.radius_mono : Monotone (shellRadius η Q) := by
  refine monotone_nat_of_le_succ fun j => ?_
  have h : 0 < shellCoupling η Q j := H.pos _
  refine le_trans ?_ (H.radius_succ j).1
  exact le_mul_of_one_le_left (by linarith [one_le_shellRadius η Q j])
    ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ h.le
      (by unfold shellCoupling; linarith [H.small (shellRadius η Q j)])))

/-- `r_j g_{r_j}^{10} ≥ 1/2`. -/
lemma Comparable.half_le (j : ℕ) :
    1 / 2 ≤ shellRadius η Q j * shellCoupling η Q j ^ 10 := by
  have h0 : 1 / 2 ≤ shellRadius η Q 0 * shellCoupling η Q 0 ^ 10 := by
    have h := H.pos 1
    have hs := H.small 1
    have h1 : 1 ≤ coupling η Q 1 ^ (-10 : ℝ) := by
      rw [rpow_neg_ten h]
      exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ h.le (by linarith))
    have h2 := nextPowerTwo_spec h1
    rw [rpow_neg_ten h] at h2
    have h3 : shellRadius η Q 0 = nextPowerTwo ((coupling η Q 1 ^ 10)⁻¹) := by
      rw [← rpow_neg_ten h]; rfl
    rw [← h3] at h2
    have h4 := (H.comp 1 (shellRadius η Q 0) le_rfl (one_le_shellRadius η Q 0) (Or.inr ?_)).2
    · unfold shellCoupling
      calc (1 : ℝ) / 2 = (coupling η Q 1 ^ 10)⁻¹ * (coupling η Q 1 ^ 10 / 2) := by
            field_simp
        _ ≤ _ := mul_le_mul h2.1 (by linarith) (by positivity)
            (by linarith [one_le_shellRadius η Q 0])
    · rw [div_one]
      refine h2.2.le.trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      calc 2 * coupling η Q 1 ^ 17 = coupling η Q 1 ^ 10 * (2 * coupling η Q 1 ^ 7) := by ring
        _ ≤ coupling η Q 1 ^ 10 * 1 := by
          gcongr
          have h7 : coupling η Q 1 ^ 7 ≤ coupling η Q 1 :=
            pow_le_of_le_one h.le (by linarith only [hs]) (by norm_num)
          linarith only [h7, hs]
        _ = _ := mul_one _
  exact h0.trans (H.mono (one_le_shellRadius η Q 0) (one_le_shellRadius η Q j)
    (H.radius_mono (Nat.zero_le j)))

/-- Couplings at the lengths of a shell. -/
lemma Comparable.window (j : ℕ) {t : ℝ}
    (h1 : shellCoupling η Q j ^ 5 * shellRadius η Q j ≤ t)
    (h2 : t ≤ (shellCoupling η Q j ^ 5)⁻¹ * shellRadius η Q (j + 1)) :
    shellCoupling η Q j / 2 ≤ coupling η Q t ∧ coupling η Q t ≤ 2 * shellCoupling η Q j := by
  have hr := one_le_shellRadius η Q j
  have hh := H.half_le j
  have hr' := (H.radius_succ j).2
  have hg : 0 < shellCoupling η Q j := H.pos _
  have hs : shellCoupling η Q j ≤ 1 / 1000000 := H.small _
  unfold shellCoupling at *
  set r := shellRadius η Q j
  set g := coupling η Q r
  rcases le_total t r with h | h
  · have ht1 : 1 ≤ t := by
      refine le_trans ?_ h1
      have h5 : 0 < g ^ 5 := by positivity
      have h6 : g ^ 5 ≤ 1 / 2 := by
        calc g ^ 5 ≤ g ^ 1 := pow_le_pow_of_le_one hg.le (by linarith only [hs]) (by norm_num)
          _ ≤ _ := by rw [pow_one]; linarith only [hs]
      have : r * g ^ 10 = (g ^ 5 * r) * g ^ 5 := by ring
      rw [this] at hh
      have h7 := mul_le_mul_of_nonneg_left h6 (mul_pos h5 (by linarith only [hr] : 0 < r)).le
      linarith only [hh, h7]
    have := (H.comp t r ht1 h (Or.inl ?_)).1
    · exact ⟨by linarith only [H.anti t r h, hg], this⟩
    · rw [div_le_iff₀ (by linarith only [ht1]), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      calc r * g ^ 17 ≤ r * g ^ 5 := by
            gcongr r * ?_
            exact pow_le_pow_of_le_one hg.le (by linarith only [hs]) (by norm_num)
        _ ≤ t := (mul_comm _ _).trans_le h1
  · have := (H.comp r t hr h (Or.inr ?_)).1
    · exact ⟨by linarith only [this], by linarith only [H.anti r t h, hg]⟩
    · rw [div_le_iff₀ (by linarith only [h, hr])]
      calc t ≤ (g ^ 5)⁻¹ * (2 * (g ^ 10)⁻¹ * r) := h2.trans (by gcongr)
        _ = 2 * g ^ 2 * ((g ^ 17)⁻¹ * r) := by field_simp
        _ ≤ 1 * ((g ^ 17)⁻¹ * r) := by
            gcongr
            have h7 : g ^ 2 ≤ g := pow_le_of_le_one hg.le (by linarith only [hs]) two_ne_zero
            linarith only [h7, hs]
        _ = _ := one_mul _

lemma Comparable.coupling_pos (j : ℕ) : 0 < shellCoupling η Q j := H.pos _

lemma Comparable.coupling_small (j : ℕ) : shellCoupling η Q j ≤ 1 / 1000000 := H.small _

lemma Comparable.one_le_log (j : ℕ) : 1 ≤ Real.log (shellCoupling η Q j)⁻¹ := by
  have h := H.coupling_pos j
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 : (1000000 : ℝ) ≤ (shellCoupling η Q j)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) h]
    linarith [H.coupling_small j]
  linarith [Real.exp_one_lt_d9]

/-- The length `h`. -/
lemma Comparable.tile (j : ℕ) :
    (∃ i : ℕ, 4 ≤ i ∧ shellRadius η Q j = 2 ^ i * shellTile η Q j) ∧
      shellCoupling η Q j ^ 4 * shellRadius η Q j / 2 < shellTile η Q j ∧
      shellTile η Q j ≤ shellCoupling η Q j ^ 4 * shellRadius η Q j := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr := one_le_shellRadius η Q j
  have h1 : 1 ≤ shellCoupling η Q j ^ (-4 : ℝ) := by
    rw [rpow_neg_four hg]
    exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hg.le (by linarith))
  have h2 := nextPowerTwo_spec h1
  obtain ⟨i, hi⟩ : ∃ i : ℕ, nextPowerTwo (shellCoupling η Q j ^ (-4 : ℝ)) = 2 ^ i := ⟨_, rfl⟩
  have hN : 0 < nextPowerTwo (shellCoupling η Q j ^ (-4 : ℝ)) := by linarith [h2.1]
  unfold shellTile
  refine ⟨⟨i, ?_, by rw [hi]; field_simp⟩, ?_, ?_⟩
  · by_contra! hi4
    have h3 : (2 : ℝ) ^ i ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hi4.le
    rw [← hi] at h3
    have h4 := h2.1.trans h3
    rw [rpow_neg_four hg, inv_le_comm₀ (by positivity) (by norm_num)] at h4
    have h5 : shellCoupling η Q j ^ 4 ≤ shellCoupling η Q j ^ 1 :=
      pow_le_pow_of_le_one hg.le (by linarith) (by norm_num)
    norm_num at h4 h5
    linarith
  · rw [rpow_neg_four hg] at h2 hN ⊢
    rw [lt_div_iff₀ hN]
    calc _ < shellCoupling η Q j ^ 4 * shellRadius η Q j / 2 *
          (2 * (shellCoupling η Q j ^ 4)⁻¹) := by gcongr; exact h2.2
      _ = _ := by field_simp
  · rw [rpow_neg_four hg] at h2 hN ⊢
    rw [div_le_iff₀ hN]
    calc shellRadius η Q j = shellCoupling η Q j ^ 4 * shellRadius η Q j *
          (shellCoupling η Q j ^ 4)⁻¹ := by field_simp
      _ ≤ _ := by gcongr; exact h2.1

/-- The length `s_m`. -/
lemma Comparable.top (j : ℕ) :
    (shellCoupling η Q j)⁻¹ * shellRadius η Q (j + 1) ≤
        shellOctave η Q j (shellOctaves η Q j) ∧
      shellOctave η Q j (shellOctaves η Q j) <
        2 * (shellCoupling η Q j)⁻¹ * shellRadius η Q (j + 1) := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr := one_le_shellRadius η Q j
  obtain ⟨-, h1, h2⟩ := H.tile j
  have hh : 0 < shellTile η Q j := lt_trans (by positivity) h1
  have h3 := H.radius_mono (Nat.le_succ j)
  have h4 : 1 ≤ (shellCoupling η Q j)⁻¹ * shellRadius η Q (j + 1) / shellTile η Q j := by
    rw [le_div_iff₀ hh, one_mul]
    calc shellTile η Q j ≤ 1 * shellRadius η Q j := h2.trans (by
          gcongr; exact pow_le_one₀ hg.le (by linarith))
      _ ≤ _ := by gcongr; exact (one_le_inv₀ hg).2 (by linarith)
  have h5 := nextPowerTwo_spec h4
  have e : shellOctave η Q j (shellOctaves η Q j) = nextPowerTwo
    ((shellCoupling η Q j)⁻¹ * shellRadius η Q (j + 1) / shellTile η Q j) * shellTile η Q j := rfl
  rw [e]
  constructor
  · rw [← div_le_iff₀ hh]; exact h5.1
  · rw [← lt_div_iff₀ hh]
    exact h5.2.trans_eq (by ring)

lemma Comparable.octaves_le (j : ℕ) :
    (shellOctaves η Q j : ℝ) ≤ 33 * Real.log (shellCoupling η Q j)⁻¹ := by
  have hg := H.coupling_pos j
  have hr := one_le_shellRadius η Q j
  have h0 := (H.top j).2
  have hL := H.one_le_log j
  obtain ⟨-, h1, -⟩ := H.tile j
  have h2 := (H.radius_succ j).2
  have h3 : (2 : ℝ) ^ shellOctaves η Q j < 2 ^ 3 * (shellCoupling η Q j)⁻¹ ^ 15 := by
    unfold shellOctave at h0
    have h4 : (2 : ℝ) ^ shellOctaves η Q j *
        (shellCoupling η Q j ^ 4 * shellRadius η Q j / 2) <
        2 * (shellCoupling η Q j)⁻¹ *
          (2 * (shellCoupling η Q j ^ 10)⁻¹ * shellRadius η Q j) :=
      (mul_lt_mul_of_pos_left h1 (by positivity)).trans (h0.trans (by gcongr))
    refine lt_of_mul_lt_mul_right (h4.trans_eq ?_) (by positivity)
    field_simp
  have h4 := Real.log_le_log (by positivity) h3.le
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h4
  push_cast at h4
  have h5 := Real.log_two_gt_d9
  have h6 := Real.log_two_lt_d9
  by_contra! h7
  have h8 := mul_le_mul h7.le h5.le (by norm_num) (Nat.cast_nonneg (shellOctaves η Q j))
  linarith only [h8, h4, h6, hL]

/-- `d ≤ S ≤ g^{-5} r'`, and the couplings of `h`. -/
lemma Comparable.outer (j : ℕ) :
    shellOuter η Q j ≤ shellLength η Q j ∧
      shellLength η Q j ≤ (shellCoupling η Q j ^ 5)⁻¹ * shellRadius η Q (j + 1) := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr := one_le_shellRadius η Q j
  have h3 := H.radius_mono (Nat.le_succ j)
  have hd : shellOuter η Q j = (shellCoupling η Q j ^ 2)⁻¹ * shellRadius η Q (j + 1) := by
    unfold shellOuter; rw [rpow_neg_two hg]
  have hr' : 0 < shellRadius η Q (j + 1) := by linarith
  have hd0 : 0 < shellOuter η Q j := by rw [hd]; positivity
  have h4 : shellOuter η Q j ≤ (shellCoupling η Q j ^ 5)⁻¹ * shellRadius η Q (j + 1) := by
    rw [hd]
    gcongr ?_ * _
    exact inv_anti₀ (by positivity) (pow_le_pow_of_le_one hg.le (by linarith) (by norm_num))
  have h5 : shellCoupling η Q j ^ 5 * shellRadius η Q j ≤ shellOuter η Q j := by
    rw [hd]
    gcongr
    exact (pow_le_one₀ hg.le (by linarith)).trans ((one_le_inv₀ (by positivity)).2
      (pow_le_one₀ hg.le (by linarith)))
  obtain ⟨h6, h7⟩ := H.window j h5 h4
  have h8 := H.pos (shellOuter η Q j)
  unfold shellLength
  constructor
  · refine le_mul_of_one_le_left hd0.le ?_
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos h8 (by linarith) (by norm_num)
  · have h9 : coupling η Q (shellOuter η Q j) ^ (-(1 / 2) : ℝ) ≤
        (shellCoupling η Q j ^ 3)⁻¹ := by
      calc _ ≤ coupling η Q (shellOuter η Q j) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge h8 (by linarith) (by norm_num)
        _ ≤ _ := by
            rw [Real.rpow_neg_one]
            refine inv_anti₀ (by positivity) (le_trans ?_ h6)
            have h10 : shellCoupling η Q j ^ 2 ≤ shellCoupling η Q j :=
              pow_le_of_le_one hg.le (by linarith only [hs]) two_ne_zero
            have h11 := mul_le_mul_of_nonneg_left
              (show shellCoupling η Q j ^ 2 ≤ 1 / 2 by linarith only [h10, hs]) hg.le
            linarith only [h11]
    calc _ ≤ (shellCoupling η Q j ^ 3)⁻¹ *
          ((shellCoupling η Q j ^ 2)⁻¹ * shellRadius η Q (j + 1)) := by
          rw [← hd]; gcongr
      _ = _ := by field_simp

omit H in
/-- Negative powers `-1/20` of comparable numbers are comparable. -/
private lemma rpow_neg_le_two_mul {x y : ℝ} (hy : 0 < y) (hxy : y ≤ 4 * x) :
    x ^ (-(1 / 20) : ℝ) ≤ 2 * y ^ (-(1 / 20) : ℝ) := by
  calc x ^ (-(1 / 20) : ℝ) ≤ (y / 4) ^ (-(1 / 20) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hxy]) (by norm_num)
    _ = 4 ^ (1 / 20 : ℝ) * y ^ (-(1 / 20) : ℝ) := by
        rw [Real.div_rpow hy.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
        field_simp
    _ ≤ 2 * y ^ (-(1 / 20) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy.le _)
        calc (4 : ℝ) ^ (1 / 20 : ℝ) ≤ 4 ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := by
              rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]

omit H in
/-- The balls of an octave stay within the outer radius. -/
private lemma reach_le {g c t r : ℝ} (hg : 0 < g) (hs : g ≤ 1 / 1000000) (hr : 0 ≤ r)
    (hc : c ≤ (100 * g)⁻¹) (ht0 : 0 ≤ t) (ht : t ≤ g⁻¹ * r) :
    64 * c * t + 11 / 10 * r ≤ (g ^ 2)⁻¹ * r := by
  have h8 : 10 ≤ (g ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity)]
    have h9 : g ^ 2 ≤ g := pow_le_of_le_one hg.le (by linarith only [hs]) two_ne_zero
    linarith only [h9, hs]
  calc _ ≤ 64 * (100 * g)⁻¹ * (g⁻¹ * r) + 11 / 10 * r := by gcongr
    _ = (64 / 100 * (g ^ 2)⁻¹ + 11 / 10) * r := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [h8]) hr

/-- The octaves `s_i`, `i < m`. -/
lemma Comparable.octave (j i : ℕ) (hi : i < shellOctaves η Q j) {R : ℝ}
    (hR : (shellCoupling η Q j ^ 5)⁻¹ * shellRadius η Q (j + 1) ≤ R) :
    IsOctave η Q R (shellGauge η Q j i) (coupling η Q (shellTile η Q j) ^ (-(1 / 20) : ℝ))
        (shellOctave η Q j i) ∧
      ∀ a : Plane, ‖a‖ ≤ 11 / 10 * shellRadius η Q (j + 1) →
        ball a (64 * coupling η Q (shellGauge η Q j i) ^ (-(1 / 6) : ℝ) * shellOctave η Q j i) ⊆
          ball 0 (shellOuter η Q j) := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr := one_le_shellRadius η Q j
  have h3 := H.radius_mono (Nat.le_succ j)
  have hr' : 0 < shellRadius η Q (j + 1) := by linarith only [hr, h3]
  have hhalf := H.half_le j
  obtain ⟨-, h1, h2⟩ := H.tile j
  have hh : 0 < shellTile η Q j := lt_trans (by positivity) h1
  have ht := H.top j
  have hsi : shellOctave η Q j i ≤ (shellCoupling η Q j)⁻¹ * shellRadius η Q (j + 1) := by
    have h4 : 2 * shellOctave η Q j i ≤ shellOctave η Q j (shellOctaves η Q j) := by
      unfold shellOctave
      rw [← mul_assoc, ← pow_succ']
      gcongr
      · norm_num
      · exact hi
    linarith only [h4, ht.2]
  have hsh : shellTile η Q j ≤ shellOctave η Q j i :=
    le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  have hinv : (shellCoupling η Q j)⁻¹ ≤ (shellCoupling η Q j ^ 5)⁻¹ :=
    inv_anti₀ (by positivity) (by
      simpa using pow_le_pow_of_le_one hg.le (by linarith only [hs]) (by norm_num : 1 ≤ 5))
  have hw : ∀ t, 2 * shellCoupling η Q j * shellTile η Q j ≤ t → t ≤ shellOctave η Q j i →
      shellCoupling η Q j / 2 ≤ coupling η Q t ∧ coupling η Q t ≤ 2 * shellCoupling η Q j := by
    refine fun t ht1 ht2 => H.window j (le_trans ?_ ht1) (ht2.trans (hsi.trans (by gcongr)))
    calc _ = 2 * shellCoupling η Q j *
          (shellCoupling η Q j ^ 4 * shellRadius η Q j / 2) := by ring
      _ ≤ _ := by gcongr
  have h2g : 2 * shellCoupling η Q j * shellTile η Q j ≤ shellTile η Q j :=
    mul_le_of_le_one_left hh.le (by linarith only [hs])
  obtain ⟨hx1, hx2⟩ := hw _ h2g hsh
  have hx0 := H.pos (shellTile η Q j)
  have hx3 : 2 * shellCoupling η Q j ≤ coupling η Q (shellTile η Q j) ^ (1 / 20 : ℝ) := by
    calc _ ≤ √(coupling η Q (shellTile η Q j)) := by
          refine Real.le_sqrt_of_sq_le (le_trans ?_ hx1)
          have h4 := mul_le_mul_of_nonneg_left hs hg.le
          linarith only [h4, hg]
      _ = coupling η Q (shellTile η Q j) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hx0 (by linarith only [hx2, hs]) (by norm_num)
  have hx4 : coupling η Q (shellTile η Q j) ^ (1 / 20 : ℝ) ≤ 1 :=
    Real.rpow_le_one hx0.le (by linarith only [hx2, hs]) (by norm_num)
  have hsi0 : 0 < shellOctave η Q j i := hh.trans_le hsh
  have hl : shellGauge η Q j i ≤ shellOctave η Q j i := mul_le_of_le_one_left hsi0.le hx4
  have hl' : 2 * shellCoupling η Q j * shellTile η Q j ≤ shellGauge η Q j i :=
    mul_le_mul hx3 hsh hh.le (by positivity)
  obtain ⟨hy1, hy2⟩ := hw _ hl' hl
  have hy0 := H.pos (shellGauge η Q j i)
  refine ⟨⟨?_, hl.trans (hsi.trans (le_trans (by gcongr) hR)), ⟨?_, ?_⟩, ?_⟩, fun a ha => ?_⟩
  · calc (coupling η Q (shellGauge η Q j i))⁻¹ ≤ (shellCoupling η Q j / 2)⁻¹ :=
          inv_anti₀ (by positivity) hy1
      _ ≤ shellCoupling η Q j ^ 5 * shellRadius η Q j := by
          rw [inv_div, div_le_iff₀ hg]
          have h7 : shellCoupling η Q j ^ 4 ≤ 1 / 4 := by
            calc _ ≤ shellCoupling η Q j ^ 1 :=
                  pow_le_pow_of_le_one hg.le (by linarith only [hs]) (by norm_num)
              _ ≤ _ := by rw [pow_one]; linarith only [hs]
          have h8 : 2 * shellCoupling η Q j ^ 4 ≤
            shellRadius η Q j * shellCoupling η Q j ^ 10 := by linarith only [h7, hhalf]
          refine le_of_mul_le_mul_right (h8.trans_eq ?_) (by positivity :
            0 < shellCoupling η Q j ^ 4)
          ring
      _ ≤ 2 * shellCoupling η Q j * shellTile η Q j := by
          calc _ = 2 * shellCoupling η Q j *
                (shellCoupling η Q j ^ 4 * shellRadius η Q j / 2) := by ring
            _ ≤ _ := by gcongr
      _ ≤ _ := hl'
  · have := rpow_neg_le_two_mul (x := coupling η Q (shellGauge η Q j i)) hx0
      (by linarith only [hx2, hy1])
    linarith only [this]
  · exact rpow_neg_le_two_mul hy0 (by linarith only [hy2, hx1])
  · rw [shellGauge, ← mul_assoc, ← Real.rpow_add hx0]
    norm_num
  · have h7 : coupling η Q (shellGauge η Q j i) ^ (-(1 / 6) : ℝ) ≤
        (100 * shellCoupling η Q j)⁻¹ := by
      calc _ ≤ coupling η Q (shellGauge η Q j i) ^ (-(1 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hy0 (by linarith only [hy2, hs]) (by norm_num)
        _ = (√(coupling η Q (shellGauge η Q j i)))⁻¹ := by
            rw [Real.rpow_neg hy0.le, Real.sqrt_eq_rpow]
        _ ≤ _ := by
            refine inv_anti₀ (by positivity) (Real.le_sqrt_of_sq_le (le_trans ?_ hy1))
            have h4 := mul_le_mul_of_nonneg_left hs hg.le
            linarith only [h4, hg]
    refine ball_subset_ball' ?_
    rw [dist_zero_right]
    unfold shellOuter
    rw [rpow_neg_two hg]
    exact (add_le_add le_rfl ha).trans (reach_le hg hs hr'.le h7 hsi0.le hsi)

lemma Comparable.two_mul_le (j : ℕ) : 2 * shellRadius η Q j ≤ shellRadius η Q (j + 1) := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  refine le_trans ?_ (H.radius_succ j).1
  have := one_le_shellRadius η Q j
  gcongr
  rw [le_inv_comm₀ (by norm_num) (by positivity)]
  calc _ ≤ shellCoupling η Q j ^ 1 := pow_le_pow_of_le_one hg.le (by linarith) (by norm_num)
    _ ≤ _ := by linarith

lemma Comparable.tendsto : Tendsto (shellRadius η Q) atTop atTop := by
  have h : ∀ j : ℕ, (2 : ℝ) ^ j ≤ shellRadius η Q j := fun j => by
    induction j with
    | zero => simpa using one_le_shellRadius η Q 0
    | succ j ih => rw [pow_succ']; exact le_trans (by linarith) (H.two_mul_le j)
  exact tendsto_atTop_mono h (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- The shells `V_j`, `V_i` with `i ≥ j + 2` have distance at least one. -/
lemma Comparable.separated {j i : ℕ} (hji : j + 2 ≤ i) {x y : Plane} (hx : x ∈ shell η Q j)
    (hy : y ∈ shell η Q i) : 1 ≤ dist x y := by
  have hx' : ‖x‖ < shellCoupling η Q j ^ (-2 : ℝ) * shellRadius η Q (j + 1) := by
    simpa using hx.2
  have hy' : shellCoupling η Q i ^ 2 * shellRadius η Q i < ‖y‖ := by simpa using hy.1
  have hg := H.coupling_pos j
  have hG := H.coupling_pos (j + 1)
  have hGs := H.coupling_small (j + 1)
  have hG2 := H.coupling_pos (j + 2)
  have hgi := H.coupling_pos i
  have hr1 := one_le_shellRadius η Q (j + 1)
  have hr2 := one_le_shellRadius η Q (j + 2)
  have hri := one_le_shellRadius η Q i
  rw [rpow_neg_two hg] at hx'
  have h1 : (shellCoupling η Q j ^ 2)⁻¹ ≤ (shellCoupling η Q (j + 1) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hG.le (H.anti _ _ (H.radius_mono (by omega))) 2)
  have h2 : shellCoupling η Q (j + 2) ^ 2 * shellRadius η Q (j + 2) ≤
      shellCoupling η Q i ^ 2 * shellRadius η Q i := by
    have h3 := H.mono hr2 hri (H.radius_mono hji)
    have h4 : shellCoupling η Q i ≤ shellCoupling η Q (j + 2) := H.anti _ _ (H.radius_mono hji)
    change shellRadius η Q (j + 2) * shellCoupling η Q (j + 2) ^ 10 ≤
      shellRadius η Q i * shellCoupling η Q i ^ 10 at h3
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < shellCoupling η Q (j + 2) ^ 8)
    calc _ = shellRadius η Q (j + 2) * shellCoupling η Q (j + 2) ^ 10 := by ring
      _ ≤ _ := h3
      _ = shellCoupling η Q i ^ 2 * shellRadius η Q i * shellCoupling η Q i ^ 8 := by ring
      _ ≤ _ := by gcongr
  have h5 : shellCoupling η Q (j + 1) / 2 ≤ shellCoupling η Q (j + 2) := by
    refine (H.window (j + 1) ?_ ?_).1
    · calc _ ≤ 1 * shellRadius η Q (j + 1) := by
            gcongr; exact pow_le_one₀ hG.le (by linarith only [hGs])
        _ ≤ _ := by linarith only [H.two_mul_le (j + 1), hr1]
    · exact le_mul_of_one_le_left (by linarith only [hr2])
        ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ hG.le (by linarith only [hGs])))
  have h6 := (H.radius_succ (j + 1)).1
  have h7 : 4 * ((shellCoupling η Q (j + 1) ^ 2)⁻¹ * shellRadius η Q (j + 1)) ≤
      shellCoupling η Q (j + 2) ^ 2 * shellRadius η Q (j + 2) := by
    calc _ ≤ (shellCoupling η Q (j + 1) / 2) ^ 2 *
          ((shellCoupling η Q (j + 1) ^ 10)⁻¹ * shellRadius η Q (j + 1)) := by
          rw [← mul_assoc, ← mul_assoc]
          gcongr ?_ * _
          rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          have h8 : shellCoupling η Q (j + 1) ^ 6 ≤ 1 / 16 := by
            calc _ ≤ shellCoupling η Q (j + 1) ^ 1 :=
                  pow_le_pow_of_le_one hG.le (by linarith only [hGs]) (by norm_num)
              _ ≤ _ := by rw [pow_one]; linarith only [hGs]
          calc 4 * shellCoupling η Q (j + 1) ^ 10 =
              4 * shellCoupling η Q (j + 1) ^ 4 * shellCoupling η Q (j + 1) ^ 6 := by ring
            _ ≤ 4 * shellCoupling η Q (j + 1) ^ 4 * (1 / 16) := by gcongr
            _ = _ := by ring
      _ ≤ _ := by gcongr
  have h8 : 1 ≤ (shellCoupling η Q (j + 1) ^ 2)⁻¹ * shellRadius η Q (j + 1) :=
    one_le_mul_of_one_le_of_one_le
      ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ hG.le (by linarith only [hGs]))) hr1
  have h9 : (shellCoupling η Q j ^ 2)⁻¹ * shellRadius η Q (j + 1) ≤
      (shellCoupling η Q (j + 1) ^ 2)⁻¹ * shellRadius η Q (j + 1) := by gcongr
  rw [dist_comm, dist_eq_norm]
  linarith only [hx', hy', h2, h7, h8, h9, norm_sub_norm_le y x]

end

end DensShell

/-- `x.s910.shells`, §9.3, §9.3. -/
theorem Density.ShellLengths.proof_of (hC : Density.Coupling.Stmt)
    (hM : Density.CouplingLength.Stmt) : Density.ShellLengths.Stmt := by
  obtain ⟨γ, hγ, H⟩ := DensShell.exists_comparable hC hM
  refine ⟨33, γ, hγ, fun η Q hη hQ h => ?_⟩
  have H := H η Q hη hQ h
  refine ⟨H.tendsto, fun j i hji x hx y hy => H.separated hji hx hy, ?_⟩
  rintro j g r r' h d S m rfl rfl rfl rfl rfl rfl rfl
  have hg := H.coupling_pos j
  rw [DensShell.rpow_neg_ten hg, DensShell.rpow_neg_five hg]
  refine ⟨DensShell.shellRadius_eq_pow η Q j, ?_, (H.radius_succ j).1, (H.radius_succ j).2,
    (H.tile j).1, (H.tile j).2.1, (H.tile j).2.2, fun t ht => H.window j ht.1 ht.2,
    H.octaves_le j, (H.top j).1, (H.top j).2, (H.outer j).1, (H.outer j).2,
    fun R hR i hi => ⟨_, H.octave j i hi hR⟩⟩
  rw [div_le_iff₀ (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [H.half_le j]

end PlanarDrift
