module

public import PlanarDrift.Proofs.Density.Shell.Lengths
public import PlanarDrift.Proofs.Model.SetupSpace
public import PlanarDrift.Statements.Density.Suprema
public import PlanarDrift.Statements.Good.Ratios

/-! The assertions (i) and (ii) of the event in the proof of Proposition 9.7, §9.3: they hold if
the squares in Proposition 8.13 are good. -/

public section

open Set Metric

namespace PlanarDrift

namespace DensShell

lemma rpow_three_quarters_le {g c : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) :
    (c * (g ^ 2)⁻¹) ^ (-(3 / 4) : ℝ) ≤ c⁻¹ * g := by
  have h1 : (g ^ 2)⁻¹ ^ (-(3 / 4) : ℝ) = g ^ (3 / 2 : ℝ) := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      ← Real.rpow_natCast_mul hg.le]
    norm_num
  rw [Real.mul_rpow hc.le (by positivity), h1]
  have h2 : c ^ (-(3 / 4) : ℝ) ≤ c⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hc hc1 (by norm_num)
  have h3 : g ^ (3 / 2 : ℝ) ≤ g := by
    conv_rhs => rw [← Real.rpow_one g]
    exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  gcongr

/-- The sides of the squares in Proposition 8.13 for the shell (i): between `r'` and `4d`, and
between
`g² r` and `2 N r`. -/
@[expose] def ringSides (η Q : ℝ) (j N n : ℕ) : Set ℝ :=
  {T | ∃ i ∈ Finset.Icc 1 n, T = 4 * N * (shellOuter η Q j / N ^ i) ∨
    T = 4 * N * (N ^ i * (shellCoupling η Q j ^ 2 * shellRadius η Q j))}

/-- The sides of the squares in Proposition 8.13 for the disks (ii). -/
@[expose] def tileSides (η Q : ℝ) (j N n : ℕ) : Set ℝ :=
  {T | ∃ i ∈ Finset.Icc 1 n, T = 4 * N * (shellFactor η Q j * shellTile η Q j / 2 / N ^ i)}

section

variable {η Q : ℝ} (H : Comparable η Q)
include H

/-- The lengths between `g⁴ r/2` and `4 g⁻³ r'` have comparable couplings; they are at least one. -/
lemma Comparable.wide (j : ℕ) {t : ℝ} (h1 : shellCoupling η Q j ^ 4 * shellRadius η Q j / 2 ≤ t)
    (h2 : t ≤ 4 * (shellCoupling η Q j ^ 3)⁻¹ * shellRadius η Q (j + 1)) :
    1 ≤ t ∧ t ≤ (shellCoupling η Q j ^ 5)⁻¹ * shellRadius η Q (j + 1) ∧
      coupling η Q t ≤ 2 * shellCoupling η Q j := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr := one_le_shellRadius η Q j
  have hr' := one_le_shellRadius η Q (j + 1)
  have h3 := H.half_le j
  have h4 : t ≤ (shellCoupling η Q j ^ 5)⁻¹ * shellRadius η Q (j + 1) := by
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_succ _ 4, pow_succ _ 3]
    have : (shellCoupling η Q j ^ 3 * shellCoupling η Q j * shellCoupling η Q j)⁻¹ *
        shellCoupling η Q j ^ 3 = (shellCoupling η Q j ^ 2)⁻¹ := by field_simp
    rw [this, le_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith
  have h5 : shellCoupling η Q j ^ 5 * shellRadius η Q j ≤ t := by
    refine le_trans ?_ h1
    have : 0 < shellCoupling η Q j ^ 4 * shellRadius η Q j := by positivity
    rw [pow_succ]
    nlinarith
  refine ⟨?_, h4, (H.window j h5 h4).2⟩
  refine le_trans ?_ h1
  have h6 : shellCoupling η Q j ^ 6 ≤ 1 / 4 := by
    calc _ ≤ shellCoupling η Q j ^ 1 := pow_le_pow_of_le_one hg.le (by linarith) (by norm_num)
      _ ≤ _ := by linarith
  have h7 : shellRadius η Q j * shellCoupling η Q j ^ 10 =
    shellCoupling η Q j ^ 4 * shellRadius η Q j * shellCoupling η Q j ^ 6 := by ring
  rw [h7] at h3
  have h8 : 0 < shellCoupling η Q j ^ 4 * shellRadius η Q j := by positivity
  nlinarith

lemma Comparable.ring_side (j : ℕ) {N n : ℕ} (hN : 1 ≤ N) (hNg : (N : ℝ) ≤ (shellCoupling η Q j)⁻¹)
    (hn : (N : ℝ) ^ n ≤ 2 / 5 * (shellCoupling η Q j ^ 2)⁻¹) {T : ℝ}
    (hT : T ∈ ringSides η Q j N n) :
    shellCoupling η Q j ^ 4 * shellRadius η Q j / 2 ≤ T ∧
      T ≤ 4 * (shellCoupling η Q j ^ 3)⁻¹ * shellRadius η Q (j + 1) := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr := one_le_shellRadius η Q j
  have hr' := one_le_shellRadius η Q (j + 1)
  have hrr := H.radius_mono (Nat.le_succ j)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hg3 : (shellCoupling η Q j ^ 2)⁻¹ ≤ (shellCoupling η Q j ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one hg.le (by linarith) (by norm_num))
  have hg4 : shellCoupling η Q j ^ 4 ≤ shellCoupling η Q j ^ 2 :=
    pow_le_pow_of_le_one hg.le (by linarith) (by norm_num)
  obtain ⟨i, hi, rfl | rfl⟩ := hT
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    have h3 : (N : ℝ) ^ i ≤ N ^ n := pow_le_pow_right₀ hN1 h2
    have h4 : (N : ℝ) ≤ N ^ i := le_self_pow₀ hN1 (by omega)
    have hd : shellOuter η Q j = (shellCoupling η Q j ^ 2)⁻¹ * shellRadius η Q (j + 1) := by
      rw [shellOuter, rpow_neg_two hg]
    constructor
    · have h5 : shellRadius η Q (j + 1) ≤ shellOuter η Q j / N ^ i := by
        rw [le_div_iff₀ (by positivity), hd, mul_comm]
        gcongr
        exact (h3.trans hn).trans (by
          have : 0 < (shellCoupling η Q j ^ 2)⁻¹ := by positivity
          linarith)
      have h6 : shellCoupling η Q j ^ 4 * shellRadius η Q j ≤ 1 * shellRadius η Q j := by
        gcongr
        exact pow_le_one₀ hg.le (by linarith)
      have h7 : 1 * shellRadius η Q (j + 1) ≤ N * (shellOuter η Q j / N ^ i) := by gcongr
      have : shellRadius η Q j ≤ shellRadius η Q (j + 1) := hrr
      nlinarith
    · have h5 : N * (shellOuter η Q j / N ^ i) ≤ shellOuter η Q j := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
        gcongr
        rw [hd]; positivity
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left h5 (by norm_num)).trans ?_
      rw [hd, mul_assoc]
      gcongr
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    have h3 : (N : ℝ) ^ i ≤ N ^ n := pow_le_pow_right₀ hN1 h2
    have h4 : (1 : ℝ) ≤ N ^ i := one_le_pow₀ hN1
    constructor
    · calc _ ≤ 4 * 1 * (1 * (shellCoupling η Q j ^ 4 * shellRadius η Q j)) := by
            have : 0 < shellCoupling η Q j ^ 4 * shellRadius η Q j := by positivity
            linarith
        _ ≤ _ := by gcongr
    · calc _ ≤ 4 * (shellCoupling η Q j)⁻¹ * (2 / 5 * (shellCoupling η Q j ^ 2)⁻¹ *
            (shellCoupling η Q j ^ 2 * shellRadius η Q j)) := by
            gcongr
            exact h3.trans hn
        _ = 4 * (shellCoupling η Q j)⁻¹ * (2 / 5 * shellRadius η Q j) := by field_simp
        _ ≤ 4 * (shellCoupling η Q j ^ 3)⁻¹ * shellRadius η Q (j + 1) := by
            gcongr
            · exact pow_le_of_le_one hg.le (by linarith) (by norm_num)
            · have : shellRadius η Q j ≤ shellRadius η Q (j + 1) := hrr
              linarith

lemma Comparable.tile_side (j : ℕ) {N n : ℕ} (hN : 1 ≤ N)
    (hn : (N : ℝ) ^ n ≤ 1 / 4 * (shellCoupling η Q j ^ 2)⁻¹) {T : ℝ}
    (hT : T ∈ tileSides η Q j N n) :
    shellCoupling η Q j ^ 4 * shellRadius η Q j / 2 ≤ T ∧
      T ≤ 4 * (shellCoupling η Q j ^ 3)⁻¹ * shellRadius η Q (j + 1) := by
  have hg := H.coupling_pos j
  have hs := H.coupling_small j
  have hr := one_le_shellRadius η Q j
  have hrr : shellRadius η Q j ≤ shellRadius η Q (j + 1) := H.radius_mono (Nat.le_succ j)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨-, t1, t2⟩ := H.tile j
  have hh : 0 < shellTile η Q j := lt_trans (by positivity) t1
  have hhr : shellTile η Q j ≤ shellRadius η Q j :=
    t2.trans (mul_le_of_le_one_left (by linarith) (pow_le_one₀ hg.le (by linarith)))
  have hg3 : (shellCoupling η Q j ^ 2)⁻¹ ≤ (shellCoupling η Q j ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one hg.le (by linarith) (by norm_num))
  have hFe : shellFactor η Q j = (shellCoupling η Q j ^ 2)⁻¹ := by
    rw [shellFactor, rpow_neg_two hg]
  obtain ⟨i, hi, rfl⟩ := hT
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  have h3 : (N : ℝ) ^ i ≤ N ^ n := pow_le_pow_right₀ hN1 h2
  have h4 : (N : ℝ) ≤ N ^ i := le_self_pow₀ hN1 (by omega)
  rw [hFe]
  constructor
  · have h5 : shellTile η Q j ≤ (shellCoupling η Q j ^ 2)⁻¹ * shellTile η Q j / 2 / N ^ i := by
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ shellTile η Q j * (1 / 4 * (shellCoupling η Q j ^ 2)⁻¹) := by
            gcongr
            exact h3.trans hn
        _ ≤ _ := by
            have : 0 < (shellCoupling η Q j ^ 2)⁻¹ * shellTile η Q j := by positivity
            linarith
    calc _ ≤ 4 * 1 * shellTile η Q j := by linarith
      _ ≤ _ := by gcongr
  · have h5 : N * ((shellCoupling η Q j ^ 2)⁻¹ * shellTile η Q j / 2 / N ^ i) ≤
        (shellCoupling η Q j ^ 2)⁻¹ * shellTile η Q j / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      gcongr
    calc _ = 4 * (N * ((shellCoupling η Q j ^ 2)⁻¹ * shellTile η Q j / 2 / N ^ i)) := by ring
      _ ≤ 4 * ((shellCoupling η Q j ^ 2)⁻¹ * shellTile η Q j) := by
          have : 0 < (shellCoupling η Q j ^ 2)⁻¹ * shellTile η Q j := by positivity
          linarith
      _ ≤ 4 * ((shellCoupling η Q j ^ 3)⁻¹ * shellRadius η Q (j + 1)) := by
          gcongr
          exact hhr.trans hrr
      _ = _ := by ring

end

/-- (i) and (ii) of the event from good squares. -/
theorem exists_ratios (hR : Good.Ratios.Stmt) (hV : Density.SolutionRules.Stmt) :
    ∃ (N : ℕ) (δ₀ C : ℝ), 8 ≤ N ∧ δ₀ ∈ Ioc (0 : ℝ) 1 ∧ 0 < C ∧ ∀ (η Q : ℝ), Comparable η Q →
      ∀ (j : ℕ) (b : Drift), (N : ℝ) ≤ (shellCoupling η Q j)⁻¹ →
      ∀ n : ℕ, ((N : ℝ) ^ n ≤ 2 / 5 * (shellCoupling η Q j ^ 2)⁻¹ →
          2 / 5 * (shellCoupling η Q j ^ 2)⁻¹ < (N : ℝ) ^ (n + 1) →
          (∀ T ∈ ringSides η Q j N n, IsGoodSomeLength η δ₀ b 0 T) →
          ∀ w₁ ∈ fluxSols η b (shell η Q j), ∀ w₂ ∈ fluxSols η b (shell η Q j), ∀ x x' : Plane,
            ‖x‖ ∈ Icc (2 / 5 * shellRadius η Q j) (11 / 10 * shellRadius η Q (j + 1)) →
            ‖x'‖ ∈ Icc (2 / 5 * shellRadius η Q j) (11 / 10 * shellRadius η Q (j + 1)) →
            |Real.log (w₁ x / w₂ x) - Real.log (w₁ x' / w₂ x')| ≤ C * shellCoupling η Q j) ∧
        ((N : ℝ) ^ n ≤ 1 / 4 * (shellCoupling η Q j ^ 2)⁻¹ →
          1 / 4 * (shellCoupling η Q j ^ 2)⁻¹ < (N : ℝ) ^ (n + 1) → ∀ a₀ : Plane,
          (∀ T ∈ tileSides η Q j N n, IsGoodSomeLength η δ₀ b a₀ T) →
          ∀ a : Plane, dist a a₀ < shellTile η Q j →
            ∀ w₁ ∈ posSols η b (ball a (shellFactor η Q j * shellTile η Q j)),
            ∀ w₂ ∈ posSols η b (ball a (shellFactor η Q j * shellTile η Q j)),
            ∀ x ∈ closedBall a (shellTile η Q j), ∀ x' ∈ closedBall a (shellTile η Q j),
              |Real.log (w₁ x / w₂ x) - Real.log (w₁ x' / w₂ x')| ≤ C * shellCoupling η Q j) := by
  obtain ⟨N, δ₀, C, hN, hδ₀, hC, hR⟩ := hR
  refine ⟨N, δ₀, 4 * C, hN, hδ₀, by positivity, fun η Q H j b hNg n => ⟨?_, ?_⟩⟩
  · intro h1 h2 hgood w₁ hw₁ w₂ hw₂
    have hg := H.coupling_pos j
    have hs := H.coupling_small j
    have hr := one_le_shellRadius η Q j
    have hr' := one_le_shellRadius η Q (j + 1)
    have hNF : (N : ℝ) ≤ 2 / 5 * (shellCoupling η Q j ^ 2)⁻¹ := by
      refine hNg.trans ?_
      rw [pow_two, mul_inv, ← mul_assoc]
      refine le_mul_of_one_le_left (by positivity) ?_
      rw [← div_eq_mul_inv, le_div_iff₀ hg]
      linarith
    have hd : shellOuter η Q j = (shellCoupling η Q j ^ 2)⁻¹ * shellRadius η Q (j + 1) := by
      rw [shellOuter, rpow_neg_two hg]
    have hd0 : 0 < shellOuter η Q j := by rw [hd]; positivity
    have key := (hR η b 0 _ (shellOuter η Q j) n hNF h1 h2 hd0
      fun i hi => hgood _ ⟨i, hi, Or.inl rfl⟩).1 (shellCoupling η Q j ^ 2 * shellRadius η Q j)
      (by positivity) (by
        have := H.two_mul_le j
        have e : ((2 / 5 * (shellCoupling η Q j ^ 2)⁻¹) ^ 2)⁻¹ * shellOuter η Q j =
            shellCoupling η Q j ^ 2 * (25 / 4 * shellRadius η Q (j + 1)) := by
          rw [hd]; field_simp; norm_num
        rw [e]
        exact mul_lt_mul_of_pos_left (by linarith) (by positivity))
      (fun i hi => hgood _ ⟨i, hi, Or.inr rfl⟩)
    have hsh : shell η Q j = annulus 0 (shellCoupling η Q j ^ 2 * shellRadius η Q j)
        (shellOuter η Q j) := rfl
    rw [← hsh] at key
    have e1 : 2 / 5 * (shellCoupling η Q j ^ 2)⁻¹ * (shellCoupling η Q j ^ 2 * shellRadius η Q j) =
        2 / 5 * shellRadius η Q j := by field_simp
    have e2 : shellOuter η Q j / (2 / 5 * (shellCoupling η Q j ^ 2)⁻¹) =
        5 / 2 * shellRadius η Q (j + 1) := by rw [hd]; field_simp
    rw [e1, e2] at key
    have h3 := rpow_three_quarters_le (c := 2 / 5) hg (by linarith) (by norm_num) (by norm_num)
    have h4 : C * (2 / 5 * (shellCoupling η Q j ^ 2)⁻¹) ^ (-(3 / 4) : ℝ) ≤
        4 * C * shellCoupling η Q j := by
      calc _ ≤ C * ((2 / 5)⁻¹ * shellCoupling η Q j) := by gcongr
        _ ≤ _ := by
          have : 0 < C * shellCoupling η Q j := by positivity
          norm_num
          nlinarith
    intro x x' hx hx'
    rw [← dist_zero_right] at hx hx'
    refine abs_le.2 ⟨?_, ?_⟩
    · have := (key w₁ hw₁ w₂ hw₂ x' x hx'.1 (hx'.2.trans (by linarith)) hx.1
        (hx.2.trans (by linarith))).trans h4
      linarith
    · exact (key w₁ hw₁ w₂ hw₂ x x' hx.1 (hx.2.trans (by linarith)) hx'.1
        (hx'.2.trans (by linarith))).trans h4
  · intro h1 h2 a₀ hgood a ha w₁ hw₁ w₂ hw₂ x hx x' hx'
    have hg := H.coupling_pos j
    have hs := H.coupling_small j
    have hh : 0 < shellTile η Q j := by
      have := (H.tile j).2.1
      have := one_le_shellRadius η Q j
      refine lt_trans ?_ (H.tile j).2.1
      positivity
    have hFe : shellFactor η Q j = (shellCoupling η Q j ^ 2)⁻¹ := by
      rw [shellFactor, rpow_neg_two hg]
    have hF8 : 8 ≤ shellFactor η Q j := by
      rw [hFe, le_inv_comm₀ (by norm_num) (by positivity)]
      nlinarith
    have hNF : (N : ℝ) ≤ 1 / 4 * (shellCoupling η Q j ^ 2)⁻¹ := by
      refine hNg.trans ?_
      rw [pow_two, mul_inv, ← mul_assoc]
      refine le_mul_of_one_le_left (by positivity) ?_
      rw [← div_eq_mul_inv, le_div_iff₀ hg]
      linarith
    have key := (hR η b a₀ _ (shellFactor η Q j * shellTile η Q j / 2) n hNF h1 h2 (by positivity)
      fun i hi => hgood _ ⟨i, hi, rfl⟩).2
    have e : shellFactor η Q j * shellTile η Q j / 2 / (1 / 4 * (shellCoupling η Q j ^ 2)⁻¹) =
        2 * shellTile η Q j := by rw [hFe]; field_simp; norm_num
    rw [e] at key
    have hsub : ball a₀ (shellFactor η Q j * shellTile η Q j / 2) ⊆
        ball a (shellFactor η Q j * shellTile η Q j) := by
      refine ball_subset_ball' ?_
      rw [dist_comm]
      nlinarith
    have hw : ∀ w ∈ posSols η b (ball a (shellFactor η Q j * shellTile η Q j)),
        w ∈ posSols η b (ball a₀ (shellFactor η Q j * shellTile η Q j / 2)) :=
      (hV η b b.measurable_coe b.norm_value_le _ isOpen_ball).2.1 _ hsub isOpen_ball
    have hxb : ∀ y ∈ closedBall a (shellTile η Q j), y ∈ ball a₀ (2 * shellTile η Q j) :=
      fun y hy => by
        have := dist_triangle y a a₀
        have := mem_closedBall.1 hy
        rw [mem_ball]; linarith
    have h3 := rpow_three_quarters_le (c := 1 / 4) hg (by linarith) (by norm_num) (by norm_num)
    have h4 : C * (1 / 4 * (shellCoupling η Q j ^ 2)⁻¹) ^ (-(3 / 4) : ℝ) ≤
        4 * C * shellCoupling η Q j := by
      calc _ ≤ C * ((1 / 4)⁻¹ * shellCoupling η Q j) := by gcongr
        _ = _ := by norm_num; ring
    refine abs_le.2 ⟨?_, ?_⟩
    · have := (key w₁ (hw _ hw₁) w₂ (hw _ hw₂) x' (hxb _ hx') x (hxb _ hx)).trans h4
      linarith
    · exact (key w₁ (hw _ hw₁) w₂ (hw _ hw₂) x (hxb _ hx) x' (hxb _ hx')).trans h4

end DensShell

end PlanarDrift
