module

public import PlanarDrift.Proofs.Residual.AssemblySums
public import PlanarDrift.Statements.Residual.AllScales
public import PlanarDrift.Statements.Residual.Leading
public import PlanarDrift.Statements.Residual.Params

/-! Assembly of Lemma 11.10, Steps 1 and 6, §11.5: the events, the points `|x| ≥
N`, and the absorption. The least number `A` of the paper is replaced by an iteration, which starts
at the finite bound (11.15). -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PlanarDrift

/-! ### Elementary facts -/

lemma isTestAt_zero {t : ℝ} {x : Plane} : IsTestAt t x (0 : Plane → Plane) where
  contDiff := contDiff_const
  support := by simp
  bound := fun j _ y => by
    rw [show (0 : Plane → Plane) = fun _ => (0 : Plane) from rfl, iteratedFDeriv_fun_zero]
    simp

lemma SeminormLE.nonneg {L : (Plane → Plane) → ℝ} {t A : ℝ} (h : SeminormLE L t A) : 0 ≤ A := by
  have := (abs_nonneg _).trans (h 0 0 isTestAt_zero)
  exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)

/-- Step 6, §11.5: the absorption. -/
lemma Scales.AllScales.absorb {S : Scales} {b : Drift} {a a₀ : ℝ} (ha : 0 ≤ a) (ha₀ : 0 ≤ a₀)
    (h0 : S.AllScales b a₀) (step : ∀ a', 0 ≤ a' → S.AllScales b a' → S.AllScales b (a + a' / 2)) :
    S.AllScales b (2 * a) := by
  have key : ∀ k : ℕ, S.AllScales b (2 * a * (1 - (1 / 2) ^ k) + a₀ * (1 / 2) ^ k) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := sub_nonneg.2 h1
      convert step _ (by positivity) ih using 1
      rw [pow_succ]; ring
  have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Tendsto (fun k : ℕ => 2 * a * (1 - (1 / 2 : ℝ) ^ k) + a₀ * (1 / 2) ^ k) atTop
      (𝓝 (2 * a)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (2 * a) |>.add
      (h1.const_mul a₀)
  intro j x φ hφ
  exact ge_of_tendsto ((hu.mul_const _).mul_const _) (.of_forall fun k => key k j x φ hφ)

/-- The numbers `K` and `τ_*` exist. -/
lemma Scales.exists_isDyadic {S : Scales} (hM : 1 ≤ S.M) (hq0 : 0 < S.g) (hq : S.g ≤ 1)
    (hP : 0 ≤ S.P) (hr : 1 ≤ S.r) : ∃ κ m, S.IsDyadic κ m := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (one_le_pow₀ hM (n := 2)) (one_lt_two (α := ℝ))
  have hκ : ∃ κ : ℕ, S.M ^ 2 ≤ 2 ^ κ ∧ (2 : ℝ) ^ κ < 2 * S.M ^ 2 := by
    rcases h1.eq_or_lt with h | h
    · exact ⟨n, h.ge, by rw [h]; linarith only [one_le_pow₀ hM (n := 2)]⟩
    · exact ⟨n + 1, h2.le, by rw [pow_succ]; linarith only [h]⟩
  obtain ⟨κ, h3, h4⟩ := hκ
  obtain ⟨m, h5, h6⟩ := exists_nat_pow_near_of_lt_one (x := max (S.g ^ (S.P / 4)) S.r⁻¹)
    (y := (1 / 2 : ℝ)) (lt_max_of_lt_left (by positivity))
    (max_le (Real.rpow_le_one hq0.le hq (by positivity)) (inv_le_one_of_one_le₀ hr))
    (by norm_num) (by norm_num)
  exact ⟨κ, m, h3, h4, h6, by rw [pow_succ] at h5; linarith only [h5]⟩

/-- `t^{1-ε} ≤ g^{-P/400} μ(t)`, from (11.13). -/
lemma rpow_le_weight {g P t : ℝ} (hg : 0 < g) (ht : 0 < t) (ht1 : t ≤ 1) :
    t ^ (1 - 1 / 1000 : ℝ) ≤ g ^ (-(P / 400)) * scaleWeight (g ^ (P / 8)) t := by
  have h1 : g ^ (-(P / 400)) * g ^ (P / 400) = 1 := by rw [← Real.rpow_add hg]; simp
  calc t ^ (1 - 1 / 1000 : ℝ) ≤ t ^ (49 / 50 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
    _ = g ^ (-(P / 400)) * (t ^ (49 / 50 : ℝ) * g ^ (P / 400)) := by
        rw [mul_left_comm, h1, mul_one]
    _ = g ^ (-(P / 400)) * (t ^ (49 / 50 : ℝ) * (g ^ (P / 8)) ^ (1 / 50 : ℝ)) := by
        rw [← Real.rpow_mul hg.le]; ring_nf
    _ ≤ _ := by
        unfold scaleWeight
        gcongr
        exact le_max_right _ _

lemma scaleWeight_le_one {θ t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hθ : θ ≤ 1) :
    scaleWeight θ t ≤ 1 :=
  (mul_le_mul (Real.rpow_le_one ht.le ht1 (by norm_num))
    (Real.rpow_le_one (ht.le.trans (le_max_left _ _)) (max_le ht1 hθ) (by norm_num))
    (by positivity) zero_le_one).trans_eq (one_mul 1)

/-- The points `|x| ≥ N`, §11.5. -/
lemma far_le {S : Scales} {C : ℝ} {b : Drift} (hg : 0 < S.g) (hg1 : S.g ≤ 1) (hP : 1 ≤ S.P)
    (hA : 100 ≤ S.A) (hN : S.A * S.P * Real.log S.g⁻¹ ≤ S.N) (hC0 : 0 ≤ C) (hC : C * S.g ≤ 1)
    (hb : S.CrudeBounds C b) (j : ℕ) {x : Plane} {φ : Plane → Plane} (hx : S.N ≤ ‖x‖)
    (hφ : IsTestAt ((1 / 2 : ℝ) ^ j) x φ) :
    |S.rhs b φ| ≤ S.g * S.weight ((1 / 2 : ℝ) ^ j) * Real.exp (‖x‖ / 8) := by
  set t : ℝ := (1 / 2 : ℝ) ^ j with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlog : 0 ≤ Real.log S.g⁻¹ := Real.log_nonneg (by rwa [one_le_inv₀ hg])
  have hw : 0 < S.weight t := ht0.trans_le (le_scaleWeight ht0)
  have h1 : Real.exp (‖x‖ / 16) ≤ S.g ^ (6 * S.P) * Real.exp (‖x‖ / 8) := by
    have e : S.g ^ (6 * S.P) = Real.exp (-(6 * S.P * Real.log S.g⁻¹)) := by
      rw [Real.rpow_def_of_pos hg, Real.log_inv]; ring_nf
    rw [e, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : 100 * S.P * Real.log S.g⁻¹ ≤ S.A * S.P * Real.log S.g⁻¹ := by gcongr
    have h3 : 0 ≤ S.P * Real.log S.g⁻¹ := by positivity
    linarith only [h2, h3, hN, hx]
  calc |S.rhs b φ| ≤ C * S.g ^ (-(S.P / 1000)) * t ^ (1 - 1 / 1000 : ℝ) * Real.exp (‖x‖ / 16) :=
        hb.rhs j x φ hφ
    _ ≤ C * S.g ^ (-(S.P / 1000)) * (S.g ^ (-(S.P / 400)) * S.weight t) *
          (S.g ^ (6 * S.P) * Real.exp (‖x‖ / 8)) := by
        have := rpow_le_weight (P := S.P) hg ht0 ht1
        change _ ≤ _ * S.weight t at this
        gcongr
    _ = C * S.g ^ (S.P * (6 - 7 / 2000)) * S.weight t * Real.exp (‖x‖ / 8) := by
        have : S.g ^ (S.P * (6 - 7 / 2000)) =
            S.g ^ (-(S.P / 1000)) * S.g ^ (-(S.P / 400)) * S.g ^ (6 * S.P) := by
          rw [← Real.rpow_add hg, ← Real.rpow_add hg]; ring_nf
        rw [this]; ring
    _ ≤ C * S.g ^ (2 : ℝ) * S.weight t * Real.exp (‖x‖ / 8) := by
        have : S.g ^ (S.P * (6 - 7 / 2000)) ≤ S.g ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hP])
        gcongr
    _ = C * S.g * (S.g * S.weight t * Real.exp (‖x‖ / 8)) := by
        rw [Real.rpow_two]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hC

/-! ### One realization -/

/-- The bounds of Steps 3, 4 and 5 for one realization, with numbers `l₃`, `l₄`, `l₅` for `Λ`. -/
structure Scales.StepBounds (S : Scales) (ω : Plane → ℝ) (κ m : ℕ) (l₃ l₄ l₅ : ℝ) (b : Drift) :
    Prop where
  subdivide : ∀ a : ℝ, 0 ≤ a → S.AllScales b a → ∀ (j : ℕ) (x : Plane) (φ : Plane → Plane),
    j + κ ≤ m → (1 / 2 : ℝ) ^ j ≤ S.g ^ (1 / 40 : ℝ) → ‖x‖ ≤ S.N → IsTestAt ((1 / 2 : ℝ) ^ j) x φ →
      |S.rhs b φ| ≤ (l₃ * S.δ * (1 + a) + a / 4) * S.weight ((1 / 2 : ℝ) ^ j) * Real.exp (‖x‖ / 8)
  smallest : ∀ a : ℝ, 0 ≤ a → S.AllScales b a → ∀ (j : ℕ) (x : Plane) (φ : Plane → Plane),
    m ≤ j + κ → ‖x‖ ≤ S.N → IsTestAt ((1 / 2 : ℝ) ^ j) x φ →
      |S.rhs b φ| ≤ l₄ * √S.g * (1 + a) * S.weight ((1 / 2 : ℝ) ^ j) * Real.exp (‖x‖ / 8)
  large : ∀ a : ℝ, 0 ≤ a → S.AllScales b a → ∀ (j : ℕ) (x : Plane) (φ : Plane → Plane),
    S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ j → ‖x‖ ≤ S.N → IsTestAt ((1 / 2 : ℝ) ^ j) x φ →
      |S.rhs b φ - S.leading ω b φ| ≤
        l₅ * (S.g ^ (3 / 5 : ℝ) + S.g ^ (1 / 10 : ℝ) * a) * Real.exp (‖x‖ / 8)

/-- Step 6: the assertions of Lemma 11.10 on the event of Step 1. `l₂` is the number `Λ` of (d), and
`lam` is larger than the sum of all these numbers. -/
lemma controlled_of_steps {S : Scales} {ω : Plane → ℝ} {κ m : ℕ} {C l₂ l₃ l₄ l₅ lam : ℝ} {b : Drift}
    (hg : 0 < S.g) (hg1 : S.g ≤ 1) (hP : 1 ≤ S.P) (hA : 100 ≤ S.A)
    (hN : S.A * S.P * Real.log S.g⁻¹ ≤ S.N) (hC0 : 0 ≤ C) (hC : C * S.g ≤ 1)
    (h₂ : 0 ≤ l₂) (h₄ : 0 ≤ l₄) (h₅ : 0 ≤ l₅) (hδ0 : 0 ≤ l₃ * S.δ)
    (hδ : l₃ * S.δ ≤ (lam - l₂ - l₄ - l₅ - 1) * √S.g)
    (hsmall : 4 * lam * S.g ^ (3 / 40 : ℝ) ≤ 1) (hb : S.CrudeBounds C b)
    (hd : ∀ j : ℕ, S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ j →
      SeminormLE (S.leading ω b) ((1 / 2 : ℝ) ^ j) (l₂ * √S.g * (1 / 2 : ℝ) ^ j))
    (hs : S.StepBounds ω κ m l₃ l₄ l₅ b) : S.Controlled ω C (3 * lam ^ 2) b := by
  have hsg : 0 < √S.g := Real.sqrt_pos.2 hg
  have hd3 : 0 ≤ lam - l₂ - l₄ - l₅ - 1 := nonneg_of_mul_nonneg_left (hδ0.trans hδ) hsg
  have hlam1 : 1 ≤ lam := by linarith only [hd3, h₂, h₄, h₅]
  have hsq : √S.g ≤ S.g ^ (3 / 40 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  have hq : ∀ l : ℝ, l ≤ lam → l * S.g ^ (3 / 40 : ℝ) ≤ 1 / 4 := fun l hl => by
    have : l * S.g ^ (3 / 40 : ℝ) ≤ lam * S.g ^ (3 / 40 : ℝ) := by gcongr
    linarith only [this, hsmall]
  have ht0 : ∀ j : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ j := fun j => by positivity
  have ht1 : ∀ j : ℕ, (1 / 2 : ℝ) ^ j ≤ 1 := fun j => pow_le_one₀ (by norm_num) (by norm_num)
  have hw : ∀ j : ℕ, (1 / 2 : ℝ) ^ j ≤ S.weight ((1 / 2 : ℝ) ^ j) := fun j =>
    le_scaleWeight (ht0 j)
  have hw0 : ∀ j : ℕ, 0 < S.weight ((1 / 2 : ℝ) ^ j) := fun j => (ht0 j).trans_le (hw j)
  have hw1 : ∀ j : ℕ, S.weight ((1 / 2 : ℝ) ^ j) ≤ 1 := fun j =>
    scaleWeight_le_one (ht0 j) (ht1 j) (Real.rpow_le_one hg.le hg1 (by positivity))
  have hgs : S.g ≤ √S.g := by
    rw [Real.sqrt_eq_rpow]
    nth_rewrite 1 [← Real.rpow_one S.g]
    exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  have hcrude : ∀ j : ℕ, SeminormLE (S.rhs b) ((1 / 2 : ℝ) ^ j)
      (C * S.g ^ (-(S.P / 1000)) * ((1 / 2 : ℝ) ^ j) ^ (1 - 1 / 1000 : ℝ)) := fun j x φ hφ =>
    (hb.rhs j x φ hφ).trans (by gcongr; norm_num)
  -- the finite bound at the start
  have h0 : S.AllScales b (C * S.g ^ (-(S.P / 1000)) * S.g ^ (-(S.P / 400))) := fun j x φ hφ => by
    refine (hcrude j x φ hφ).trans ?_
    have := rpow_le_weight (P := S.P) hg (ht0 j) (ht1 j)
    change _ ≤ _ * S.weight _ at this
    have h := mul_le_mul_of_nonneg_left this
      (by positivity : 0 ≤ C * S.g ^ (-(S.P / 1000)))
    exact mul_le_mul_of_nonneg_right (h.trans_eq (by ring)) (Real.exp_pos _).le
  have hall : S.AllScales b (2 * (lam * √S.g)) := by
    refine Scales.AllScales.absorb (by positivity) (by positivity) h0 fun a ha hS j x φ hφ => ?_
    rcases le_total (S.N : ℝ) ‖x‖ with hx | hx
    · refine (far_le hg hg1 hP hA hN hC0 hC hb j hx hφ).trans ?_
      have h1 : √S.g ≤ lam * √S.g := le_mul_of_one_le_left hsg.le hlam1
      have := hw0 j
      gcongr
      linarith only [h1, hgs, ha]
    have main : |S.rhs b φ| ≤
        (lam * √S.g + a / 2) * S.weight ((1 / 2 : ℝ) ^ j) * Real.exp (‖x‖ / 8) := by
      rcases le_total (S.g ^ (1 / 40 : ℝ)) ((1 / 2 : ℝ) ^ j) with hj | hj
      · have h1 := hs.large a ha hS j x φ hj hx hφ
        have h2 := hd j hj x φ hφ
        have h3 : S.g ^ (3 / 5 : ℝ) ≤ √S.g * S.weight ((1 / 2 : ℝ) ^ j) := by
          calc S.g ^ (3 / 5 : ℝ) ≤ S.g ^ (1 / 2 + 1 / 40 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
            _ = √S.g * S.g ^ (1 / 40 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_add hg]
            _ ≤ _ := by gcongr; exact hj.trans (hw j)
        have h4 : S.g ^ (1 / 10 : ℝ) ≤ S.g ^ (3 / 40 : ℝ) * S.weight ((1 / 2 : ℝ) ^ j) := by
          calc S.g ^ (1 / 10 : ℝ) = S.g ^ (3 / 40 : ℝ) * S.g ^ (1 / 40 : ℝ) := by
                rw [← Real.rpow_add hg]; norm_num
            _ ≤ _ := by gcongr; exact hj.trans (hw j)
        have h5 : l₅ * (S.g ^ (3 / 5 : ℝ) + S.g ^ (1 / 10 : ℝ) * a) ≤
            (l₅ * √S.g + a / 4) * S.weight ((1 / 2 : ℝ) ^ j) := by
          calc _ ≤ l₅ * (√S.g * S.weight ((1 / 2 : ℝ) ^ j) +
                S.g ^ (3 / 40 : ℝ) * S.weight ((1 / 2 : ℝ) ^ j) * a) := by gcongr
            _ = (l₅ * √S.g + l₅ * S.g ^ (3 / 40 : ℝ) * a) * S.weight ((1 / 2 : ℝ) ^ j) := by ring
            _ ≤ (l₅ * √S.g + 1 / 4 * a) * S.weight ((1 / 2 : ℝ) ^ j) := by
                have := hq l₅ (by linarith only [hd3, h₂, h₄])
                have := (hw0 j).le
                gcongr
            _ = _ := by ring
        have h6 : l₂ * √S.g * (1 / 2 : ℝ) ^ j ≤ l₂ * √S.g * S.weight ((1 / 2 : ℝ) ^ j) := by
          gcongr; exact hw j
        have h7 : (l₂ + l₅) * √S.g ≤ lam * √S.g := by gcongr; linarith only [hd3, h₄]
        calc |S.rhs b φ| ≤ |S.rhs b φ - S.leading ω b φ| + |S.leading ω b φ| := by
              simpa using abs_add_le (S.rhs b φ - S.leading ω b φ) (S.leading ω b φ)
          _ ≤ (l₅ * (S.g ^ (3 / 5 : ℝ) + S.g ^ (1 / 10 : ℝ) * a) +
                l₂ * √S.g * (1 / 2 : ℝ) ^ j) * Real.exp (‖x‖ / 8) := by
              rw [add_mul]; exact add_le_add h1 h2
          _ ≤ ((l₅ * √S.g + a / 4) * S.weight ((1 / 2 : ℝ) ^ j) +
                l₂ * √S.g * S.weight ((1 / 2 : ℝ) ^ j)) * Real.exp (‖x‖ / 8) := by gcongr
          _ = ((l₂ + l₅) * √S.g + a / 4) * S.weight ((1 / 2 : ℝ) ^ j) * Real.exp (‖x‖ / 8) := by
              ring
          _ ≤ _ := by
              have := (hw0 j).le
              gcongr
              norm_num
      · rcases le_total (j + κ) m with hκ | hκ
        · refine (hs.subdivide a ha hS j x φ hκ hj hx hφ).trans ?_
          have h1 : l₃ * S.δ ≤ lam * √S.g := hδ.trans (by gcongr; linarith only [h₂, h₄, h₅])
          have h2 : l₃ * S.δ ≤ 1 / 4 := by
            refine h1.trans (le_trans ?_ (hq lam le_rfl))
            gcongr
          have h3 : l₃ * S.δ * (1 + a) + a / 4 ≤ lam * √S.g + a / 2 := by
            linarith only [h1, mul_le_mul_of_nonneg_right h2 ha]
          have := (hw0 j).le
          gcongr
        · refine (hs.smallest a ha hS j x φ hκ hx hφ).trans ?_
          have h1 : l₄ * √S.g ≤ lam * √S.g := by gcongr; linarith only [hd3, h₂, h₅]
          have h2 : l₄ * √S.g ≤ 1 / 4 := by
            refine h1.trans (le_trans ?_ (hq lam le_rfl))
            gcongr
          have h3 : l₄ * √S.g * (1 + a) ≤ lam * √S.g + a / 2 := by
            linarith only [h1, mul_le_mul_of_nonneg_right h2 ha, ha]
          have := (hw0 j).le
          gcongr
    exact main
  have hlam2 : lam ≤ lam ^ 2 := le_self_pow₀ hlam1 two_ne_zero
  refine ⟨fun j => ?_, hcrude, fun j hj B hB x φ hφ => ?_⟩
  · intro x φ hφ
    refine (hall j x φ hφ).trans ?_
    have h1 : 2 * (lam * √S.g) ≤ 3 * lam ^ 2 * √S.g := by
      rw [← mul_assoc]; gcongr ?_ * _; linarith only [hlam1, hlam2]
    have := (hw0 j).le
    gcongr
  · have hB0 := hB.nonneg
    have hg35 : S.g ≤ S.g ^ (3 / 5 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one S.g]
      exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
    rcases le_total (S.N : ℝ) ‖x‖ with hx | hx
    · refine (far_le hg hg1 hP hA hN hC0 hC hb j hx hφ).trans ?_
      gcongr
      have h1 := mul_le_of_le_one_right hg.le (hw1 j)
      have h2 : S.g ^ (3 / 5 : ℝ) ≤ 3 * lam ^ 2 * S.g ^ (3 / 5 : ℝ) :=
        le_mul_of_one_le_left (by positivity) (by linarith only [hlam1, hlam2])
      linarith only [h1, h2, hg35, hB0]
    · have h1 := hs.large _ (by positivity) hall j x φ hj hx hφ
      have h2 := hB x φ hφ
      have e : S.g ^ (1 / 10 : ℝ) * √S.g = S.g ^ (3 / 5 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hg]; norm_num
      calc |S.rhs b φ| ≤ |S.rhs b φ - S.leading ω b φ| + |S.leading ω b φ| := by
            simpa using abs_add_le (S.rhs b φ - S.leading ω b φ) (S.leading ω b φ)
        _ ≤ (l₅ * (S.g ^ (3 / 5 : ℝ) + S.g ^ (1 / 10 : ℝ) * (2 * (lam * √S.g))) + B) *
              Real.exp (‖x‖ / 8) := by rw [add_mul]; exact add_le_add h1 h2
        _ = (B + l₅ * (1 + 2 * lam) * S.g ^ (3 / 5 : ℝ)) * Real.exp (‖x‖ / 8) := by
            rw [← e]; ring
        _ ≤ _ := by
            have h3 : l₅ * (1 + 2 * lam) ≤ 3 * lam ^ 2 := by
              have h4 : l₅ ≤ lam := by linarith only [hd3, h₂, h₄]
              refine (mul_le_mul h4 (show 1 + 2 * lam ≤ 3 * lam by linarith only [hlam1])
                (by positivity) (by positivity)).trans_eq (by ring)
            gcongr

/-! ### The events -/

/-- `δ ≤ Λ g^{1/2}`, §11.4. -/
lemma Residual.IsRegular.δ_le_log {S : Scales} {C ε : ℝ} (h : Residual.IsRegular S C ε)
    (hlog : 1 ≤ Real.log S.g⁻¹) (hA : 0 ≤ S.A) (hP : 0 ≤ S.P) (hC : 0 ≤ S.Cst) :
    S.δ ≤ S.A * S.Cst * (S.A * S.P + 2) ^ 2 * √S.P * Real.log S.g⁻¹ ^ 3 * √S.g := by
  have hN : (S.N : ℝ) ≤ (S.A * S.P + 2) * Real.log S.g⁻¹ := h.N_le.trans (by linarith only [hlog])
  calc S.δ = S.A * S.Cst * S.N ^ 2 * √(S.P * S.g) * Real.log S.g⁻¹ := rfl
    _ ≤ S.A * S.Cst * ((S.A * S.P + 2) * Real.log S.g⁻¹) ^ 2 * √(S.P * S.g) *
          Real.log S.g⁻¹ := by gcongr
    _ = _ := by rw [Real.sqrt_mul hP]; ring

/-- The length `r` is large, since `r₀ ≤ g^{1/10} r`. -/
lemma Residual.IsRegular.three_le {S : Scales} {C : ℝ} (h : Residual.IsRegular S C (1 / 1000))
    (hr : 0 < S.r) : 3 ≤ S.r := by
  have h1 := h.le_r₀
  have h2 : S.r₀ ≤ S.g ^ (1 / 10 : ℝ) * S.r :=
    Nat.floor_le (mul_nonneg (Real.rpow_nonneg h.g_pos.le _) hr.le)
  have h3 : S.g ^ (1 / 10 : ℝ) ≤ 1 :=
    Real.rpow_le_one h.g_pos.le (h.g_le.trans (by norm_num)) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_right h3 hr.le
  norm_num at h1
  linarith only [h1, h2, h4]

/-- The deterministic part of the proof: `L` and `k` for the number `Λ`. -/
lemma controlled_of_events {S : Scales} {ω : Plane → ℝ} {κ m k3 k4 k5 k : ℕ}
    {Cp C Cg B L3 L4 L5 L : ℝ} {b : Drift} (hreg : Residual.IsRegular S Cp (1 / 1000))
    (hP : 1 ≤ S.P) (hA : 100 ≤ S.A) (hCst : 1 ≤ S.Cst) (hC : 0 < C) (hCg : 0 < Cg) (hB : 1 ≤ B)
    (hL3 : 1 ≤ L3) (hL4 : 1 ≤ L4) (hL5 : 1 ≤ L5) (hk : k = k3 + k4 + k5 + 3)
    (hL : L = Cg * (B + 1) + L3 * (S.A * S.Cst * (S.A * S.P + 2) ^ 2 * √S.P) + L4 + L5 + 1)
    (h6 : 4 * L * Real.log S.g⁻¹ ^ k * S.g ^ (3 / 40 : ℝ) ≤ 1) (h7 : C * S.g ≤ 1)
    (b1 : S.CrudeBounds C b)
    (b3 : ∀ j : ℕ, S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ j → SeminormLE (S.leading ω b)
      ((1 / 2 : ℝ) ^ j) (Cg * (B * Real.log S.g⁻¹ + j) * √S.g * (1 / 2 : ℝ) ^ j))
    (hs : S.StepBounds ω κ m (S.lam k3 L3) (S.lam k4 L4) (S.lam k5 L5) b) :
    S.Controlled ω C (S.lam (2 * k) (3 * L ^ 2)) b := by
  have hg : 0 < S.g := hreg.g_pos
  have hg1 : S.g ≤ 1 := hreg.g_le.trans (by norm_num)
  have hl1 : 1 ≤ Real.log S.g⁻¹ := (by norm_num : (1 : ℝ) ≤ (1 / 1000)⁻¹).trans hreg.le_log
  have hδ0 := hreg.δ_le_log hl1 (by linarith only [hA]) (by linarith only [hP])
    (by linarith only [hCst])
  set l : ℝ := Real.log S.g⁻¹ with hl
  set Cδ : ℝ := S.A * S.Cst * (S.A * S.P + 2) ^ 2 * √S.P with hCδ
  have hA0 : 0 ≤ S.A := by linarith only [hA]
  have hS0 : 0 ≤ S.Cst := by linarith only [hCst]
  have hCδ0 : 0 ≤ Cδ := by positivity
  have hpow : ∀ i : ℕ, i ≤ k → l ^ i ≤ l ^ k := fun i hi => pow_le_pow_right₀ hl1 hi
  have hlam : ∀ (i : ℕ) (x : ℝ), S.lam i x = x * l ^ i := fun _ _ => rfl
  have hδ : S.lam k3 L3 * S.δ ≤ L3 * Cδ * l ^ k * √S.g := by
    have := hpow (k3 + 3) (by omega)
    calc S.lam k3 L3 * S.δ ≤ L3 * l ^ k3 * (Cδ * l ^ 3 * √S.g) := by rw [hlam]; gcongr
      _ = L3 * Cδ * l ^ (k3 + 3) * √S.g := by rw [pow_add]; ring
      _ ≤ _ := by gcongr
  have e : S.lam (2 * k) (3 * L ^ 2) = 3 * (L * l ^ k) ^ 2 := by
    rw [hlam, pow_mul', mul_pow]; ring
  have p2 : 0 ≤ Cg * (B + 1) * l := by positivity
  have p3 : 0 ≤ S.lam k3 L3 := by rw [hlam]; positivity
  have p4 : 0 ≤ S.lam k4 L4 := by rw [hlam]; positivity
  have p5 : 0 ≤ S.lam k5 L5 := by rw [hlam]; positivity
  rw [e]
  refine controlled_of_steps (l₂ := Cg * (B + 1) * l) hg hg1 hP hA hreg.le_N hC.le h7 p2 p4 p5
    (mul_nonneg p3 hreg.δ_pos.le) (hδ.trans ?_) ?_ b1 (fun j hj => ?_) hs
  · have i2 : Cg * (B + 1) * l ≤ Cg * (B + 1) * l ^ k := by
      have := hpow 1 (by omega)
      rw [pow_one] at this
      gcongr
    have i4 : S.lam k4 L4 ≤ L4 * l ^ k := by
      have := hpow k4 (by omega)
      rw [hlam]; gcongr
    have i5 : S.lam k5 L5 ≤ L5 * l ^ k := by
      have := hpow k5 (by omega)
      rw [hlam]; gcongr
    have i6 : L * l ^ k = Cg * (B + 1) * l ^ k + L3 * Cδ * l ^ k + L4 * l ^ k + L5 * l ^ k +
        l ^ k := by rw [hL]; ring
    have i7 : 1 ≤ l ^ k := one_le_pow₀ hl1
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    linarith only [i2, i4, i5, i6, i7]
  · calc _ = 4 * L * l ^ k * S.g ^ (3 / 40 : ℝ) := by ring
      _ ≤ 1 := h6
  · refine (b3 j hj).mono ?_
    have hjl : (j : ℝ) ≤ l := by
      have h9 := Real.log_le_log (by positivity) hj
      rw [Real.log_rpow hg, Real.log_pow, one_div 2, Real.log_inv] at h9
      have h10 : l = -Real.log S.g := by rw [hl, Real.log_inv]
      have h11 := Real.log_two_gt_d9
      have h12 : (0 : ℝ) ≤ j := j.cast_nonneg
      linarith only [h9, h10, h12, mul_le_mul_of_nonneg_left h11.le h12]
    have : Cg * (B * l + j) ≤ Cg * (B + 1) * l := by
      rw [mul_assoc]; gcongr; linarith only [hjl]
    gcongr

/-- The sum of the probabilities of Step 1, §11.5. -/
lemma prob_sum_le {g P C c B : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hP : 1 ≤ P) (hC : 0 < C) (hc : 0 < c)
    (hl : 1 ≤ Real.log g⁻¹) (hB : 4 * P ≤ c * B ^ 2) (h8 : 2 * (C + 3) * g ^ (1 / 2 : ℝ) ≤ 1) :
    g ^ (4 * P) + (g ^ (7 / 2 * P) + (C * Real.exp (-(c * (B * Real.log g⁻¹) ^ 2)) +
      g ^ (4 * P))) ≤ g ^ (3 * P) / 2 := by
  have hexp : Real.exp (-(c * (B * Real.log g⁻¹) ^ 2)) ≤ g ^ (4 * P) := by
    rw [Real.rpow_def_of_pos hg]
    refine Real.exp_le_exp.2 ?_
    have h10 : Real.log g = -Real.log g⁻¹ := by rw [Real.log_inv, neg_neg]
    have h13 : Real.log g⁻¹ ≤ Real.log g⁻¹ ^ 2 := le_self_pow₀ hl two_ne_zero
    rw [h10, mul_pow]
    have : 4 * P * Real.log g⁻¹ ≤ c * B ^ 2 * Real.log g⁻¹ ^ 2 := by gcongr
    linarith only [this, hB, h13]
  have hhalf : ∀ q : ℝ, 7 / 2 * P ≤ q → g ^ q ≤ g ^ (3 * P) * g ^ (1 / 2 : ℝ) := fun q hq => by
    rw [← Real.rpow_add hg]
    exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hq, hP])
  have q1 := hhalf (4 * P) (by linarith only [hP])
  have q2 := hhalf (7 / 2 * P) le_rfl
  have q3 : C * Real.exp (-(c * (B * Real.log g⁻¹) ^ 2)) ≤ C * (g ^ (3 * P) * g ^ (1 / 2 : ℝ)) := by
    gcongr; exact hexp.trans q1
  have q4 : (C + 3) * (g ^ (3 * P) * g ^ (1 / 2 : ℝ)) ≤ g ^ (3 * P) / 2 := by
    calc _ = g ^ (3 * P) / 2 * (2 * (C + 3) * g ^ (1 / 2 : ℝ)) := by ring
      _ ≤ g ^ (3 * P) / 2 * 1 := by gcongr
      _ = _ := mul_one _
  linarith only [q1, q2, q3, q4]

/-- Lemma 11.10, §11.5, from the steps and Lemma 11.9 with `T = B log g⁻¹`. -/
theorem Residual.AllScales.proof_of (hsp : Residual.SmallPower.Stmt) (hpar : Residual.Params.Stmt)
    (hG : Residual.Gauss.Stmt) (h1 : Residual.Crude.Stmt) (h2 : Residual.FewBad.Stmt)
    (h3 : Residual.Subdivide.Stmt) (h4 : Residual.Smallest.Stmt) (h5 : Residual.Large.Stmt) :
    Residual.AllScales.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨Cp, hCp, hpar⟩ := hpar μ Q hμ
  obtain ⟨Cg, c, Ag, hCg, hc, hG⟩ := hG ω hω μ Q hμ
  obtain ⟨C, hC, h1⟩ := h1 μ Q hμ
  obtain ⟨A2, h2⟩ := h2 μ Q hμ
  obtain ⟨k3, A3, h3⟩ := h3 μ Q hμ C hC
  obtain ⟨k4, A4, h4⟩ := h4 μ Q hμ C hC
  obtain ⟨k5, A5, h5⟩ := h5 ω hω μ Q hμ C hC
  obtain ⟨k, hk⟩ : ∃ k, k = k3 + k4 + k5 + 3 := ⟨_, rfl⟩
  refine ⟨2 * k, C, max 100 (max Ag (max A2 (max A3 (max A4 A5)))), hC, fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  obtain ⟨hA, hAg, hA2, hA3, hA4, hA5⟩ := hA
  obtain ⟨P0, hpar⟩ := hpar A (1 / 1000) hA (by norm_num)
  obtain ⟨Pg, hG⟩ := hG A hAg
  obtain ⟨P1, h1⟩ := h1 A hA
  obtain ⟨P2, h2⟩ := h2 A hA2
  obtain ⟨P3, h3⟩ := h3 A hA3
  obtain ⟨P4, h4⟩ := h4 A hA4
  obtain ⟨P5, h5⟩ := h5 A hA5
  refine ⟨max 1 (max P0 (max Pg (max P1 (max P2 (max P3 (max P4 P5)))))), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨hP, hP0, hPg, hP1, hP2, hP3, hP4, hP5⟩ := hP
  obtain ⟨L0, e0, hL0, he0, hpar⟩ := hpar Cst P hCst hP0
  obtain ⟨Lg, eg, hLg, heg, hG⟩ := hG Cst P hCst hPg
  obtain ⟨L1, e1, hL1, he1, h1⟩ := h1 Cst P hCst hP1
  obtain ⟨L2, e2, hL2, he2, h2⟩ := h2 Cst P hCst hP2
  obtain ⟨L3, e3, hL3, he3, h3⟩ := h3 Cst P hCst hP3
  obtain ⟨L4, e4, hL4, he4, h4⟩ := h4 Cst P hCst hP4
  obtain ⟨L5, e5, hL5, he5, h5⟩ := h5 Cst P hCst hP5
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ 4 * P ≤ c * B ^ 2 := by
    have h12 : 0 ≤ 4 * P / c := by positivity
    refine ⟨1 + 4 * P / c, le_add_of_nonneg_right h12, ?_⟩
    calc 4 * P = c * (4 * P / c) := by field_simp
      _ ≤ c * (1 + 4 * P / c) ^ 2 := by
          gcongr
          exact (le_add_of_nonneg_left zero_le_one).trans
            (le_self_pow₀ (le_add_of_nonneg_right h12) two_ne_zero)
  obtain ⟨L, hL⟩ : ∃ L : ℝ,
      L = Cg * (B + 1) + L3 * (A * Cst * (A * P + 2) ^ 2 * √P) + L4 + L5 + 1 := ⟨_, rfl⟩
  have hL1' : 1 ≤ L := by
    have : 0 ≤ Cg * (B + 1) + L3 * (A * Cst * (A * P + 2) ^ 2 * √P) + L4 + L5 := by positivity
    linarith only [this, hL]
  obtain ⟨e6, he6, h6⟩ := hsp Q (3 / 40) (4 * L) k hμ.nondegenerate (by norm_num)
  obtain ⟨e7, he7, h7⟩ := hsp Q 1 C 0 hμ.nondegenerate one_pos
  obtain ⟨e8, he8, h8⟩ := hsp Q (1 / 2) (2 * (Cg + 3)) 0 hμ.nondegenerate (by norm_num)
  refine ⟨3 * L ^ 2, min e0 (min eg (min e1 (min e2 (min e3 (min e4 (min e5 (min e6
    (min e7 e8)))))))), by linarith only [one_le_pow₀ hL1' (n := 2)], by positivity, ?_⟩
  intro η hη R hR hInd r hr
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨n0, ng, n1, n2, n3, n4, n5, n6, n7, n8⟩ := hη
  have hreg := hpar η ⟨hη0, n0⟩ R hR hInd r hr
  have hG := hG η ⟨hη0, ng⟩ R hR hInd r hr
  have h1 := h1 η ⟨hη0, n1⟩ R hR hInd r hr
  have h2 := h2 η ⟨hη0, n2⟩ R hR hInd r hr
  have h3 := h3 η ⟨hη0, n3⟩ R hR hInd r hr
  have h4 := h4 η ⟨hη0, n4⟩ R hR hInd r hr
  have h5 := h5 η ⟨hη0, n5⟩ R hR hInd r hr
  have h6 := (h6 η ⟨hη0, n6⟩ r).2.2
  have h7 := (h7 η ⟨hη0, n7⟩ r).2.2
  have h8 := (h8 η ⟨hη0, n8⟩ r).2.2
  rw [pow_zero, mul_one] at h7 h8
  rw [Real.rpow_one] at h7
  obtain ⟨S, hS⟩ : ∃ S : Scales, S = ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩ := ⟨_, rfl⟩
  have eg : coupling η Q r = S.g := by rw [hS]; rfl
  have eA : A = S.A := by rw [hS]
  have eP : P = S.P := by rw [hS]
  have eC : Cst = S.Cst := by rw [hS]
  have er : r = S.r := by rw [hS]
  rw [eg] at h6 h7 h8
  simp only [← hS] at hreg hG h1 h2 h3 h4 h5 ⊢
  rw [eA, eP, eC] at hL
  have hP' : 1 ≤ S.P := eP ▸ hP
  rw [eA] at hA
  rw [eC] at hCst
  have hr0 : 0 < S.r := er ▸ (Real.rpow_pos_of_pos hη0 _).trans_le (hR.trans hr.1)
  clear hS eA eP eC er eg
  have hg : 0 < S.g := hreg.g_pos
  have hg1 : S.g ≤ 1 := hreg.g_le.trans (by norm_num)
  have hl1 : 1 ≤ Real.log S.g⁻¹ := (by norm_num : (1 : ℝ) ≤ (1 / 1000)⁻¹).trans hreg.le_log
  have hN1 : (1 : ℝ) ≤ S.N := by exact_mod_cast hreg.odd_N.pos
  have hM : 1 ≤ S.M := one_le_mul_of_one_le_of_one_le
    ((by norm_num : (1 : ℝ) ≤ 100).trans hA) (one_le_pow₀ hN1)
  obtain ⟨κ, m, hκm⟩ := Scales.exists_isDyadic hM hg hg1 (by linarith only [hP'])
    ((by norm_num : (1 : ℝ) ≤ 3).trans (hreg.three_le hr0))
  have hsub : {b : Drift | ¬S.Controlled ω C (S.lam (2 * k) (3 * L ^ 2)) b} ⊆
      {b | ¬S.CrudeBounds C b} ∪ ({b | ¬S.FewBad κ m b} ∪
        {b | ¬∀ j : ℕ, S.g ^ (1 / 40 : ℝ) ≤ (1 / 2 : ℝ) ^ j → SeminormLE (S.leading ω b)
          ((1 / 2 : ℝ) ^ j)
          (Cg * (B * Real.log S.g⁻¹ + j) * √S.g * (1 / 2 : ℝ) ^ j)}) := by
    intro b hb
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨b1, b2, b3⟩ := hnot
    exact hb (controlled_of_events hreg hP' hA hCst hC hCg hB1 hL3 hL4 hL5 hk hL h6 h7 b1 b3
      ⟨fun a ha hS => h3 κ m b a hκm ha b1 b2 hS, fun a ha hS => h4 κ m b a hκm ha b1 hS,
        fun a ha hS => h5 κ m b a hκm ha b1 b2 hS⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1
    ((measure_union_le _ _).trans (add_le_add (h2 κ m hκm)
      (hG _ (one_le_mul_of_one_le_of_one_le hB1 hl1))))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (prob_sum_le hg hg1 hP hCg hc hl1 hB h8)

end PlanarDrift
