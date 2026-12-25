module

public import PlanarDrift.Statements.Bg.Lattice
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Proof of `Bg.LatticeSum.Stmt` (node `b.s7.latticesums`; §7.5, §7.6).

The sum over `ℤ²` is reduced to a sum over the square shells `max |x_i| = n`, which have at most
`8n + 1` points and lie at distance at least `n` from the origin. -/

public section

namespace PlanarDrift

namespace LatticeBg

/-- The index of the square shell of `ℤ²` which contains `x`. -/
private def shellIndex (x : Fin 2 → ℤ) : ℕ := max (x 0).natAbs (x 1).natAbs

/-- The square of `ℤ²` with the half side `n`. -/
private def square (n : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

private lemma mem_square {n : ℕ} {x : Fin 2 → ℤ} : x ∈ square n ↔ shellIndex x ≤ n := by
  simp only [square, Fintype.mem_piFinset, Finset.mem_Icc, Fin.forall_fin_two, shellIndex]
  omega

private lemma card_square (n : ℕ) : (square n).card = (2 * n + 1) ^ 2 := by
  have h : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]; omega
  simp [square, h]

private lemma card_shell_le (s : Finset (Fin 2 → ℤ)) (n : ℕ) :
    (s.filter fun x => shellIndex x = n).card ≤ 8 * n + 1 := by
  cases n with
  | zero =>
    refine (Finset.card_le_card (t := square 0) fun x hx => ?_).trans (by rw [card_square]; simp)
    exact mem_square.2 (Finset.mem_filter.1 hx).2.le
  | succ m =>
    have hsub : square m ⊆ square (m + 1) := fun x hx =>
      mem_square.2 ((mem_square.1 hx).trans (Nat.le_succ m))
    have h1 : (s.filter fun x => shellIndex x = m + 1) ⊆ square (m + 1) \ square m := by
      intro x hx
      have h := (Finset.mem_filter.1 hx).2
      rw [Finset.mem_sdiff, mem_square, mem_square]
      omega
    refine (Finset.card_le_card h1).trans ?_
    rw [Finset.card_sdiff_of_subset hsub, card_square, card_square]
    have h2 : (2 * (m + 1) + 1) ^ 2 = (2 * m + 1) ^ 2 + (8 * m + 8) := by ring
    omega

/-- A sum over `ℤ²` of a function bounded on the square shells by `g`. -/
private lemma sum_le_shells {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) {F : (Fin 2 → ℤ) → ℝ}
    (hF : ∀ x, F x ≤ g (shellIndex x)) (hs : Summable fun n : ℕ => (8 * (n : ℝ) + 1) * g n)
    (s : Finset (Fin 2 → ℤ)) : ∑ x ∈ s, F x ≤ ∑' n : ℕ, (8 * (n : ℝ) + 1) * g n := by
  have h0 : ∀ n : ℕ, 0 ≤ (8 * (n : ℝ) + 1) * g n := fun n => mul_nonneg (by positivity) (hg n)
  calc ∑ x ∈ s, F x ≤ ∑ x ∈ s, g (shellIndex x) := Finset.sum_le_sum fun x _ => hF x
    _ = ∑ n ∈ s.image shellIndex, (s.filter fun x => shellIndex x = n).card • g n :=
        Finset.sum_comp g shellIndex
    _ ≤ ∑ n ∈ s.image shellIndex, (8 * (n : ℝ) + 1) * g n := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hg n)
        exact_mod_cast card_shell_le s n
    _ ≤ ∑' n : ℕ, (8 * (n : ℝ) + 1) * g n := hs.sum_le_tsum _ fun n _ => h0 n

private lemma shellIndex_le_norm (x : Fin 2 → ℤ) : (shellIndex x : ℝ) ≤ ‖latticePoint x‖ := by
  have h : ∀ i, ((x i).natAbs : ℝ) ≤ ‖latticePoint x‖ := by
    intro i
    have hi := PiLp.norm_apply_le (latticePoint x) i
    rw [Nat.cast_natAbs, Int.cast_abs]
    simpa [latticePoint, Real.norm_eq_abs] using hi
  rw [shellIndex, Nat.cast_max]
  exact max_le (h 0) (h 1)

private lemma weight_nonneg (a : ℕ) (κ K : ℝ) (x : Fin 2 → ℤ) : 0 ≤ Bg.weight a κ K x := by
  unfold Bg.weight
  positivity

private lemma weight_le_shell {κ K : ℝ} (hκ : 0 ≤ κ) (hK : 0 ≤ K) (a : ℕ) (x : Fin 2 → ℤ) :
    Bg.weight a κ K x ≤ Real.exp (-(κ / K)) ^ shellIndex x / (1 + (shellIndex x : ℝ)) ^ a := by
  have h := shellIndex_le_norm x
  rw [← Real.exp_nat_mul]
  unfold Bg.weight
  gcongr
  have e : (shellIndex x : ℝ) * -(κ / K) = -(κ * (shellIndex x : ℝ) / K) := by ring
  rw [e, neg_le_neg_iff]
  gcongr

/-- A bound of the sum of the weight by a bound of the sum over the shells. -/
private lemma weight_of_shells {κ K B : ℝ} (hκ : 0 ≤ κ) (hK : 0 ≤ K) (a : ℕ) {h : ℕ → ℝ} {t : ℝ}
    (ht : HasSum h t) (htB : 8 * t ≤ B)
    (hle : ∀ n : ℕ, (8 * (n : ℝ) + 1) * (Real.exp (-(κ / K)) ^ n / (1 + (n : ℝ)) ^ a) ≤ 8 * h n) :
    Summable (Bg.weight a κ K) ∧ ∑' x, Bg.weight a κ K x ≤ B := by
  set g : ℕ → ℝ := fun n => Real.exp (-(κ / K)) ^ n / (1 + (n : ℝ)) ^ a with hgdef
  have hg : ∀ n, 0 ≤ g n := fun n => by positivity
  have h8 : HasSum (fun n => 8 * h n) (8 * t) := ht.mul_left 8
  have hs : Summable fun n : ℕ => (8 * (n : ℝ) + 1) * g n :=
    h8.summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hg n)) hle
  have hb : ∀ s : Finset (Fin 2 → ℤ), ∑ x ∈ s, Bg.weight a κ K x ≤ B := fun s =>
    (sum_le_shells hg (weight_le_shell hκ hK a) hs s).trans
      (((hs.tsum_le_tsum hle h8.summable).trans_eq h8.tsum_eq).trans htB)
  exact ⟨summable_of_sum_le (weight_nonneg a κ K) hb,
    Real.tsum_le_of_sum_le (weight_nonneg a κ K) hb⟩

/-- `1/(1-e^{-κ/K}) ≤ (1 + 1/κ) K`. -/
private lemma inv_one_sub_exp_le {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    1 / (1 - Real.exp (-(κ / K))) ≤ (1 + 1 / κ) * K := by
  have hK0 : 0 < K := by linarith
  set t := κ / K with htdef
  have ht : 0 < t := by positivity
  have h1 : Real.exp (-t) ≤ 1 / (t + 1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (Real.add_one_le_exp t)
  have h2 : t / (t + 1) ≤ 1 - Real.exp (-t) := by
    have : t / (t + 1) = 1 - 1 / (t + 1) := by field_simp; ring
    linarith
  calc 1 / (1 - Real.exp (-t)) ≤ 1 / (t / (t + 1)) :=
        one_div_le_one_div_of_le (by positivity) h2
    _ = 1 + K / κ := by rw [htdef]; field_simp
    _ ≤ (1 + 1 / κ) * K := by
        have e : (1 + 1 / κ) * K = K + K / κ := by ring
        rw [e]; linarith

end LatticeBg

open LatticeBg in
/-- `b.s7.latticesums`: sums of one weight. -/
theorem Bg.LatticeSum.proof : Bg.LatticeSum.Stmt := by
  intro κ hκ
  set D : ℝ := 1 + 1 / κ with hD
  have hD1 : 1 ≤ D := by
    have : 0 ≤ 1 / κ := by positivity
    linarith
  set Z : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun n => by positivity
  have hZs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using h
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlD : 0 ≤ Real.log D := Real.log_nonneg hD1
  set C : ℝ := 8 * D ^ 2 + (8 * (1 + Real.log D) / Real.log 2 + 8) + 8 * Z with hC
  have hC2 : 0 ≤ 8 * (1 + Real.log D) / Real.log 2 := by positivity
  refine ⟨C, fun K a hK => ?_⟩
  have hK0 : 0 < K := by linarith
  set r : ℝ := Real.exp (-(κ / K)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have h1r : 0 < 1 - r := by linarith
  have hinv : 1 / (1 - r) ≤ D * K := inv_one_sub_exp_le hκ hK
  match a with
  | 0 =>
    have hsum : HasSum (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) (1 / (1 - r) ^ 2) := by
      have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hrn
      simpa [Nat.choose_one_right] using h
    refine weight_of_shells hκ.le hK0.le 0 hsum ?_ fun n => ?_
    · have h2 : 1 / (1 - r) ^ 2 ≤ (D * K) ^ 2 := by
        rw [← one_div_pow]
        exact pow_le_pow_left₀ (by positivity) hinv 2
      calc 8 * (1 / (1 - r) ^ 2) ≤ (8 * D ^ 2) * K ^ 2 := by
            rw [mul_assoc, ← mul_pow]; linarith
        _ ≤ C * K ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
    · have h0 : (0 : ℝ) ≤ r ^ n := by positivity
      rw [pow_zero, div_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) h0
  | 1 =>
    have hsum : HasSum (fun n : ℕ => r ^ n) (1 / (1 - r)) := by
      rw [one_div]
      exact hasSum_geometric_of_norm_lt_one hrn
    refine weight_of_shells hκ.le hK0.le 1 hsum ?_ fun n => ?_
    · have h8 : 8 * D ≤ C := by
        have : D ≤ D ^ 2 := le_self_pow₀ hD1 two_ne_zero
        linarith
      calc 8 * (1 / (1 - r)) ≤ (8 * D) * K := by rw [mul_assoc]; linarith
        _ ≤ C * K := mul_le_mul_of_nonneg_right h8 hK0.le
    · have h0 : (0 : ℝ) ≤ r ^ n := by positivity
      have hn : (0 : ℝ) < 1 + n := by positivity
      rw [pow_one, mul_div_assoc', div_le_iff₀ hn]
      nlinarith
  | 2 =>
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := r) (by rwa [abs_of_pos hr0])
    have hsle : ∀ n : ℕ, r ^ n / ((n : ℝ) + 1) ≤
        (if n = 0 then 1 else 0) + (if n = 0 then 0 else r ^ n / (n : ℝ)) := by
      intro n
      by_cases hn : n = 0
      · simp [hn]
      · have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        simp only [hn, ite_false, zero_add]
        gcongr
        linarith
    have htail : HasSum (fun n : ℕ => if n = 0 then 0 else r ^ n / (n : ℝ))
        (-Real.log (1 - r)) := by
      refine (hasSum_nat_add_iff' 1).1 ?_
      simpa using hlog
    have hmaj := (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).add htail
    have hsum : Summable fun n : ℕ => r ^ n / ((n : ℝ) + 1) :=
      hmaj.summable.of_nonneg_of_le (fun n => by positivity) hsle
    have hbound : ∑' n : ℕ, r ^ n / ((n : ℝ) + 1) ≤ 1 + -Real.log (1 - r) :=
      (hsum.tsum_le_tsum hsle hmaj.summable).trans_eq hmaj.tsum_eq
    have hlr : -Real.log (1 - r) ≤ Real.log D + Real.log K := by
      rw [← Real.log_inv, ← one_div, ← Real.log_mul (by positivity) hK0.ne']
      exact Real.log_le_log (by positivity) hinv
    refine weight_of_shells hκ.le hK0.le 2 hsum.hasSum ?_ fun n => ?_
    · have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
      have hl2K : Real.log (2 * K) = Real.log 2 + Real.log K :=
        Real.log_mul two_ne_zero hK0.ne'
      have h1 : 8 * (1 + Real.log D) ≤
          8 * (1 + Real.log D) / Real.log 2 * Real.log (2 * K) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 8 * Real.log K ≤ 8 * Real.log (2 * K) := by linarith
      calc 8 * ∑' n : ℕ, r ^ n / ((n : ℝ) + 1)
          ≤ (8 * (1 + Real.log D) / Real.log 2 + 8) * Real.log (2 * K) := by
            rw [add_mul]; linarith
        _ ≤ C * Real.log (2 * K) := by
            refine mul_le_mul_of_nonneg_right ?_ (by rw [hl2K]; positivity)
            have : 0 ≤ 8 * D ^ 2 := by positivity
            linarith
    · have h0 : (0 : ℝ) ≤ r ^ n := by positivity
      have hn : (0 : ℝ) < 1 + n := by positivity
      have e : 8 * (r ^ n / ((n : ℝ) + 1)) = (8 * (n : ℝ) + 8) * (r ^ n / (1 + (n : ℝ)) ^ 2) := by
        rw [add_comm (n : ℝ) 1]; field_simp; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  | m + 3 =>
    refine weight_of_shells hκ.le hK0.le (m + 3) hZs.hasSum ?_ fun n => ?_
    · change 8 * Z ≤ C * 1
      have : 0 ≤ 8 * D ^ 2 := by positivity
      linarith
    · have hn : (1 : ℝ) ≤ 1 + n := le_add_of_nonneg_right n.cast_nonneg
      have hrn1 : r ^ n ≤ 1 := pow_le_one₀ hr0.le hr1.le
      have h3 : (1 + (n : ℝ)) ^ 3 ≤ (1 + (n : ℝ)) ^ (m + 3) :=
        pow_le_pow_right₀ hn (by omega)
      have e : 8 * (1 / ((n : ℝ) + 1) ^ 2) = (8 * (n : ℝ) + 8) * (1 / (1 + (n : ℝ)) ^ 3) := by
        rw [add_comm (n : ℝ) 1]; field_simp; ring
      rw [e]
      gcongr
      norm_num

/-- The weights `e^{-κ|z|}` are summable over `ℤ²`. -/
theorem LatticeBg.summable_exp {κ : ℝ} (hκ : 0 < κ) :
    Summable fun z : Fin 2 → ℤ => Real.exp (-(κ * ‖latticePoint z‖)) := by
  obtain ⟨C, hC⟩ := Bg.LatticeSum.proof κ hκ
  refine (hC 1 0 le_rfl).1.congr fun z => ?_
  rw [Bg.weight, pow_zero, div_one, div_one]

end PlanarDrift
