module

public import PlanarDrift.Proofs.Flow.AssemblyTwoLengths
public import PlanarDrift.Proofs.Flow.Series.Core

/-! The class `Λ` of Section 7 (`logs`, §7.2) and the parameters of `IsRange` for the proofs of
`Statements/Flow/Series.lean`: the series converges for small `g`, since `Λ ε K ≤ g^{1/8}`. -/

public section

open MeasureTheory Set Filter Topology

namespace PlanarDrift.FlowSeries

section logs

variable {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) 1)
include hg

theorem one_le_base : 1 ≤ 1 + Real.log g⁻¹ := by
  have := Real.log_nonneg ((one_le_inv₀ hg.1).2 hg.2.le)
  linarith

theorem logs_nn (a : ℕ) : 0 ≤ logs a g := logs_nonneg hg.1 hg.2.le

theorem logs_mono {a b : ℕ} (h : a ≤ b) : logs a g ≤ logs b g := by
  have h1 := one_le_base hg
  have h2 : (a : ℝ) ≤ b := by exact_mod_cast h
  unfold logs
  gcongr

theorem natCast_le_logs (n : ℕ) : (n : ℝ) ≤ logs n g :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_base hg))

theorem le_logs_ceil (c : ℝ) : c ≤ logs ⌈c⌉₊ g := (Nat.le_ceil c).trans (natCast_le_logs hg _)

theorem logs_add_le (a b : ℕ) : logs a g + logs b g ≤ logs (a + b) g := by
  have h1 := one_le_base hg
  have h2 : (1 + Real.log g⁻¹) ^ a ≤ (1 + Real.log g⁻¹) ^ (a + b) :=
    pow_le_pow_right₀ h1 (by omega)
  have h3 : (1 + Real.log g⁻¹) ^ b ≤ (1 + Real.log g⁻¹) ^ (a + b) :=
    pow_le_pow_right₀ h1 (by omega)
  unfold logs
  push_cast
  rw [add_mul]
  gcongr

theorem logs_mul_le (a b : ℕ) : logs a g * logs b g ≤ logs (a * b + a + b) g := by
  have h1 := one_le_base hg
  have h2 : (1 + Real.log g⁻¹) ^ (a + b) ≤ (1 + Real.log g⁻¹) ^ (a * b + a + b) :=
    pow_le_pow_right₀ h1 (by omega)
  have h0 : 0 ≤ (1 + Real.log g⁻¹) ^ (a + b) := by positivity
  unfold logs
  push_cast
  calc _ = (a * b : ℝ) * (1 + Real.log g⁻¹) ^ (a + b) := by ring
    _ ≤ (a * b + a + b : ℝ) * (1 + Real.log g⁻¹) ^ (a * b + a + b) := by
      gcongr
      have : (0 : ℝ) ≤ a := by positivity
      have : (0 : ℝ) ≤ b := by positivity
      linarith

/-- The product of two quantities of the class `Λ`. -/
theorem mul_le_logs {x y : ℝ} {a b : ℕ} (hx : x ≤ logs a g) (hy0 : 0 ≤ y) (hy : y ≤ logs b g) :
    x * y ≤ logs (a * b + a + b) g :=
  (mul_le_mul hx hy hy0 (logs_nn hg a)).trans (logs_mul_le hg a b)

omit hg in
/-- A power of a quantity of the class `Λ`. -/
theorem exists_pow_le_logs (a n : ℕ) : ∃ c : ℕ, ∀ g ∈ Ioo (0 : ℝ) 1, logs a g ^ n ≤ logs c g := by
  induction n with
  | zero => exact ⟨1, fun g hg => by simpa using natCast_le_logs hg 1⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * a + c + a, fun g hg => ?_⟩
    rw [pow_succ]
    exact mul_le_logs hg (hc g hg) (logs_nn hg a) le_rfl

end logs

section range

variable {L : ℕ} {g σ K A : ℝ} {ℓ : ℕ}

theorem range_double (h : IsRange L g σ K ℓ A) : IsRange (L + L) g σ K ℓ (2 * A) :=
  { h with
    side_le := h.side_le.trans (logs_mono h.g_mem (by omega))
    size_nonneg := by linarith [h.size_nonneg]
    size_le := by
      have h1 := h.size_le
      have h2 := mul_le_mul_of_nonneg_right (logs_add_le h.g_mem L L)
        (Real.rpow_nonneg h.g_mem.1.le (49 / 100))
      linarith }

theorem one_le_length (h : IsRange L g σ K ℓ A) : 1 ≤ K + ℓ := by
  have : (0 : ℝ) ≤ ℓ := by positivity
  linarith [h.length_mem.1]

/-- `K + ℓ ≤ Λ K`. -/
theorem length_add_le (h : IsRange L g σ K ℓ A) : K + ℓ ≤ logs (1 + L) g * K := by
  have h1 := h.length_mem.1
  have h2 := natCast_le_logs h.g_mem 1
  have h3 := logs_add_le h.g_mem 1 L
  have h4 := h.side_le
  have h5 : (0 : ℝ) ≤ ℓ := by positivity
  push_cast at h2
  nlinarith

theorem gamma_mem (h : IsRange L g σ K ℓ A) : 1 - (K ^ 2)⁻¹ ∈ Icc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ h.length_mem.1
  have h2 := inv_le_one_of_one_le₀ h1
  have h3 : 0 ≤ (K ^ 2)⁻¹ := by positivity
  constructor <;> linarith

/-- `Λ ε K ≤ g^{1/8}`, for any power of logarithms. -/
theorem exists_small_range (L N : ℕ) (B : ℝ) : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ),
    g ≤ g₀ → IsRange L g σ K ℓ A → B * logs N g * A * (K + ℓ) ≤ g ^ (1 / 8 : ℝ) := by
  set c := N * L + N + L
  set c' := c * (1 + L) + c + (1 + L)
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_const_logs_mul_rpow_le (|B| * 3) c' (p := 47 / 300) (q := 1 / 8) (by norm_num))
  have hδ : 0 < δ := hδ
  refine ⟨δ / 2, by positivity, fun g σ K A ℓ hg hr => ?_⟩
  have hg1 := hr.g_mem
  refine le_trans ?_ (h ⟨hg1.1, by linarith⟩)
  have hA := hr.size_nonneg
  have hK : 0 ≤ K := by linarith [hr.length_mem.1]
  have hM := one_le_length hr
  have hN := logs_nn hg1 N
  have hL := logs_nn hg1 L
  have hL' := logs_nn hg1 (1 + L)
  have hp : 0 ≤ g ^ (49 / 100 : ℝ) := Real.rpow_nonneg hg1.1.le _
  have e : g ^ (49 / 100 : ℝ) * g ^ (-(1 / 3) : ℝ) = g ^ (47 / 300 : ℝ) := by
    rw [← Real.rpow_add hg1.1]; norm_num
  have hl : logs N g * logs L g * logs (1 + L) g ≤ logs c' g :=
    mul_le_logs hg1 (logs_mul_le hg1 N L) hL' le_rfl
  have hp' : 0 ≤ g ^ (47 / 300 : ℝ) := Real.rpow_nonneg hg1.1.le _
  calc B * logs N g * A * (K + ℓ)
      ≤ |B| * logs N g * (logs L g * g ^ (49 / 100 : ℝ)) *
        (logs (1 + L) g * (3 * g ^ (-(1 / 3) : ℝ))) := by
        have h1 := hr.size_le
        have h2 := (length_add_le hr).trans (mul_le_mul_of_nonneg_left hr.length_mem.2 hL')
        gcongr
        exact le_abs_self B
    _ = |B| * 3 * (logs N g * logs L g * logs (1 + L) g * g ^ (47 / 300 : ℝ)) := by
        rw [← e]; ring
    _ ≤ _ := by gcongr

/-- The data of the series for a bond with a constant of the class `Λ`. -/
theorem exists_small (L N : ℕ) {C₀ : ℝ} (hC : ConvConst C₀) : ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ (g σ K A : ℝ) (ℓ : ℕ) (R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ)
      (D : (Fin 2 → ℤ) → LocalSpace ℓ →L[ℝ] SourceSpace),
      g ≤ g₀ → IsRange L g σ K ℓ A → IsBond (logs N g) (1 / 10) (K + ℓ) R →
      (∀ z, ‖D z‖ ≤ A ∧ D z (LocalSpace.one ℓ) = 0) →
      Small (1 - (K ^ 2)⁻¹) (logs N g) A (K + ℓ) C₀ R D ∧
        logs N g * A * (C₀ * (K + ℓ)) ≤ g ^ (1 / 8 : ℝ) := by
  obtain ⟨g₀, hg₀, h⟩ := exists_small_range L N C₀
  refine ⟨min g₀ ((1 / 2) ^ (8 : ℕ)), by positivity, fun g σ K A ℓ R D hg hr hR hD => ?_⟩
  have h1 := h g σ K A ℓ (hg.trans (min_le_left _ _)) hr
  have h2 : g ^ (1 / 8 : ℝ) ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow hr.g_mem.1.le (hg.trans (min_le_right _ _)) (by norm_num)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : logs N g * A * (C₀ * (K + ℓ)) ≤ g ^ (1 / 8 : ℝ) := by
    calc _ = C₀ * logs N g * A * (K + ℓ) := by ring
      _ ≤ _ := h1
  exact ⟨⟨hR, hD, (gamma_mem hr).1, (gamma_mem hr).2, logs_nn hr.g_mem N, hr.size_nonneg,
    one_le_length hr, hC, h3.trans h2⟩, h3⟩

end range

/-! ### The series over the chains and the pairs of chains -/

/-- The numbers `Λ ε K` of the sums over chains are small. -/
theorem exists_small_chain (L N C : ℕ) : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (g σ K A : ℝ) (ℓ : ℕ),
    g ≤ g₀ → IsRange L g σ K ℓ A → 2 * A * logs N g * (C * (ℓ : ℝ) ^ C * K) ≤ 1 / 2 := by
  obtain ⟨c, hc⟩ := exists_pow_le_logs L C
  set c₁ := C * c + C + c
  obtain ⟨g₀, hg₀, h⟩ := exists_small_range L (N * c₁ + N + c₁) 2
  refine ⟨min g₀ ((1 / 2) ^ 8), by positivity, fun g σ K A ℓ hg hr => ?_⟩
  have hg1 := hr.g_mem
  have hA := hr.size_nonneg
  have hK : 0 ≤ K := by linarith [hr.length_mem.1]
  have h1 : C * (ℓ : ℝ) ^ C ≤ logs c₁ g := mul_le_logs hg1 (natCast_le_logs hg1 C) (by positivity)
    ((pow_le_pow_left₀ (by positivity) hr.side_le C).trans (hc g hg1))
  have h2 : logs N g * (C * (ℓ : ℝ) ^ C) ≤ logs (N * c₁ + N + c₁) g :=
    mul_le_logs hg1 le_rfl (by positivity) h1
  have h3 := logs_nn hg1 (N * c₁ + N + c₁)
  calc _ = 2 * (logs N g * (C * (ℓ : ℝ) ^ C)) * A * K := by ring
    _ ≤ 2 * logs (N * c₁ + N + c₁) g * A * (K + ℓ) := by
        gcongr
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    _ ≤ g ^ (1 / 8 : ℝ) := h g σ K A ℓ (hg.trans (min_le_left _ _)) hr
    _ ≤ ((1 / 2) ^ 8 : ℝ) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow hg1.1.le (hg.trans (min_le_right _ _)) (by norm_num)
    _ = 1 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num

/-- The sum of the terms with at least 40 corrections in a series over the pairs of chains. -/
theorem abs_tail_le {q S : ℝ} {f : ℕ × ℕ → ℝ} {t : Finset (ℕ × ℕ)}
    (ht : ∀ p ∉ t, 38 ≤ p.1 + p.2) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (hf : ∀ p, |f p| ≤ q ^ (p.1 + p.2 + 2)) (h : HasSum f S) :
    |S - ∑ p ∈ t, f p| ≤ 2 ^ 40 * q ^ 40 := by
  classical
  have h1 := h.sub (hasSum_sum_of_ne_finset_zero (s := t)
    (f := fun p => if p ∈ t then f p else 0) fun p hp => by simp [hp])
  have h2 : ∑ p ∈ t, (if p ∈ t then f p else 0) = ∑ p ∈ t, f p :=
    Finset.sum_congr rfl fun p hp => by simp [hp]
  rw [h2] at h1
  have h3 := hasSum_geometric_two
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q ^ 40 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := hQ ▸ pow_nonneg hq0 40
  have h4 := (h3.mul h3 (h3.summable.mul_of_nonneg h3.summable (fun n => by positivity)
    fun n => by positivity)).mul_left (2 ^ 38 * Q)
  rw [← hQ, ← h1.tsum_eq, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded h4 fun p => ?_).trans ?_
  swap
  · exact le_of_eq (by ring)
  rw [Real.norm_eq_abs]
  by_cases hp : p ∈ t
  · simp only [hp, ite_true, sub_self, abs_zero]
    positivity
  · simp only [hp, ite_false, sub_zero]
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (ht p hp)
    refine (hf p).trans ?_
    rw [← pow_add, hn, show 38 + n + 2 = 40 + n by ring, pow_add, pow_add (1 / 2 : ℝ), ← hQ]
    have h5 : q ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ hq0 hq n
    calc Q * q ^ n ≤ Q * (1 / 2) ^ n := by gcongr
      _ = _ := by ring

/-- `(Λ ε K)⁴⁰` is less than `g³`. -/
theorem exists_tail (C : ℕ) : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g ∈ Ioo (0 : ℝ) 1, g ≤ g₀ →
    ∀ K : ℝ, 1 ≤ K → K ≤ 3 * g ^ (-(1 / 3) : ℝ) →
      logs C g * g ^ (49 / 100 : ℝ) * K ≤ 1 / 2 ∧
      2 ^ 40 * (logs C g * g ^ (49 / 100 : ℝ) * K) ^ 40 ≤ g ^ 3 / 2 := by
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_const_logs_mul_rpow_le 3 C (p := 47 / 300) (q := 1 / 8) (by norm_num))
  have hδ : 0 < δ := hδ
  refine ⟨min (δ / 2) ((1 / 2) ^ 41), by positivity, fun g hg hg0 K hK hK' => ?_⟩
  have g1 := hg0.trans (min_le_left _ _)
  have g2 := hg0.trans (min_le_right _ _)
  have hl := logs_nn hg C
  have hp : 0 ≤ g ^ (49 / 100 : ℝ) := Real.rpow_nonneg hg.1.le _
  have e1 : g ^ (49 / 100 : ℝ) * g ^ (-(1 / 3) : ℝ) = g ^ (47 / 300 : ℝ) := by
    rw [← Real.rpow_add hg.1]; norm_num
  have h1 : logs C g * g ^ (49 / 100 : ℝ) * K ≤ g ^ (1 / 8 : ℝ) := by
    refine le_trans ?_ (h ⟨hg.1, by linarith⟩)
    calc _ ≤ logs C g * g ^ (49 / 100 : ℝ) * (3 * g ^ (-(1 / 3) : ℝ)) := by gcongr
      _ = _ := by rw [← e1]; ring
  have h0 : 0 ≤ logs C g * g ^ (49 / 100 : ℝ) * K := by positivity
  constructor
  · refine h1.trans ?_
    have h2 : g ≤ (1 / 2) ^ 8 := g2.trans (by norm_num)
    refine (Real.rpow_le_rpow hg.1.le h2 (by norm_num)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  · have h2 : (g ^ (1 / 8 : ℝ)) ^ 40 = g ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg.1.le, ← Real.rpow_natCast]
      norm_num
    have h3 := pow_le_pow_left₀ h0 h1 40
    rw [h2] at h3
    have h4 : g * g ≤ (1 / 2) ^ 41 * 1 := mul_le_mul g2 hg.2.le hg.1.le (by positivity)
    have h5 : 0 ≤ g ^ 3 := pow_nonneg hg.1.le 3
    calc _ ≤ 2 ^ 40 * (g * g * g ^ 3) := by
          refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
      _ ≤ 2 ^ 40 * ((1 / 2) ^ 41 * 1 * g ^ 3) := by gcongr
      _ = _ := by ring

end PlanarDrift.FlowSeries
