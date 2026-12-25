module

public import PlanarDrift.Defs.FlowThree
public import PlanarDrift.Proofs.Flow.ShortBond.Expansion

/-! For `Flow.ShortBond.Stmt` (Lemma 7.12, §7.6): the function
`(1-θ)² J(bθ)`, `θ = k⁻²`, `J a = ∫_0^∞ e^{-s-a/s} ds`, is `1 + α k⁻² + β k⁻² log k` up to
`C (1+b)³ (1 + log k) k⁻⁴`. The combination `three` removes the terms with `α` and `β`, and the
constant cancels between two lengths. -/

public section

open Set

namespace PlanarDrift.FlowShort

/-- The dependence of the gradient of `γ² G` on the length `k`; here `b = |x|²/(4σ)`. -/
@[expose] noncomputable def profile (b k : ℝ) : ℝ :=
  (1 - (k ^ 2)⁻¹) ^ 2 * expInt 0 (b * (k ^ 2)⁻¹)

private theorem mul_abs_log_le {b : ℝ} (hb : 0 < b) : b * |Real.log b| ≤ 1 + b ^ 2 := by
  rcases le_total b 1 with h | h
  · have h1 := Real.abs_log_mul_self_lt b hb h
    rw [abs_mul, abs_of_pos hb] at h1
    nlinarith [sq_nonneg b]
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    nlinarith [Real.log_le_sub_one_of_pos hb]

theorem exists_profile : ∃ C : ℝ, 0 < C ∧ ∀ b, 0 < b → ∃ α β : ℝ, ∀ k, 1 ≤ k →
    |profile b k - 1 - α * (k ^ 2)⁻¹ - β * ((k ^ 2)⁻¹ * Real.log k)| ≤
      C * (1 + b) ^ 3 * (1 + Real.log k) * (k ^ 4)⁻¹ := by
  obtain ⟨c, C, hC, h⟩ := exists_expansion
  refine ⟨1 + 2 * (3 + |c|) + 3 * C, by positivity, fun b hb =>
    ⟨b * Real.log b + c * b - 2, -2 * b, fun k hk => ?_⟩⟩
  have hk0 : 0 < k := by linarith
  have hL := Real.log_nonneg hk
  have hc := abs_nonneg c
  have hlb := mul_abs_log_le hb
  have hab := abs_nonneg (Real.log b)
  have e4 : (k ^ 4)⁻¹ = (k ^ 2)⁻¹ ^ 2 := by rw [← inv_pow, ← inv_pow]; ring
  have hlog : Real.log (b * (k ^ 2)⁻¹) = Real.log b - 2 * Real.log k := by
    rw [Real.log_mul hb.ne' (by positivity), Real.log_inv, Real.log_pow]; push_cast; ring
  have hE := h (b * (k ^ 2)⁻¹) (by positivity)
  rw [hlog] at hE
  have ht0 : 0 < (k ^ 2)⁻¹ := by positivity
  have ht1 : (k ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hk)
  rw [e4, profile]
  set t := (k ^ 2)⁻¹
  set L := Real.log k
  set E := expInt 0 (b * t) - 1 - b * t * (Real.log b - 2 * L) - c * (b * t) with hEd
  set Y := b * (Real.log b - 2 * L + c) with hY
  have e : (1 - t) ^ 2 * expInt 0 (b * t) - 1 - (b * Real.log b + c * b - 2) * t -
      -2 * b * (t * L) = t ^ 2 * (1 + (t - 2) * Y) + (1 - t) ^ 2 * E := by
    rw [hEd, hY]; ring
  set P := (1 + b) ^ 3 * (1 + L) with hP
  have hP1 : 1 ≤ P := by
    have := one_le_pow₀ (n := 3) (by linarith : 1 ≤ 1 + b)
    nlinarith
  have hbL : 0 ≤ b * L := by positivity
  have hb2 : 0 ≤ b ^ 2 := by positivity
  have hb3 : 0 ≤ b ^ 3 := by positivity
  have hb2L : 0 ≤ b ^ 2 * L := by positivity
  have hb3L : 0 ≤ b ^ 3 * L := by positivity
  have hPe : P = 1 + 3 * b + 3 * b ^ 2 + b ^ 3 + L + 3 * (b * L) + 3 * (b ^ 2 * L) +
      b ^ 3 * L := by rw [hP]; ring
  have hY1 : |Y| ≤ (3 + |c|) * P := by
    have h1 : |Real.log b - 2 * L + c| ≤ |Real.log b| + 2 * L + |c| := by
      refine (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans ?_) _)
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * L)]
    rw [hY, abs_mul, abs_of_pos hb]
    have h2 : |c| * b ≤ |c| * P := by gcongr; linarith
    calc _ ≤ b * (|Real.log b| + 2 * L + |c|) := by gcongr
      _ = b * |Real.log b| + 2 * (b * L) + |c| * b := by ring
      _ ≤ _ := by linarith
  have hE1 : |E| ≤ 3 * C * P * t ^ 2 := by
    refine hE.trans ?_
    have h1 : |Real.log b - 2 * L| ≤ |Real.log b| + 2 * L := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * L)]
    have h2 : b ^ 2 * (1 + (|Real.log b| + 2 * L)) ≤ 3 * P := by
      have h3 : b * (b * |Real.log b|) ≤ b * (1 + b ^ 2) := by gcongr
      calc _ = b ^ 2 + b * (b * |Real.log b|) + 2 * (b ^ 2 * L) := by ring
        _ ≤ b ^ 2 + b * (1 + b ^ 2) + 2 * (b ^ 2 * L) := by linarith
        _ ≤ _ := by linarith
    calc _ ≤ C * ((b * t) ^ 2 * (1 + (|Real.log b| + 2 * L))) := by gcongr
      _ = C * (b ^ 2 * (1 + (|Real.log b| + 2 * L))) * t ^ 2 := by ring
      _ ≤ C * (3 * P) * t ^ 2 := by gcongr
      _ = _ := by ring
  rw [e]
  have h1 : |1 + (t - 2) * Y| ≤ 1 + 2 * |Y| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    gcongr
    rw [abs_le]; constructor <;> linarith
  have h2 : |(1 - t) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  calc _ ≤ t ^ 2 * |1 + (t - 2) * Y| + |(1 - t) ^ 2| * |E| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
    _ ≤ t ^ 2 * (P + 2 * ((3 + |c|) * P)) + 1 * (3 * C * P * t ^ 2) := by
        gcongr
        linarith
    _ = _ := by rw [hP]; ring

private theorem three_profile_sub (b α β t : ℝ) (ht : 0 < t) :
    three (profile b) t - 9 / 16 =
      (profile b t - 1 - α * (t ^ 2)⁻¹ - β * ((t ^ 2)⁻¹ * Real.log t)) -
      1 / 2 * (profile b (t / 2) - 1 - α * ((t / 2) ^ 2)⁻¹ -
        β * (((t / 2) ^ 2)⁻¹ * Real.log (t / 2))) +
      1 / 16 * (profile b (t / 4) - 1 - α * ((t / 4) ^ 2)⁻¹ -
        β * (((t / 4) ^ 2)⁻¹ * Real.log (t / 4))) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [three, Real.log_div ht.ne' (by norm_num), Real.log_div ht.ne' (by norm_num), h4]
  simp only [smul_eq_mul, div_pow, inv_div]
  ring

/-- The difference of `three (profile b)` between two lengths. -/
theorem exists_three_profile : ∃ C : ℝ, 0 < C ∧ ∀ b K K' : ℝ, 0 < b → 4 ≤ K → K ≤ K' →
    K' ≤ 2 * K → |three (profile b) K' - three (profile b) K| ≤
      C * (1 + b) ^ 3 * (1 + Real.log K) * (K ^ 4)⁻¹ := by
  obtain ⟨C, hC, h⟩ := exists_profile
  refine ⟨1536 * C, by positivity, fun b K K' hb hK hKK hK2 => ?_⟩
  obtain ⟨α, β, hr⟩ := h b hb
  have key : ∀ t, 4 ≤ t → |three (profile b) t - 9 / 16| ≤
      512 * (C * (1 + b) ^ 3 * (1 + Real.log t) * (t ^ 4)⁻¹) := by
    intro t ht
    have h1 : ∀ k, t / 4 ≤ k → k ≤ t →
        |profile b k - 1 - α * (k ^ 2)⁻¹ - β * ((k ^ 2)⁻¹ * Real.log k)| ≤
          256 * (C * (1 + b) ^ 3 * (1 + Real.log t) * (t ^ 4)⁻¹) := fun k hk hkt => by
      have hk1 : 1 ≤ k := by linarith
      have h2 : (k ^ 4)⁻¹ ≤ 256 * (t ^ 4)⁻¹ := by
        have h3 : ((t / 4) ^ 4)⁻¹ = 256 * (t ^ 4)⁻¹ := by
          rw [div_pow, inv_div]; ring
        rw [← h3]
        gcongr
      have h4 := Real.log_nonneg hk1
      have h5 := Real.log_nonneg (hk1.trans hkt)
      calc _ ≤ C * (1 + b) ^ 3 * (1 + Real.log k) * (k ^ 4)⁻¹ := hr k hk1
        _ ≤ C * (1 + b) ^ 3 * (1 + Real.log t) * (256 * (t ^ 4)⁻¹) := by gcongr
        _ = _ := by ring
    rw [three_profile_sub b α β t (by linarith)]
    have a1 := h1 t (by linarith) le_rfl
    have a2 := h1 (t / 2) (by linarith) (by linarith)
    have a3 := h1 (t / 4) le_rfl (by linarith)
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hl0 := Real.log_nonneg (by linarith : 1 ≤ K)
  have hl : 1 + Real.log K' ≤ 2 * (1 + Real.log K) := by
    have h1 := Real.log_le_log (by linarith) hK2
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h1 := key K hK
  have h2 : |three (profile b) K' - 9 / 16| ≤
      1024 * (C * (1 + b) ^ 3 * (1 + Real.log K) * (K ^ 4)⁻¹) := by
    calc _ ≤ 512 * (C * (1 + b) ^ 3 * (1 + Real.log K') * (K' ^ 4)⁻¹) := key K' (by linarith)
      _ ≤ 512 * (C * (1 + b) ^ 3 * (2 * (1 + Real.log K)) * (K ^ 4)⁻¹) := by gcongr
      _ = _ := by ring
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end PlanarDrift.FlowShort
