module

public import PlanarDrift.Proofs.Flow.StepThree.Lengths
public import PlanarDrift.Statements.Flow.Limit
public import PlanarDrift.Proofs.Closing.Flow1
public import PlanarDrift.Proofs.Closing.Flow4

/-! `Flow.Middle.Stmt`, Step 3 in the proof of Proposition 4.4, §7.9: the change of the diffusivity
between `g₀^{-1/16}` and `2 g^{-1/3}`, from the sharp form of the proposition "Diffusivity", with
the unit of length `s = 1` and a sum over dyadic lengths. -/

public section

open MeasureTheory Set Filter Topology Real

namespace PlanarDrift

namespace StepThree

/-- The error of one step at a length `K ≥ g^{-1/16}`; `49/50 + 1/8 = 1105/1000`. -/
lemma eventually_middle (C : ℕ) : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), ∀ K : ℝ, g ^ (-(1 / 16) : ℝ) ≤ K →
    logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 4) + 2 * g ^ 3 ≤
      g ^ (1104 / 1000 : ℝ) := by
  filter_upwards [eventually_term C 2 (1 / 8) (1104 / 1000) (by norm_num),
    eventually_term C 4 0 (1104 / 1000) (by norm_num),
    eventually_natPow 2 3 (1104 / 1000) (by norm_num), eventually_pos] with g e1 e2 e3 hg K hK
  have s0 : 0 < g ^ (-(1 / 16) : ℝ) := by positivity
  have s1 : ((g ^ (-(1 / 16) : ℝ)) ^ 2)⁻¹ = g ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_neg hg.le]; norm_num
  have s2 : (K ^ 2)⁻¹ ≤ g ^ (1 / 8 : ℝ) := by
    rw [← s1]; exact inv_anti₀ (by positivity) (by gcongr)
  have s3 : 0 < g ^ (1 / 8 : ℝ) := by positivity
  have t1 := e1 _ (s2.trans (le_mul_of_one_le_left s3.le (by norm_num)))
  have t2 := e2 1 (by rw [Real.rpow_zero]; norm_num)
  have p : 0 < g ^ (1104 / 1000 : ℝ) := by positivity
  rw [mul_one] at t2
  rw [mul_add]
  exact (add_le_add (add_le_add t1 t2) e3).trans (by linarith only [p])

/-- `1 + log r ≤ 2 log k⁻¹` for `r ≤ 2 k^{-1/3}`. -/
lemma one_add_log_le {k r : ℝ} (k0 : 0 < k) (hk : k ≤ 1 / 5) (hr : 0 < r)
    (h : r ≤ 2 * k ^ (-(1 / 3) : ℝ)) : 1 + log r ≤ 2 * log k⁻¹ := by
  have c1 : log r ≤ log 2 + 1 / 3 * log k⁻¹ := by
    calc log r ≤ log (2 * k ^ (-(1 / 3) : ℝ)) := log_le_log hr h
      _ = _ := by rw [log_mul (by norm_num) (by positivity), log_rpow k0, log_inv]; ring
  have d1 : (5 : ℝ) ≤ k⁻¹ := by
    calc (5 : ℝ) = (1 / 5)⁻¹ := by norm_num
      _ ≤ _ := inv_anti₀ k0 hk
  have d2 : log 4 ≤ log k⁻¹ := log_le_log (by norm_num) (le_trans (by norm_num) d1)
  have d3 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  linarith only [c1, d2, d3, FlowChain.log_two_bounds.1, FlowChain.log_two_bounds.2]

/-- `k^{-1/3} ≤ (3/2) g^{-1/3}` if `g ≤ 2k`. -/
lemma rpow_third_le {g k : ℝ} (g0 : 0 < g) (k0 : 0 < k) (hgk : g ≤ 2 * k) :
    k ^ (-(1 / 3) : ℝ) ≤ 3 / 2 * g ^ (-(1 / 3) : ℝ) := by
  have e1 : (2 * k) ^ (-(1 / 3) : ℝ) ≤ g ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos g0 hgk (by norm_num)
  rw [Real.mul_rpow (by norm_num) k0.le] at e1
  have e2 : (2 / 3 : ℝ) ≤ 2 ^ (-(1 / 3) : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 3) : ℝ)), ← Real.rpow_mul (by norm_num)]
    norm_num
  have e3 : 2 / 3 * k ^ (-(1 / 3) : ℝ) ≤ 2 ^ (-(1 / 3) : ℝ) * k ^ (-(1 / 3) : ℝ) := by gcongr
  have e4 := e3.trans e1
  generalize k ^ (-(1 / 3) : ℝ) = x, g ^ (-(1 / 3) : ℝ) = y at e4 ⊢
  linarith only [e4]

end StepThree

open StepThree in
/-- Step 3 of the proof of Proposition 4.4, §7.9. -/
theorem Flow.Middle.proof_of (h : Flow.DiffusivitySharp.Stmt) : Flow.Middle.Stmt := by
  obtain ⟨C, N, g₀, hg₀, h1⟩ := sharp_of Flow.Comparison.proof Flow.FreeBond.proof h
  obtain ⟨P₀, h2⟩ := exists_units Flow.Anchor.proof Flow.Units.proof N hg₀
  refine ⟨P₀, fun μ _ Q hμ Cst P hCst hP => ?_⟩
  have hQ := hμ.nondegenerate
  obtain ⟨C₀, η₀, hη₀, h0⟩ := Flow.LengthOne.proof μ Q hμ
  obtain ⟨η₁, hη₁, h2⟩ := h2 μ Q hμ Cst P hCst hP
  obtain ⟨η₂, hη₂, h7⟩ := exists_eta_of_eventually (eventually_middle C) hQ
  obtain ⟨η₃, hη₃, h8⟩ := exists_eta_of_eventually
    ((eventually_le (by norm_num : (0 : ℝ) < 1 / 5)).and
      (eventually_log_pow_mul_rpow_le 32 1 (by norm_num : (11 / 10 : ℝ) < 1104 / 1000))) hQ
  set η₄ := √(1 / (2 * (|C₀| + 1))) with hη₄
  have hη₄0 : 0 < η₄ := by positivity
  refine ⟨min η₀ (min η₁ (min η₂ (min η₃ η₄))), by positivity,
    fun η hη R hR hI r r' hr hrr' hrs => ?_⟩
  have hη0 : 0 < η := hη.1
  obtain ⟨hηz, hηa, hηb, hηc, hηd⟩ : η ≤ η₀ ∧ η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₃ ∧ η ≤ η₄ := by
    simpa only [le_min_iff] using hη.2
  have hσ : runningDiffusivity μ η ((1 : ℕ) : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := by
    rw [Nat.cast_one]
    have a1 := (h0 η ⟨hη0, hηz⟩).1
    have a2 : η ^ 2 ≤ 1 / (2 * (|C₀| + 1)) := by
      calc η ^ 2 ≤ η₄ ^ 2 := pow_le_pow_left₀ hη0.le hηd 2
        _ = _ := Real.sq_sqrt (by positivity)
    have a3 : C₀ * η ^ 2 ≤ 1 / 2 := by
      calc C₀ * η ^ 2 ≤ (|C₀| + 1) * (1 / (2 * (|C₀| + 1))) :=
            mul_le_mul (by linarith only [le_abs_self C₀]) a2 (sq_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp
    have a4 := abs_le.1 (a1.trans a3)
    constructor <;> linarith only [a4.1, a4.2]
  obtain ⟨hg, ν, Q', a, hprob, hν, ha, hA, hval⟩ :=
    h2 η ⟨hη0, hηa⟩ R hI 1 le_rfl (by simpa using hR) hσ
  have hZ := h1 _ hg ν Q' a _ hν ha hσ hA
  have v := h7 η ⟨hη0, hηb⟩ 1
  obtain ⟨u1, u3⟩ := h8 η ⟨hη0, hηc⟩ r'
  simp only [Nat.cast_one, mul_one] at hZ hval hg
  have g0 := hg.1
  have hg1 : coupling η Q 1 ≤ 1 / 5 := (h8 η ⟨hη0, hηc⟩ 1).1
  have hr1 : 1 ≤ r := (Real.one_le_rpow_of_pos_of_le_one_of_nonpos g0 (hg1.trans (by norm_num))
    (by norm_num)).trans hr
  have hr1' : 1 ≤ r' := hr1.trans hrr'
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hr0' : 0 < r' := zero_lt_one.trans_le hr1'
  have k0 := coupling_pos hη0 hQ r'
  have hgk : coupling η Q 1 ≤ 2 * coupling η Q r' :=
    coupling_comparable hη0 hQ le_rfl hr1' u1 (by rwa [div_one])
  set k := coupling η Q r' with hk
  set g := coupling η Q 1 with hg
  have G2 := rpow_third_le g0 k0 hgk
  have p2 := rpow_le_eight g0 hgk (p := 1104 / 1000) (by norm_num) (by norm_num)
  have a1 := dyadic_sum (d := fun K => runningDiffusivity μ η (r * K)) (M := r' / r)
    (δ := g ^ (1104 / 1000 : ℝ)) (by positivity)
    (fun K K' b1 b2 b3 b4 => by
      have c1 : r ≤ r * K := le_mul_of_one_le_right hr0.le b1
      have c2 : r * K ≤ r * K' := mul_le_mul_of_nonneg_left b2 hr0.le
      have c3 : r * K' ≤ r' := by rw [mul_comm]; exact (le_div_iff₀ hr0).1 b4
      have c4 : r * K' ≤ 2 * (r * K) := by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left b3 hr0.le
      have c5 : r * K' ≤ 3 * g ^ (-(1 / 3) : ℝ) := c3.trans (hrs.trans (by linarith only [G2]))
      have c6 : 0 < r * K := hr0.trans_le c1
      have := (hZ (r * K) (r * K') (hr1.trans c1) c2 c4 c5).trans (v (r * K) (hr.trans c1))
      rwa [(hval (r * K') (c6.trans_le c2)).1, (hval (r * K) c6).1] at this)
    (r' / r) ((one_le_div hr0).2 hrr') le_rfl
  simp only [mul_one, mul_div_cancel₀ r' hr0.ne'] at a1
  have a2 : 1 + log (r' / r) ≤ 2 * log k⁻¹ := by
    have l1 := one_add_log_le k0 u1 hr0' hrs
    have l2 := log_nonneg hr1
    rw [log_div hr0'.ne' hr0.ne']
    linarith only [l1, l2]
  have a3 : 0 ≤ log (r' / r) := log_nonneg ((one_le_div hr0).2 hrr')
  rw [pow_one] at u3
  calc _ ≤ 2 * g ^ (1104 / 1000 : ℝ) * (1 + log (r' / r)) := a1
    _ ≤ 2 * (8 * k ^ (1104 / 1000 : ℝ)) * (2 * log k⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left p2 zero_le_two) a2 (add_nonneg zero_le_one a3)
          (by positivity)
    _ = 32 * log k⁻¹ * k ^ (1104 / 1000 : ℝ) := by ring
    _ ≤ _ := u3

end PlanarDrift
