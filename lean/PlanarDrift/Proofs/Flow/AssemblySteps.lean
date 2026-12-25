module

public import PlanarDrift.Proofs.Flow.AssemblyChain
public import PlanarDrift.Proofs.Flow.AssemblyDisplacement
public import PlanarDrift.Proofs.Flow.AssemblyTwoLengths
public import PlanarDrift.Statements.Flow.Steps

/-! Assembly of `Flow.Short.Stmt` and `Flow.Step.Stmt` (Steps 2 and 3 in the proof of Proposition
4.3,
§7.8) from the propositions "Comparison", "Coupling", "Diffusivity", the hypothesis
(7.6) and the change of units. -/

public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PlanarDrift

/-- The bounds in units of an integer length `n ≤ R`, for the quantities of the original law. -/
theorem twoLengths_at (h1 : Flow.Comparison.Stmt) (h2 : Flow.FreeBond.Stmt)
    (h3 : Flow.Coupling.Stmt) (h4 : Flow.Diffusivity.Stmt) (h5 : Flow.Anchor.Stmt)
    (h6 : Flow.Units.Stmt) :
    ∃ (C : ℕ) (P₀ : ℝ), ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
      ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ,
        Induction μ Q η Cst P R → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ R →
          runningDiffusivity μ η n ∈ Icc (1 / 2 : ℝ) 2 →
          ∃ Z, TwoLengths C (coupling η Q n) (runningDiffusivity μ η n)
            (fun K => η ^ 2 * runningStrength μ η (K * n))
            (fun K => runningDiffusivity μ η (K * n)) Z := by
  obtain ⟨C, N, g₀, hg₀, h1⟩ := twoLengths_of h1 h2 h3 h4
  refine ⟨C, max 1 (N + 1), fun μ _ Q hμ Cst P hCst hP => ?_⟩
  obtain ⟨η₁, hη₁, h5⟩ := h5 μ Q hμ Cst P hCst ((le_max_left _ _).trans hP)
  have hN : N ≤ P - 1 := by linarith [(le_max_right 1 (N + 1)).trans hP]
  obtain ⟨η₂, hη₂, h7⟩ := exists_eta_of_eventually ((eventually_le one_pos).and (eventually_le hg₀))
    hμ.nondegenerate
  refine ⟨min η₁ η₂, by positivity, fun η hη R hI n hn hnR hσ => ?_⟩
  have hη0 : 0 < η := hη.1
  obtain ⟨g1, g2⟩ := h7 η ⟨hη0, hη.2.trans (min_le_right _ _)⟩ n
  have g0 := coupling_pos hη0 hμ.nondegenerate n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hprob, -, hgood, -, hint⟩ := h6 μ Q hμ n hn1
  obtain ⟨hlaw, hval⟩ := hint n rfl
  have hA := isAnchored_dilate hη0.le hn1 hgood
    (h5 η ⟨hη0, hη.2.trans (min_le_left _ _)⟩ R hI n ⟨hn1, hnR⟩) le_rfl
    (Real.rpow_le_rpow_of_exponent_ge g0 g1 hN)
  obtain ⟨Z, z1, z2⟩ := h1 _ ⟨g0, g2⟩ (μ.map (Drift.dilate n)) _ (n * η) _ hlaw (by positivity)
    hσ hA
  refine ⟨Z, z1, fun K K' a1 a2 a3 a4 => ?_⟩
  have := z2 K K' a1 a2 a3 a4
  obtain ⟨v1, v2⟩ := hval η K hη0.le (by linarith only [a1])
  obtain ⟨v3, v4⟩ := hval η K' hη0.le (by linarith only [a1, a2])
  simp only [v1, v2, v3, v4] at this
  exact this

/-! ### Exponents -/

lemma eps_pow {g : ℝ} (hg : 0 < g) (n : ℕ) :
    (g ^ (49 / 100 : ℝ)) ^ n = g ^ (49 / 100 * n : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]

/-- One term `Λ εⁿ X` with `X ≤ 9 g^p`. -/
lemma eventually_term (C n : ℕ) (p q : ℝ) (h : q < 49 / 100 * n + p) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), ∀ X : ℝ, X ≤ 9 * g ^ p →
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ n * X) ≤ g ^ q / 4 := by
  filter_upwards [eventually_const_logs_mul_rpow_le 36 C h, eventually_pos,
    eventually_le one_pos] with g h1 h2 h3 X hX
  have h4 := logs_nonneg (C := C) h2 h3
  rw [eps_pow h2]
  calc logs C g * (g ^ (49 / 100 * n : ℝ) * X)
      ≤ logs C g * (g ^ (49 / 100 * n : ℝ) * (9 * g ^ p)) := by gcongr
    _ = 36 * (logs C g * g ^ (49 / 100 * n + p)) / 4 := by rw [Real.rpow_add h2]; ring
    _ ≤ _ := by gcongr

lemma eventually_natPow (B : ℝ) (n : ℕ) (q : ℝ) (h : q < n) :
    ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), B * g ^ n ≤ g ^ q / 4 := by
  filter_upwards [eventually_const_mul_rpow_le_rpow (4 * B) h] with g h1
  rw [Real.rpow_natCast] at h1
  linarith

/-- The errors for a value, §7.8. -/
lemma eventually_values (C : ℕ) : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), ∀ K : ℝ, 1 ≤ K →
    K ≤ 3 * g ^ (-(1 / 3) : ℝ) →
    logs C g * ((g ^ (49 / 100 : ℝ)) ^ 3 + (g ^ (49 / 100 : ℝ)) ^ 4 * K) + 2 * g ^ 3 ≤
      g ^ (146 / 100 : ℝ) ∧
    logs C g * (g ^ (49 / 100 : ℝ) + (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2) + 2 * g ^ 2 ≤
      g ^ (48 / 100 : ℝ) := by
  filter_upwards [eventually_term C 3 0 (146 / 100) (by norm_num),
    eventually_term C 4 (-(1 / 3)) (146 / 100) (by norm_num),
    eventually_term C 1 0 (48 / 100) (by norm_num),
    eventually_term C 5 (-(2 / 3)) (48 / 100) (by norm_num),
    eventually_natPow 2 3 (146 / 100) (by norm_num), eventually_natPow 2 2 (48 / 100) (by norm_num),
    eventually_pos] with g e1 e2 e3 e4 e5 e6 hg K hK1 hK2
  have s0 : 0 < g ^ (-(1 / 3) : ℝ) := by positivity
  have s1 : (g ^ (-(1 / 3) : ℝ)) ^ 2 = g ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  have t1 := e1 1 (by rw [Real.rpow_zero]; norm_num)
  have t2 := e2 K (by linarith only [hK2, s0])
  have t3 := e3 1 (by rw [Real.rpow_zero]; norm_num)
  have t4 := e4 (K ^ 2) (by
    rw [← s1]
    calc K ^ 2 ≤ (3 * g ^ (-(1 / 3) : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring)
  have p1 : 0 < g ^ (146 / 100 : ℝ) := by positivity
  have p2 : 0 < g ^ (48 / 100 : ℝ) := by positivity
  rw [pow_one] at t3
  rw [mul_one] at t1 t3
  exact ⟨by linarith only [t1, t2, e5, p1], by linarith only [t3, t4, e6, p2]⟩

/-- The errors for a difference, §7.8. -/
lemma eventually_differences (C : ℕ) : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), ∀ K : ℝ,
    g ^ (-(1 / 3) : ℝ) / 3 ≤ K → K ≤ 3 * g ^ (-(1 / 3) : ℝ) →
    logs C g * ((g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 4 * K⁻¹ +
        (g ^ (49 / 100 : ℝ)) ^ 5 * K) + 3 * g ^ 3 ≤ g ^ (211 / 100 : ℝ) ∧
    logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 4 +
        (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2) + 3 * g ^ 2 ≤ 2 * g ^ (164 / 100 : ℝ) := by
  filter_upwards [eventually_term C 3 (2 / 3) (211 / 100) (by norm_num),
    eventually_term C 4 (1 / 3) (211 / 100) (by norm_num),
    eventually_term C 5 (-(1 / 3)) (211 / 100) (by norm_num),
    eventually_term C 2 (2 / 3) (164 / 100) (by norm_num),
    eventually_term C 4 0 (164 / 100) (by norm_num),
    eventually_term C 5 (-(2 / 3)) (164 / 100) (by norm_num),
    eventually_natPow 3 3 (211 / 100) (by norm_num),
    eventually_natPow 3 2 (164 / 100) (by norm_num),
    eventually_pos] with g e1 e2 e3 e4 e5 e6 e7 e8 hg K hK1 hK2
  have s0 : 0 < g ^ (-(1 / 3) : ℝ) := by positivity
  have hK0 : 0 < K := by linarith only [hK1, s0]
  have s1 : (g ^ (-(1 / 3) : ℝ)) ^ 2 = g ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  have s2 : K⁻¹ ≤ 3 * g ^ (1 / 3 : ℝ) := by
    calc K⁻¹ ≤ (g ^ (-(1 / 3) : ℝ) / 3)⁻¹ := inv_anti₀ (by positivity) hK1
      _ = _ := by rw [inv_div, Real.rpow_neg hg.le]; field_simp
  have s3 : (K ^ 2)⁻¹ ≤ 9 * g ^ (2 / 3 : ℝ) := by
    calc (K ^ 2)⁻¹ = K⁻¹ ^ 2 := by rw [inv_pow]
      _ ≤ (3 * g ^ (1 / 3 : ℝ)) ^ 2 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (g ^ (1 / 3 : ℝ)), ← Real.rpow_mul hg.le]; norm_num
  have s4 : 0 < g ^ (1 / 3 : ℝ) := by positivity
  have t1 := e1 _ s3
  have t2 := e2 K⁻¹ (by linarith only [s2, s4])
  have t3 := e3 K (by linarith only [hK2, s0])
  have t4 := e4 _ s3
  have t5 := e5 1 (by rw [Real.rpow_zero]; norm_num)
  have t6 := e6 (K ^ 2) (by
    rw [← s1]
    calc K ^ 2 ≤ (3 * g ^ (-(1 / 3) : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring)
  have p2 : 0 < g ^ (164 / 100 : ℝ) := by positivity
  have p3 : 0 < g ^ 3 := by positivity
  rw [mul_one] at t5
  exact ⟨by linarith only [t1, t2, t3, e7, p3], by linarith only [t4, t5, t6, e8, p2]⟩

/-- Two couplings which are comparable. -/
lemma rpow_le_eight {g h p : ℝ} (hg : 0 < g) (hgh : g ≤ 2 * h) (hp : 0 ≤ p) (hp3 : p ≤ 3) :
    g ^ p ≤ 8 * h ^ p := by
  have hh : 0 < h := by linarith only [hg, hgh]
  calc g ^ p ≤ (2 * h) ^ p := by gcongr
    _ = 2 ^ p * h ^ p := Real.mul_rpow (by norm_num) hh.le
    _ ≤ 2 ^ (3 : ℝ) * h ^ p := by
        gcongr; norm_num
    _ = _ := by norm_num

/-- `g_s ≤ 3/2 g_r` if `r/s ≤ g_r^{-1/3}`, and the same with a factor two. -/
lemma coupling_comparable {η Q s r : ℝ} (hη : 0 < η) (hQ : 0 < Q) (hs : 1 ≤ s) (hsr : s ≤ r)
    (hr : coupling η Q r ≤ 1 / 5) (h : r / s ≤ 2 * coupling η Q r ^ (-(1 / 3) : ℝ)) :
    coupling η Q s ≤ 2 * coupling η Q r := by
  have h0 := coupling_pos hη hQ r
  have h1 := coupling_pos hη hQ s
  set x := (coupling η Q r)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  have hx5 : 5 ≤ x := by
    rw [hx]; calc (5 : ℝ) = (1 / 5)⁻¹ := by norm_num
      _ ≤ _ := inv_anti₀ h0 hr
  have s0 : 0 < s := zero_lt_one.trans_le hs
  have r0 : 0 < r := s0.trans_le hsr
  have e : (coupling η Q s)⁻¹ = x - log (r / s) := by
    rw [hx, coupling_inv hs, coupling_inv (hs.trans hsr), log_div r0.ne' s0.ne']
    ring
  have h2 : log (r / s) ≤ log 2 + 1 / 3 * log x := by
    have h3 : coupling η Q r ^ (-(1 / 3) : ℝ) = x ^ (1 / 3 : ℝ) := by
      rw [hx, Real.inv_rpow h0.le, Real.rpow_neg h0.le]
    rw [h3] at h
    calc log (r / s) ≤ log (2 * x ^ (1 / 3 : ℝ)) :=
          log_le_log (div_pos r0 s0) h
      _ = _ := by rw [log_mul (by norm_num) (by positivity), log_rpow hx0]
  have h3 : log x ≤ x - 1 := log_le_sub_one_of_pos hx0
  have h4 := FlowChain.log_two_bounds.2
  have h5 : x / 2 ≤ (coupling η Q s)⁻¹ := by rw [e]; linarith only [h2, h3, h4, hx5]
  calc coupling η Q s = ((coupling η Q s)⁻¹)⁻¹ := (inv_inv _).symm
    _ ≤ (x / 2)⁻¹ := inv_anti₀ (by positivity) h5
    _ = _ := by rw [hx, inv_div, div_inv_eq_mul]

/-- Step 3 of the proof of Proposition 4.3, in integrated form. -/
theorem Flow.Step.proof_of (h1 : Flow.Comparison.Stmt) (h2 : Flow.FreeBond.Stmt)
    (h3 : Flow.Coupling.Stmt) (h4 : Flow.Diffusivity.Stmt) (h5 : Flow.Anchor.Stmt)
    (h6 : Flow.Units.Stmt) : Flow.Step.Stmt := by
  obtain ⟨C, P₀, h⟩ := twoLengths_at h1 h2 h3 h4 h5 h6
  refine ⟨P₀, fun μ _ Q hμ Cst P hCst hP => ?_⟩
  have hQ := hμ.nondegenerate
  obtain ⟨η₁, hη₁, h⟩ := h μ Q hμ Cst P hCst hP
  obtain ⟨η₂, hη₂, h7⟩ := exists_eta_of_eventually
    ((eventually_values C).and (eventually_differences C)) hQ
  obtain ⟨η₃, hη₃, h8⟩ := exists_eta_of_eventually
    (((eventually_le (by norm_num : (0 : ℝ) < 1 / 8)).and
      (eventually_const_mul_rpow_le 1 (a := 1 / 12) (ε := 1 / 2) (by norm_num) (by norm_num))).and
    (((eventually_const_mul_rpow_le_rpow 16 (by norm_num : (8 / 5 : ℝ) < 164 / 100)).and
      (eventually_const_mul_rpow_le_rpow 16000000 (by norm_num : (11 / 10 : ℝ) < 164 / 100))).and
    (((eventually_const_mul_rpow_le_rpow 8000000 (by norm_num : (11 / 10 : ℝ) < 146 / 100)).and
      (eventually_const_mul_rpow_le_rpow 8000000 (by norm_num : (21 / 10 : ℝ) < 211 / 100))).and
    ((eventually_const_mul_rpow_le_rpow 8000000 (by norm_num : (1 / 10 : ℝ) < 48 / 100)).and
      (eventually_const_mul_rpow_le_rpow 1000000 (by norm_num : (1 / 10 : ℝ) < 1)))))) hQ
  refine ⟨min η₁ (min η₂ η₃), by positivity,
    fun η hη R hR hI r r' hr0 hr1 hrR hrr' hr' ha => ?_⟩
  have hη0 : 0 < η := hη.1
  have hηa : η ≤ η₁ := hη.2.trans (min_le_left _ _)
  have hηb : η ≤ η₂ := hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc : η ≤ η₃ := hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨⟨u1, -⟩, ⟨u3, u4⟩, ⟨u5, u6⟩, u7, u8⟩ := h8 η ⟨hη0, hηc⟩ r
  obtain ⟨⟨-, w2⟩, -⟩ := h8 η ⟨hη0, hηc⟩ R
  have k0 := coupling_pos hη0 hQ r
  have kR := coupling_pos hη0 hQ R
  set k := coupling η Q r with hk
  set t := k ^ (1 / 3 : ℝ) with ht
  have t0 : 0 < t := by positivity
  have t3 : t ^ 3 = k := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul k0.le]; norm_num
  have t2 : t ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
    rw [t3]; norm_num; linarith only [u1]
  have hr2 : 0 < r := zero_lt_one.trans_le hr1
  -- the shorter length
  set n := ⌈t * r⌉₊ with hn
  have n1 : t * r ≤ n := Nat.le_ceil _
  have n2 : (n : ℝ) < t * r + 1 := Nat.ceil_lt_add_one (by positivity)
  have n3 : (1 : ℝ) ≤ n := hr0.trans n1
  have n4 : (n : ℝ) ≤ 2 * (t * r) := by linarith only [n2, hr0]
  have n5 : (n : ℝ) ≤ r := by
    have := mul_le_mul_of_nonneg_right t2 hr2.le
    linarith only [n4, this]
  have n6 : (n : ℝ) ≤ R := by
    by_cases hc : r ≤ R
    · exact n5.trans hc
    · push Not at hc
      have c1 : t ≤ coupling η Q R ^ (1 / 3 : ℝ) := by
        rw [ht]; exact Real.rpow_le_rpow k0.le (coupling_anti hη0 hQ hc.le) (by norm_num)
      have c2 : coupling η Q R ^ (1 / 3 : ℝ) * coupling η Q R ^ (-(1 / 4) : ℝ) =
          coupling η Q R ^ (1 / 12 : ℝ) := by rw [← Real.rpow_add kR]; norm_num
      calc (n : ℝ) ≤ 2 * (t * r) := n4
        _ ≤ 2 * (coupling η Q R ^ (1 / 3 : ℝ) * (coupling η Q R ^ (-(1 / 4) : ℝ) * R)) := by gcongr
        _ = 2 * coupling η Q R ^ (1 / 12 : ℝ) * R := by rw [← mul_assoc (_ ^ _), c2]; ring
        _ ≤ 1 * R :=
          mul_le_mul_of_nonneg_right (by linarith only [w2]) (zero_le_one.trans hR)
        _ = R := one_mul R
  have n0 : (0 : ℝ) < n := zero_lt_one.trans_le n3
  obtain ⟨Z, -, hZ⟩ := h η ⟨hη0, hηa⟩ R hI n (by exact_mod_cast n3) n6 (ha n ⟨n3, n5⟩)
  -- the lengths `K = r/n` and `K' = r'/n`
  have tk : k ^ (-(1 / 3) : ℝ) = t⁻¹ := by rw [ht, Real.rpow_neg k0.le]
  have K1 : r / n ≤ t⁻¹ := by
    rw [div_le_iff₀ n0, inv_mul_eq_div, le_div_iff₀ t0, mul_comm]; exact n1
  have K2 : t⁻¹ / 2 ≤ r / n := by
    rw [le_div_iff₀ n0, div_mul_eq_mul_div, inv_mul_eq_div, div_div, div_le_iff₀ (by positivity)]
    linarith only [n4]
  have hgk : coupling η Q n ≤ 2 * k := coupling_comparable hη0 hQ n3 n5
    (by linarith only [u1]) (by rw [tk]; have := inv_pos.2 t0; linarith only [K1, this])
  have hkg : k ≤ coupling η Q n := coupling_anti hη0 hQ n5
  have g0 := coupling_pos hη0 hQ n
  obtain ⟨v1, v2⟩ := h7 η ⟨hη0, hηb⟩ n
  set g := coupling η Q n with hg
  have G1 : g ^ (-(1 / 3) : ℝ) ≤ t⁻¹ := by
    rw [← tk]; exact Real.rpow_le_rpow_of_nonpos k0 hkg (by norm_num)
  have G2 : t⁻¹ ≤ 3 / 2 * g ^ (-(1 / 3) : ℝ) := by
    have e1 : (2 * k) ^ (-(1 / 3) : ℝ) ≤ g ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos g0 hgk (by norm_num)
    rw [Real.mul_rpow (by norm_num) k0.le, tk] at e1
    have e2 : (2 / 3 : ℝ) ≤ 2 ^ (-(1 / 3) : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 3) : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    have e3 : 2 / 3 * t⁻¹ ≤ 2 ^ (-(1 / 3) : ℝ) * t⁻¹ :=
      mul_le_mul_of_nonneg_right e2 (inv_nonneg.2 t0.le)
    linarith only [e1, e3]
  have G0 : 0 < g ^ (-(1 / 3) : ℝ) := by positivity
  have K3 : 1 ≤ r / n := (one_le_div n0).2 n5
  have K4 : r / n ≤ r' / n := by gcongr
  have K5 : r' / n ≤ 2 * (r / n) := by rw [← mul_div_assoc]; gcongr
  have KM : r / n ≤ 3 * g ^ (-(1 / 3) : ℝ) := by linarith only [K1, G2, G0]
  obtain ⟨z1, z2, z3, z4⟩ := hZ (r / n) (r' / n) K3 K4 K5 (by linarith only [K5, K1, G2])
  obtain ⟨v1, v3⟩ := v1 (r / n) K3 KM
  obtain ⟨v2, v4⟩ := v2 (r / n) (by linarith only [G1, K2, G0]) KM
  simp only [div_mul_cancel₀ _ n0.ne', div_div_div_cancel_right₀ n0.ne'] at z1 z2 z3 z4
  have p1 := rpow_le_eight g0 hgk (p := 146 / 100) (by norm_num) (by norm_num)
  have p2 := rpow_le_eight g0 hgk (p := 211 / 100) (by norm_num) (by norm_num)
  have p3 := rpow_le_eight g0 hgk (p := 48 / 100) (by norm_num) (by norm_num)
  have p4 := rpow_le_eight g0 hgk (p := 164 / 100) (by norm_num) (by norm_num)
  refine ⟨by linarith only [z4, v4, p4, u3], fun hq => ?_⟩
  have τ1 : k ^ (11 / 10 : ℝ) = k * k ^ (1 / 10 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one k]; rw [← Real.rpow_add k0]; norm_num
  have τ2 : k ^ (21 / 10 : ℝ) = k ^ 2 * k ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast k 2, ← Real.rpow_add k0]; norm_num
  rw [Real.rpow_one] at u8
  set τ := k ^ (1 / 10 : ℝ) with hτ
  have τ0 : 0 < τ := by positivity
  have k1 : k ≤ 1 := by linarith only [u1]
  clear_value k g n τ
  have e0 : k ≤ τ / 1000000 := by linarith only [u8]
  have e1 : |η ^ 2 * runningStrength μ η r - Z| ≤ k * (τ / 1000000) := by
    have : 8000000 * k ^ (146 / 100 : ℝ) ≤ k * τ := by rw [← τ1]; exact u5
    have e : k * (τ / 1000000) = k * τ / 1000000 := by ring
    rw [e]; linarith only [z1, v1, p1, this]
  have e2 : |η ^ 2 * runningStrength μ η r' - η ^ 2 * runningStrength μ η r +
      Z ^ 2 / (4 * π * runningDiffusivity μ η n ^ 2) * log (r' / r)| ≤
        k ^ 2 * (τ / 1000000) := by
    have : 8000000 * k ^ (211 / 100 : ℝ) ≤ k ^ 2 * τ := by rw [← τ2]; exact u6
    have e : k ^ 2 * (τ / 1000000) = k ^ 2 * τ / 1000000 := by ring
    rw [e]; linarith only [z2, v2, p2, this]
  have e3 : |runningDiffusivity μ η r - runningDiffusivity μ η n| ≤ τ / 1000000 := by
    linarith only [z3, v3, p3, u7]
  have e4 : |runningDiffusivity μ η r' - runningDiffusivity μ η r| ≤ k * (τ / 1000000) := by
    have : 16000000 * k ^ (164 / 100 : ℝ) ≤ k * τ := by rw [← τ1]; exact u4
    have e : k * (τ / 1000000) = k * τ / 1000000 := by ring
    rw [e]; linarith only [z4, v4, p4, this]
  have e5 : log (r' / r) ≤ 1 := by
    have : log (r' / r) ≤ log 2 :=
      log_le_log (div_pos (hr2.trans_le hrr') hr2) ((div_le_iff₀ hr2).2 hr')
    linarith only [this, FlowChain.log_two_bounds.2]
  exact inv_coupling_step k0 τ0 (hτ.trans_le (Real.rpow_le_one k0.le k1 (by norm_num))) rfl e0
    (ha r ⟨hr1, le_rfl⟩) (ha n ⟨n3, n5⟩) (log_nonneg ((one_le_div hr2).2 hrr')) e5 hq e1 e2 e3 e4

/-! ### Small lengths -/

/-- A sum over the scales between one and `K`: if the values at `K` and `K' ∈ [K, 2K]` differ by at
most `δ`, the values at `1` and `K` differ by at most `2 δ (1 + log K)`. -/
lemma dyadic_sum {d : ℝ → ℝ} {M δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ K K', 1 ≤ K → K ≤ K' → K' ≤ 2 * K → K' ≤ M → |d K' - d K| ≤ δ) :
    ∀ K, 1 ≤ K → K ≤ M → |d K - d 1| ≤ 2 * δ * (1 + log K) := by
  have key : ∀ n : ℕ, ∀ K, 1 ≤ K → K ≤ 2 ^ n → K ≤ M → |d K - d 1| ≤ 2 * δ * (1 + log K) := by
    intro n
    induction n with
    | zero =>
      intro K h1 h2 _
      have : K = 1 := le_antisymm (by simpa using h2) h1
      subst this
      simpa using hδ
    | succ n ih =>
      intro K h1 h2 h3
      have hl := log_nonneg h1
      by_cases hc : K ≤ 2
      · have := h 1 K le_rfl h1 (by linarith) h3
        linarith only [this, mul_nonneg hδ hl, hδ]
      · push Not at hc
        rw [pow_succ] at h2
        have i1 := ih (K / 2) (by linarith only [hc]) (by linarith only [h2])
          (by linarith only [h1, h3])
        have i2 := h (K / 2) K (by linarith only [hc]) (by linarith only [h1])
          (by linarith only) h3
        rw [log_div (by linarith only [hc]) two_ne_zero] at i1
        have i3 := abs_sub_le (d K) (d (K / 2)) (d 1)
        have i4 : δ * (1 / 2) ≤ δ * log 2 := by
          gcongr; linarith only [FlowChain.log_two_bounds.1]
        linarith only [i1, i2, i3, i4]
  intro K h1 h2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  exact key n K h1 hn.le h2

/-- The error for one step of `ā` at any length of the range. -/
lemma eventually_short (C : ℕ) : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), ∀ K : ℝ, 1 ≤ K →
    K ≤ 3 * g ^ (-(1 / 3) : ℝ) →
    logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 4 +
        (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2) + 3 * g ^ 2 ≤ g ^ (95 / 100 : ℝ) := by
  filter_upwards [eventually_term C 2 0 (95 / 100) (by norm_num),
    eventually_term C 4 0 (95 / 100) (by norm_num),
    eventually_term C 5 (-(2 / 3)) (95 / 100) (by norm_num),
    eventually_natPow 3 2 (95 / 100) (by norm_num),
    eventually_pos] with g e1 e2 e3 e4 hg K hK1 hK2
  have s0 : 0 < g ^ (-(1 / 3) : ℝ) := by positivity
  have s1 : (g ^ (-(1 / 3) : ℝ)) ^ 2 = g ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  have t1 := e1 (K ^ 2)⁻¹ (by
    rw [Real.rpow_zero]
    have : (K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK1)
    exact this.trans (by norm_num))
  have t2 := e2 1 (by rw [Real.rpow_zero]; norm_num)
  have t3 := e3 (K ^ 2) (by
    rw [← s1]
    calc K ^ 2 ≤ (3 * g ^ (-(1 / 3) : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring)
  have p1 : 0 < g ^ (95 / 100 : ℝ) := by positivity
  rw [mul_one] at t2
  linarith only [t1, t2, t3, e4, p1]

/-- Step 2 of the proof of Proposition 4.3, (7.32). -/
theorem Flow.Short.proof_of (h0 : Flow.LengthOne.Stmt) (h1 : Flow.Comparison.Stmt)
    (h2 : Flow.FreeBond.Stmt) (h3 : Flow.Coupling.Stmt) (h4 : Flow.Diffusivity.Stmt)
    (h5 : Flow.Anchor.Stmt) (h6 : Flow.Units.Stmt) : Flow.Short.Stmt := by
  obtain ⟨C, P₀, h⟩ := twoLengths_at h1 h2 h3 h4 h5 h6
  refine ⟨P₀, fun μ _ Q hμ Cst P hCst hP => ?_⟩
  have hQ := hμ.nondegenerate
  obtain ⟨C₀, η₀, hη₀, h0⟩ := h0 μ Q hμ
  obtain ⟨η₁, hη₁, h⟩ := h μ Q hμ Cst P hCst hP
  obtain ⟨η₂, hη₂, h7⟩ := exists_eta_of_eventually
    ((eventually_values C).and (eventually_short C)) hQ
  obtain ⟨η₃, hη₃, h8⟩ := exists_eta_of_eventually
    ((eventually_le (by norm_num : (0 : ℝ) < 1 / 5)).and
    ((eventually_const_mul_rpow_le_rpow 16 (by norm_num : (7 / 5 : ℝ) < 146 / 100)).and
      (eventually_log_pow_mul_rpow_le 32 1 (by norm_num : (9 / 10 : ℝ) < 95 / 100)))) hQ
  set η₄ := √(1 / (2 * (|C₀| + 1))) with hη₄
  have hη₄0 : 0 < η₄ := by positivity
  refine ⟨min (min η₀ η₁) (min η₂ (min η₃ η₄)), by positivity,
    fun η hη R hR hI r hr hrs => ?_⟩
  have hη0 : 0 < η := hη.1
  have hηz : η ≤ η₀ := hη.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηa : η ≤ η₁ := hη.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηb : η ≤ η₂ := hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc : η ≤ η₃ := hη.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hηd : η ≤ η₄ := hη.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hσ : runningDiffusivity μ η ((1 : ℕ) : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := by
    rw [Nat.cast_one]
    have a1 := (h0 η ⟨hη0, hηz⟩).1
    have a2 : η ^ 2 ≤ 1 / (2 * (|C₀| + 1)) := by
      calc η ^ 2 ≤ η₄ ^ 2 := by gcongr
        _ = _ := Real.sq_sqrt (by positivity)
    have a3 : C₀ * η ^ 2 ≤ 1 / 2 := by
      calc C₀ * η ^ 2 ≤ (|C₀| + 1) * (1 / (2 * (|C₀| + 1))) := by
            gcongr; linarith only [le_abs_self C₀]
        _ = 1 / 2 := by field_simp
    have a4 := abs_le.1 (a1.trans a3)
    exact ⟨by linarith only [a4.1], by linarith only [a4.2]⟩
  obtain ⟨Z, -, hZ⟩ := h η ⟨hη0, hηa⟩ R hI 1 le_rfl (by simpa using hR) hσ
  simp only [Nat.cast_one, mul_one] at hZ hσ
  obtain ⟨u1, u2, u3⟩ := h8 η ⟨hη0, hηc⟩ r
  have k0 := coupling_pos hη0 hQ r
  have hgk : coupling η Q 1 ≤ 2 * coupling η Q r :=
    coupling_comparable hη0 hQ le_rfl hr u1 (by rwa [div_one])
  have hkg : coupling η Q r ≤ coupling η Q 1 := coupling_anti hη0 hQ hr
  have g0 := coupling_pos hη0 hQ 1
  obtain ⟨v1, v2⟩ := h7 η ⟨hη0, hηb⟩ 1
  set k := coupling η Q r with hk
  set g := coupling η Q 1 with hg
  have G2 : k ^ (-(1 / 3) : ℝ) ≤ 3 / 2 * g ^ (-(1 / 3) : ℝ) := by
    have e1 : (2 * k) ^ (-(1 / 3) : ℝ) ≤ g ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos g0 hgk (by norm_num)
    rw [Real.mul_rpow (by norm_num) k0.le] at e1
    have e2 : (2 / 3 : ℝ) ≤ 2 ^ (-(1 / 3) : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 3) : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    have e3 : 2 / 3 * k ^ (-(1 / 3) : ℝ) ≤ 2 ^ (-(1 / 3) : ℝ) * k ^ (-(1 / 3) : ℝ) := by gcongr
    linarith only [e1, e3]
  have hrM : r ≤ 3 * g ^ (-(1 / 3) : ℝ) := by linarith only [hrs, G2]
  have p1 := rpow_le_eight g0 hgk (p := 146 / 100) (by norm_num) (by norm_num)
  have p2 := rpow_le_eight g0 hgk (p := 95 / 100) (by norm_num) (by norm_num)
  constructor
  · have a1 := (hZ r r hr le_rfl (by linarith only [hr]) hrM).1.trans (v1 r hr hrM).1
    have a2 := (hZ 1 1 le_rfl le_rfl (by norm_num) (hr.trans hrM)).1.trans
      (v1 1 le_rfl (hr.trans hrM)).1
    have a3 := abs_sub_le (η ^ 2 * runningStrength μ η r) Z (η ^ 2 * runningStrength μ η 1)
    rw [abs_sub_comm Z] at a3
    linarith only [a1, a2, a3, p1, u2]
  · have a1 := dyadic_sum (d := runningDiffusivity μ η) (δ := g ^ (95 / 100 : ℝ)) (by positivity)
      (fun K K' b1 b2 b3 b4 => (hZ K K' b1 b2 b3 b4).2.2.2.trans (v2 K b1 (b2.trans b4))) r hr hrM
    have hl := log_nonneg hr
    have a2 : 1 + log r ≤ 2 * log k⁻¹ := by
      have c1 : log r ≤ log 2 + 1 / 3 * log k⁻¹ := by
        calc log r ≤ log (2 * k ^ (-(1 / 3) : ℝ)) := log_le_log (zero_lt_one.trans_le hr) hrs
          _ = _ := by
            rw [log_mul (by norm_num) (by positivity), log_rpow k0, log_inv]; ring
      have c2 : 1.02 ≤ log k⁻¹ := by
        have d1 : (5 : ℝ) ≤ k⁻¹ := by
          calc (5 : ℝ) = (1 / 5)⁻¹ := by norm_num
            _ ≤ _ := inv_anti₀ k0 u1
        have d2 : log 4 ≤ log k⁻¹ := log_le_log (by norm_num) (le_trans (by norm_num) d1)
        have d3 : log 4 = 2 * log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
        linarith only [d2, d3, FlowChain.log_two_bounds.1]
      linarith only [c1, c2, FlowChain.log_two_bounds.2]
    rw [pow_one] at u3
    calc _ ≤ 2 * g ^ (95 / 100 : ℝ) * (1 + log r) := a1
      _ ≤ 2 * (8 * k ^ (95 / 100 : ℝ)) * (2 * log k⁻¹) := by gcongr
      _ = 32 * log k⁻¹ * k ^ (95 / 100 : ℝ) := by ring
      _ ≤ _ := u3

end PlanarDrift
