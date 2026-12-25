module

public import PlanarDrift.Proofs.Flow.StepThree.Lengths

/-! Helper file for `Flow.StepThree.Stmt`, §7.9: the exponents, the choice of the shorter
length `n = ⌈g_r^{1/3} r⌉`, and the replacement of `Z₀²/(8π²σ³)` by `2 ā_r g_r²`. -/

public section

open Set Filter Topology Real

namespace PlanarDrift.StepThree

/-- The errors, §7.9; the largest one is `Λ g^{127/60}`. -/
lemma eventually_three (C : ℕ) : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), ∀ K : ℝ,
    g ^ (-(1 / 3) : ℝ) / 3 ≤ K → K ≤ 3 * g ^ (-(1 / 3) : ℝ) →
    logs C g * g ^ (49 / 100 : ℝ) + g ^ 3 ≤ g ^ (48 / 100 : ℝ) ∧
    logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 4)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹ +
        (g ^ (49 / 100 : ℝ)) ^ 4 * K⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 5 * K) + 4 * g ^ 3 ≤
      4 * g ^ (211 / 100 : ℝ) := by
  filter_upwards [eventually_term C 3 (2 / 3) (211 / 100) (by norm_num),
    eventually_term C 4 (1 / 3) (211 / 100) (by norm_num),
    eventually_term C 5 (-(1 / 3)) (211 / 100) (by norm_num),
    eventually_term C 2 (4 / 3) (211 / 100) (by norm_num),
    eventually_term C 1 0 (48 / 100) (by norm_num),
    eventually_natPow 4 3 (211 / 100) (by norm_num),
    eventually_natPow 1 3 (48 / 100) (by norm_num),
    eventually_pos] with g e1 e2 e3 e4 e5 e6 e7 hg K hK1 hK2
  have s0 : 0 < g ^ (-(1 / 3) : ℝ) := by positivity
  have hK0 : 0 < K := by linarith
  have s2 : K⁻¹ ≤ 3 * g ^ (1 / 3 : ℝ) := by
    calc K⁻¹ ≤ (g ^ (-(1 / 3) : ℝ) / 3)⁻¹ := inv_anti₀ (by positivity) hK1
      _ = _ := by rw [inv_div, Real.rpow_neg hg.le]; field_simp
  have s3 : (K ^ 2)⁻¹ ≤ 9 * g ^ (2 / 3 : ℝ) := by
    calc (K ^ 2)⁻¹ = K⁻¹ ^ 2 := by rw [inv_pow]
      _ ≤ (3 * g ^ (1 / 3 : ℝ)) ^ 2 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (g ^ (1 / 3 : ℝ)), ← Real.rpow_mul hg.le]; norm_num
  have s5 : (K ^ 4)⁻¹ / 9 ≤ 9 * g ^ (4 / 3 : ℝ) := by
    calc (K ^ 4)⁻¹ / 9 = (K ^ 2)⁻¹ ^ 2 / 9 := by rw [inv_pow, ← pow_mul]
      _ ≤ (9 * g ^ (2 / 3 : ℝ)) ^ 2 / 9 := by gcongr
      _ = 9 * (g ^ (2 / 3 : ℝ)) ^ 2 := by ring
      _ = _ := by rw [← Real.rpow_natCast (g ^ (2 / 3 : ℝ)), ← Real.rpow_mul hg.le]; norm_num
  have s4 : 0 < g ^ (1 / 3 : ℝ) := by positivity
  have t1 := e1 _ s3
  have t2 := e2 K⁻¹ (by linarith)
  have t3 := e3 K (by linarith)
  have t4 := e4 _ s5
  have t5 := e5 1 (by rw [Real.rpow_zero]; norm_num)
  have p1 : 0 < g ^ (211 / 100 : ℝ) := by positivity
  have p2 : 0 < g ^ (48 / 100 : ℝ) := by positivity
  rw [mul_one, pow_one] at t5
  constructor
  · linarith
  · calc _ = 9 * (logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * ((K ^ 4)⁻¹ / 9))) +
          logs C g * ((g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹) +
          logs C g * ((g ^ (49 / 100 : ℝ)) ^ 4 * K⁻¹) +
          logs C g * ((g ^ (49 / 100 : ℝ)) ^ 5 * K) + 4 * g ^ 3 := by ring
      _ ≤ _ := by linarith

/-- The shorter length `n = ⌈g_r^{1/3} r⌉`, §7.9: it is at most `min r R`, and `K = r/n` is of the
order of `g^{-1/3}` for `g = g_n`. -/
lemma exists_length {η Q r R : ℝ} (hη : 0 < η) (hQ : 0 < Q) (hR : 1 ≤ R) (hr1 : 1 ≤ r)
    (hr0 : 1 ≤ coupling η Q r ^ (1 / 3 : ℝ) * r) (hrR : r ≤ coupling η Q R ^ (-(1 / 4) : ℝ) * R)
    (hk : coupling η Q r ≤ 1 / 512) (hkR : 1 * coupling η Q R ^ (1 / 12 : ℝ) ≤ 1 / 2) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ r ∧ (n : ℝ) ≤ R ∧ coupling η Q n ≤ 2 * coupling η Q r ∧
      4 ≤ r / n ∧ coupling η Q n ^ (-(1 / 3) : ℝ) / 3 ≤ r / n ∧
      2 * (r / n) ≤ 3 * coupling η Q n ^ (-(1 / 3) : ℝ) := by
  have k0 := coupling_pos hη hQ r
  have kR := coupling_pos hη hQ R
  set k := coupling η Q r with hkdef
  set t := k ^ (1 / 3 : ℝ) with ht
  have t0 : 0 < t := by positivity
  have t3 : t ^ 3 = k := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul k0.le]; norm_num
  have t2 : t ≤ 1 / 8 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
    rw [t3]; norm_num; linarith
  have hr2 : 0 < r := by linarith
  have n1 : t * r ≤ (⌈t * r⌉₊ : ℝ) := Nat.le_ceil _
  have n2 : (⌈t * r⌉₊ : ℝ) < t * r + 1 := Nat.ceil_lt_add_one (by positivity)
  set n := ⌈t * r⌉₊ with hn
  have n3 : (1 : ℝ) ≤ n := hr0.trans n1
  have n4 : (n : ℝ) ≤ 2 * (t * r) := by linarith
  have n5 : (n : ℝ) ≤ r := by nlinarith
  have n6 : (n : ℝ) ≤ R := by
    by_cases hc : r ≤ R
    · exact n5.trans hc
    · push Not at hc
      have c1 : t ≤ coupling η Q R ^ (1 / 3 : ℝ) := by
        rw [ht]; exact Real.rpow_le_rpow k0.le (coupling_anti hη hQ hc.le) (by norm_num)
      have c2 : coupling η Q R ^ (1 / 3 : ℝ) * coupling η Q R ^ (-(1 / 4) : ℝ) =
          coupling η Q R ^ (1 / 12 : ℝ) := by rw [← Real.rpow_add kR]; norm_num
      calc (n : ℝ) ≤ 2 * (t * r) := n4
        _ ≤ 2 * (coupling η Q R ^ (1 / 3 : ℝ) * (coupling η Q R ^ (-(1 / 4) : ℝ) * R)) := by gcongr
        _ = 2 * coupling η Q R ^ (1 / 12 : ℝ) * R := by rw [← mul_assoc (_ ^ _), c2]; ring
        _ ≤ 1 * R := by gcongr; linarith
        _ = R := one_mul R
  have n0 : (0 : ℝ) < n := by linarith
  have tk : k ^ (-(1 / 3) : ℝ) = t⁻¹ := by rw [ht, Real.rpow_neg k0.le]
  have ti : 0 < t⁻¹ := by positivity
  have K1 : r / n ≤ t⁻¹ := by
    rw [div_le_iff₀ n0, inv_mul_eq_div, le_div_iff₀ t0]; linarith
  have K2 : t⁻¹ / 2 ≤ r / n := by
    rw [le_div_iff₀ n0, div_mul_eq_mul_div, inv_mul_eq_div, div_div, div_le_iff₀ (by positivity)]
    linarith
  have ti8 : 8 ≤ t⁻¹ := by
    calc (8 : ℝ) = (1 / 8)⁻¹ := by norm_num
      _ ≤ _ := inv_anti₀ t0 t2
  have hgk : coupling η Q n ≤ 2 * k := coupling_comparable hη hQ n3 n5 (by linarith) (by
    rw [tk]; linarith)
  have hkg : k ≤ coupling η Q n := coupling_anti hη hQ n5
  have g0 := coupling_pos hη hQ n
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
    have e3 : 2 / 3 * t⁻¹ ≤ 2 ^ (-(1 / 3) : ℝ) * t⁻¹ := by gcongr
    linarith
  exact ⟨n, by exact_mod_cast n3, n5, n6, hgk, by linarith, by linarith, by linarith⟩

/-- `|1/ĝ - 1/k| ≤ C k⁻¹ τ` gives `|ĝ/k - 1| ≤ 2 C τ`. -/
lemma ratio_of_inv {G k B τ : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (hτ : 0 ≤ τ) (h1 : B * τ ≤ 1 / 2)
    (h : |G⁻¹ - k⁻¹| ≤ B * (k⁻¹ * τ)) : |G / k - 1| ≤ 2 * B * τ := by
  have h2 : |k * G⁻¹ - 1| ≤ B * τ := by
    have e : k * G⁻¹ - 1 = k * (G⁻¹ - k⁻¹) := by field_simp
    rw [e, abs_mul, abs_of_pos hk]
    calc k * |G⁻¹ - k⁻¹| ≤ k * (B * (k⁻¹ * τ)) := by gcongr
      _ = _ := by field_simp
  obtain ⟨x, hx⟩ : ∃ x, x = k * G⁻¹ := ⟨_, rfl⟩
  have e : G / k = x⁻¹ := by rw [hx, mul_inv, inv_inv]; ring
  rw [← hx] at h2
  have h3 := abs_le.1 h2
  have hx0 : 1 / 2 ≤ x := by linarith
  have hx1 : 0 < x := by linarith
  have e2 : x⁻¹ - 1 = -(x - 1) / x := by field_simp; ring
  rw [e, e2, abs_div, abs_neg, abs_of_pos hx1, div_le_iff₀ hx1]
  have : 0 ≤ B * τ := by positivity
  nlinarith

/-- The replacement of `Z₀` and `σ`, §7.9: `Z₀²/(8π²σ³) = 2 ā_r g_r² + O(g_r² τ)`, for `Z =
4π a² G + O(kτ)`, `G = k (1 + O(Bτ))` and `σ = a + O(τ)`. -/
lemma replace_strength {k τ a σ G Z B : ℝ} (hk : 0 < k) (hτ1 : τ ≤ 1) (hB : 0 ≤ B)
    (ha : a ∈ Icc (1 / 2 : ℝ) 2) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2)
    (h1 : |4 * π * a ^ 2 * G - Z| ≤ k * τ) (h2 : |a - σ| ≤ τ) (h3 : |G / k - 1| ≤ B * τ) :
    |Z ^ 2 / (8 * π ^ 2 * σ ^ 3) - 2 * a * k ^ 2| ≤
      16 * ((4 * B + 1) * (4 * B + 9) + 24) * (k ^ 2 * τ) := by
  have hπ := Real.pi_gt_three
  have hτ : 0 ≤ τ := (abs_nonneg _).trans h2
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨s1, s2⟩ := hσ
  have hσ0 : 0 < σ := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨h, rfl⟩ : ∃ h, G = k * h := ⟨G / k, by field_simp⟩
  obtain ⟨w, rfl⟩ : ∃ w, Z = 4 * π * k * w := ⟨Z / (4 * π * k), by field_simp⟩
  rw [mul_div_cancel_left₀ h hk.ne'] at h3
  have a4 : a ^ 2 ≤ 4 := by nlinarith
  have f1 : |a ^ 2 * h - w| ≤ τ := by
    have e : 4 * π * a ^ 2 * (k * h) - 4 * π * k * w = k * (4 * π * (a ^ 2 * h - w)) := by ring
    rw [e, abs_mul, abs_of_pos hk] at h1
    have h4 := le_of_mul_le_mul_left h1 hk
    rw [abs_mul, abs_of_pos (by positivity)] at h4
    nlinarith [abs_nonneg (a ^ 2 * h - w)]
  have f2 : |a ^ 2 * (h - 1)| ≤ 4 * (B * τ) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
    gcongr
  have f3 : |w - a ^ 2| ≤ (4 * B + 1) * τ := by
    rw [abs_le] at f1 f2 ⊢
    constructor <;> linarith [f1.1, f1.2, f2.1, f2.2]
  have f4 : |w + a ^ 2| ≤ 4 * B + 9 := by
    have : (4 * B + 1) * τ ≤ (4 * B + 1) * 1 := by gcongr
    rw [abs_le] at f3 ⊢
    constructor <;> linarith [f3.1, f3.2, sq_nonneg a]
  have f5 : |w ^ 2 - a ^ 4| ≤ (4 * B + 1) * τ * (4 * B + 9) := by
    have e : w ^ 2 - a ^ 4 = (w - a ^ 2) * (w + a ^ 2) := by ring
    rw [e, abs_mul]
    gcongr
  have f6 : |a ^ 4 - a * σ ^ 3| ≤ 24 * τ := by
    have e : a ^ 4 - a * σ ^ 3 = a * (a ^ 2 + a * σ + σ ^ 2) * (a - σ) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have : a * (a ^ 2 + a * σ + σ ^ 2) ≤ 2 * (2 ^ 2 + 2 * 2 + 2 ^ 2) := by gcongr
    calc _ ≤ 2 * (2 ^ 2 + 2 * 2 + 2 ^ 2) * τ := by gcongr
      _ = _ := by ring
  have f7 : |w ^ 2 - a * σ ^ 3| ≤ ((4 * B + 1) * (4 * B + 9) + 24) * τ := by
    rw [abs_le] at f5 f6 ⊢
    constructor <;> linarith [f5.1, f5.2, f6.1, f6.2]
  have s3 : 1 / 8 ≤ σ ^ 3 := by
    calc (1 / 8 : ℝ) = (1 / 2) ^ 3 := by norm_num
      _ ≤ _ := by gcongr
  have e : (4 * π * k * w) ^ 2 / (8 * π ^ 2 * σ ^ 3) - 2 * a * k ^ 2 =
      2 * k ^ 2 * (w ^ 2 - a * σ ^ 3) / σ ^ 3 := by
    field_simp
    ring
  rw [e, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * k ^ 2),
    abs_of_pos (by positivity : 0 < σ ^ 3), div_le_iff₀ (by positivity)]
  have p0 : 0 ≤ ((4 * B + 1) * (4 * B + 9) + 24) * τ := by positivity
  calc 2 * k ^ 2 * |w ^ 2 - a * σ ^ 3|
      ≤ 2 * k ^ 2 * (((4 * B + 1) * (4 * B + 9) + 24) * τ) := by gcongr
    _ = 16 * ((4 * B + 1) * (4 * B + 9) + 24) * (k ^ 2 * τ) * (1 / 8) := by ring
    _ ≤ _ := by gcongr

end PlanarDrift.StepThree
