module

public import PlanarDrift.Statements.Flow.Variance
public import PlanarDrift.Statements.Flow.Limit
public import PlanarDrift.Proofs.Flow.AssemblySteps

/-! Assembly of `Flow.Variance.Stmt` (Proposition 7.14, §7.10) for a law on the space of drifts: the
end of Step 4, §7.10, and the reduction of (7.36) to (7.35), §7.10. -/

public section

open MeasureTheory Set Filter Topology Real

namespace PlanarDrift

/-- The arithmetic of the two estimates: `g = g_r`, `t = g_r^{11/10}`, `γ = ĝ_r`, `a = ā_r`,
`h = ahom`; `m` and `v` are the two integrals divided by `r²`. -/
private lemma variance_arith {g t γ a h m v C₁ C₂ : ℝ} (hg0 : 0 < g) (hgt : g ^ 2 ≤ t)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hγ : |γ - g| ≤ C₁ * t)
    (ha : |a - h| ≤ C₂ * g) (ha' : |a - h - 2 * h * g| ≤ C₂ * t) (hm : |m - 2 * (a * γ)| ≤ t)
    (hv : m + v = 4 * a) (ha2 : |a| ≤ 2) :
    |m - 2 * h * g| ≤ (1 + 4 * C₁ + 6 * C₂) * t ∧
      |v - 4 * h * (1 + 3 / 2 * g)| ≤ (1 + 4 * C₁ + 6 * C₂) * t := by
  have t0 : 0 ≤ t := (sq_nonneg g).trans hgt
  have e1 : |a * (γ - g)| ≤ 2 * (C₁ * t) := by
    rw [abs_mul]; exact mul_le_mul ha2 hγ (abs_nonneg _) (by norm_num)
  have e2 : |(a - h) * g| ≤ C₂ * t := by
    rw [abs_mul, abs_of_pos hg0]
    calc |a - h| * g ≤ C₂ * g * g := by gcongr
      _ = C₂ * g ^ 2 := by ring
      _ ≤ _ := by gcongr
  have p1 : 0 ≤ C₁ * t := by positivity
  have p2 : 0 ≤ C₂ * t := by positivity
  rw [abs_le] at e1 e2 hm ha' ⊢
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith only [e1.1, e1.2, e2.1, e2.2, hm.1, hm.2, p1, p2, t0]
  · linarith only [e1.1, e1.2, e2.1, e2.2, hm.1, hm.2, p1, p2, t0]
  · linarith only [e1.1, e1.2, e2.1, e2.2, hm.1, hm.2, ha'.1, ha'.2, hv, p1, p2, t0]
  · linarith only [e1.1, e1.2, e2.1, e2.2, hm.1, hm.2, ha'.1, ha'.2, hv, p1, p2, t0]

/-- `ĝ_r - g_r`, from the difference of the inverses. -/
private lemma sub_of_inv {g γ s C : ℝ} (hg : 0 < g) (hs : g * s = g ^ (1 / 10 : ℝ))
    (h : |γ⁻¹ - g⁻¹| ≤ C * s) (hC : C * g ^ (1 / 10 : ℝ) ≤ 1 / 2) :
    |γ - g| ≤ 2 * C * (g * g ^ (1 / 10 : ℝ)) := by
  have p : 0 < g ^ (1 / 10 : ℝ) := by positivity
  have hC0 : 0 ≤ C := by
    have s0 : 0 < s := (mul_pos_iff_of_pos_left hg).1 (hs ▸ p)
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) s0
  have h1 : |g * γ⁻¹ - 1| ≤ C * g ^ (1 / 10 : ℝ) := by
    have : g * γ⁻¹ - 1 = g * (γ⁻¹ - g⁻¹) := by field_simp
    rw [this, abs_mul, abs_of_pos hg, ← hs]
    calc g * |γ⁻¹ - g⁻¹| ≤ g * (C * s) := by gcongr
      _ = _ := by ring
  have h2 : 1 / 2 ≤ g * γ⁻¹ := by have := (abs_le.1 h1).1; linarith only [this, hC]
  have hγ : 0 < γ := by
    have : 0 < γ⁻¹ := (mul_pos_iff_of_pos_left hg).1 (by linarith only [h2])
    exact inv_pos.1 this
  have h3 : γ ≤ 2 * g := by
    rw [← div_eq_mul_inv, le_div_iff₀ hγ] at h2; linarith only [h2]
  have h4 : γ - g = -(γ * (g * γ⁻¹ - 1)) := by field_simp; ring
  rw [h4, abs_neg, abs_mul, abs_of_pos hγ]
  calc γ * |g * γ⁻¹ - 1| ≤ 2 * g * (C * g ^ (1 / 10 : ℝ)) := by gcongr
    _ = _ := by ring

/-- **Proposition 7.14** for a law on the space of drifts. -/
theorem Flow.Variance.proof_of (h1 : Flow.SquareLeading.Stmt) (h2 : Flow.VarianceSplit.Stmt)
    (h3 : Flow.Running.Stmt) (h4 : Flow.Limit.Stmt) : Flow.Variance.Stmt := by
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨P₁, h1⟩ := h1 μ Q hμ
  obtain ⟨C₁, P₂, h3⟩ := h3 μ Q hμ
  obtain ⟨C₂, P₃, h4⟩ := h4 μ Q hμ
  refine ⟨1 + 4 * (2 * |C₁|) + 6 * |C₂|, max P₁ (max P₂ P₃), fun Cst P hCst hP => ?_⟩
  obtain ⟨hP1, hP2, hP3⟩ : P₁ ≤ P ∧ P₂ ≤ P ∧ P₃ ≤ P := by simpa only [max_le_iff] using hP
  obtain ⟨η₁, hη₁, h1⟩ := h1 Cst P hCst hP1
  obtain ⟨η₂, hη₂, h3⟩ := h3 Cst P hCst hP2
  obtain ⟨η₃, hη₃, h4⟩ := h4 Cst P hCst hP3
  obtain ⟨η₄, hη₄, hs⟩ := exists_eta_of_eventually ((eventually_le one_pos).and
    ((eventually_const_mul_rpow_le |C₁| (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (0 : ℝ) < 1 / 2)).and
    (eventually_const_mul_rpow_le |C₁| (by norm_num : (0 : ℝ) < 3 / 5)
      (by norm_num : (0 : ℝ) < 1 / 2)))) hQ
  refine ⟨min η₁ (min η₂ (min η₃ η₄)), by positivity, fun η hη hI ahom hlim r hr hr' => ?_⟩
  have hη0 : 0 < η := hη.1
  obtain ⟨ha, hb, hc, hd⟩ : η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₃ ∧ η ≤ η₄ := by
    simpa only [le_min_iff] using hη.2
  have hs := hs η ⟨hη0, hd⟩
  have run (t : ℝ) (ht : 1 ≤ t) := h3 η ⟨hη0, hb⟩ t ht (hI t ht) t t ht le_rfl
    (le_mul_of_one_le_left (by linarith only [ht]) (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (coupling_pos hη0 hQ t) (hs t).1 (by norm_num)))
  have hval (t : ℝ) (ht : 1 ≤ t) : runningDiffusivity μ η t ∈ Icc (1 / 2 : ℝ) 2 := by
    have a1 := (run t ht).2.2.2
    have a2 := (hs 1).2.2
    have a3 : C₁ * coupling η Q 1 ^ (3 / 5 : ℝ) ≤ |C₁| * coupling η Q 1 ^ (3 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (coupling_pos hη0 hQ 1).le _)
    rw [abs_le] at a1
    constructor <;> linarith only [a1.1, a1.2, a2, a3]
  have g0 := coupling_pos hη0 hQ r
  have g1 := (hs r).1
  have hr0 : 0 < r := by linarith only [hr]
  have hpow : coupling η Q r ^ (11 / 10 : ℝ) = coupling η Q r * coupling η Q r ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_one_add' g0.le (by norm_num)]; norm_num
  have t0 : 0 < coupling η Q r ^ (11 / 10 : ℝ) := by positivity
  have k1 : |runningCoupling μ η r - coupling η Q r| ≤
      2 * |C₁| * coupling η Q r ^ (11 / 10 : ℝ) := by
    rw [hpow]
    refine sub_of_inv g0 (s := coupling η Q r ^ (-(9 / 10) : ℝ)) ?_ ?_ (hs r).2.1
    · rw [← Real.rpow_one_add' g0.le (by norm_num)]; norm_num
    · refine (run r hr).2.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  obtain ⟨l1, l2⟩ := h4 η ⟨hη0, hc⟩ hI ahom hlim
  have k2 := (l1 r hr).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) g0.le)
  have k3 := (l2 r hr hr').trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) t0.le)
  have k4 := h1 η ⟨hη0, ha⟩ hI r hr hr'
  have k5 := (h2 μ η r hη0.le hr0).2
  have k6 : coupling η Q r ^ 2 ≤ coupling η Q r ^ (11 / 10 : ℝ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge g0 g1 (by norm_num)
  obtain ⟨c1, c2⟩ := variance_arith (v := meanVariance μ η r / r ^ 2) g0 k6
    (by positivity) (abs_nonneg C₂) k1 k2 k3 k4
    (by rw [← add_div, k5]; field_simp)
    (abs_le.2 ⟨by linarith only [(hval r hr).1], (hval r hr).2⟩)
  have scale {x y z : ℝ} (h : |x / r ^ 2 - y| ≤ z) : |x - y * r ^ 2| ≤ z * r ^ 2 := by
    have e : x - y * r ^ 2 = (x / r ^ 2 - y) * r ^ 2 := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2)]
    gcongr
  refine ⟨scale c1, ?_⟩
  convert scale c2 using 3
  ring

end PlanarDrift
