module

public import PlanarDrift.Statements.Flow.Variance
public import PlanarDrift.Proofs.Flow.AssemblySteps
public import PlanarDrift.Proofs.Flow.Series.Range

/-! Assembly of `Flow.SquareLeading.Stmt`, Step 4 of Proposition 7.14 (§7.10), from the mean square
of the modified field, its comparison with the diffusion, and the propositions "Coupling" and
"Diffusivity" in units of an integer length. -/

public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PlanarDrift.FlowVariance

/-- The replacement of `Z₀/σ` by `q/a`. -/
private lemma abs_replace {Z σ q a δ ζ M : ℝ} (hσ : 1 / 2 ≤ σ) (ha : 1 / 2 ≤ a) (h1 : |q - Z| ≤ δ)
    (h2 : |a - σ| ≤ ζ) (h3 : |Z| ≤ M) :
    |2 * (Z / (4 * π * σ)) - 2 * (a * (q / (4 * π * a ^ 2)))| ≤ δ + M * ζ := by
  have hπ := Real.pi_gt_three
  have hσ0 : 0 < σ := by linarith only [hσ]
  have ha0 : 0 < a := by linarith only [ha]
  have e : 2 * (Z / (4 * π * σ)) - 2 * (a * (q / (4 * π * a ^ 2))) =
      -((q - Z) * (2 * π * a)⁻¹) + Z * (a - σ) * (2 * π * (σ * a))⁻¹ := by
    field_simp
    ring
  have i1 : (2 * π * a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hπ, ha])
  have i2 : (2 * π * (σ * a))⁻¹ ≤ 1 := by
    have : 1 / 4 ≤ σ * a := by nlinarith only [hσ, ha]
    exact inv_le_one_of_one_le₀ (by nlinarith only [hπ, this])
  have hM := (abs_nonneg Z).trans h3
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * π * a)⁻¹)]
    exact (mul_le_of_le_one_right (abs_nonneg _) i1).trans h1
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * π * (σ * a))⁻¹)]
    exact (mul_le_of_le_one_right (by positivity) i2).trans
      (mul_le_mul h3 h2 (abs_nonneg _) hM)

/-- The mean square in units of `s`. -/
private theorem square_of (h1 : Flow.SquareComparison.Stmt) (h2 : Flow.FreeBond.Stmt)
    (h3 : Flow.Coupling.Stmt) (h4 : Flow.Diffusivity.Stmt) (h5 : Flow.ModifiedSquare.Stmt) :
    ∃ (C : ℕ) (N g₀ : ℝ), 0 < g₀ ∧ ∀ g ∈ Ioc 0 g₀, ∀ (ν : Measure Drift) [IsProbabilityMeasure ν]
      (Q a σ : ℝ), IsDriftLaw ν Q → 0 ≤ a → σ ∈ Icc (1 / 2 : ℝ) 2 →
      IsAnchored ν a σ (g ^ (49 / 100 : ℝ)) (g ^ N) → ∃ Z : ℝ,
      |Z| ≤ logs C g * (g ^ (49 / 100 : ℝ)) ^ 2 ∧
      ∀ K : ℝ, 1 ≤ K → K ≤ 3 * g ^ (-(1 / 3) : ℝ) →
        |a ^ 2 * runningStrength ν a K - Z| ≤
          logs C g * ((g ^ (49 / 100 : ℝ)) ^ 3 + (g ^ (49 / 100 : ℝ)) ^ 4 * K) + 2 * g ^ 3 ∧
        |runningDiffusivity ν a K - σ| ≤
          logs C g * (g ^ (49 / 100 : ℝ) + (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2) + 2 * g ^ 2 ∧
        |(K ^ 2)⁻¹ * meanSquare ν a K - 2 * (Z / (4 * π * σ))| ≤
          2 * (logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ +
            (g ^ (49 / 100 : ℝ)) ^ 3 * K)) + 3 * g ^ 3 := by
  obtain ⟨L, N, g₁, hg₁, h1⟩ := h1
  obtain ⟨C₀, h2⟩ := h2
  obtain ⟨C₁, g₂, hg₂, h3⟩ := h3 L
  obtain ⟨C₂, g₃, hg₃, h4⟩ := h4 L
  obtain ⟨C₃, g₄, hg₄, h5⟩ := h5 L
  refine ⟨max C₁ (max C₂ C₃), N, min (1 / 2) (min g₁ (min g₂ (min g₃ g₄))), by positivity,
    fun g hg ν _ Q a σ hν ha hσ hA => ?_⟩
  have hg0 : 0 < g := hg.1
  obtain ⟨g1, ga, gb, gc, gd⟩ : g ≤ 1 / 2 ∧ g ≤ g₁ ∧ g ≤ g₂ ∧ g ≤ g₃ ∧ g ≤ g₄ := by
    simpa only [le_min_iff] using hg.2
  have hg' : g ∈ Ioo (0 : ℝ) 1 := ⟨hg0, by linarith only [g1]⟩
  have m1 : logs C₁ g ≤ logs (max C₁ (max C₂ C₃)) g := FlowSeries.logs_mono hg' (le_max_left _ _)
  have m2 : logs C₂ g ≤ logs (max C₁ (max C₂ C₃)) g :=
    FlowSeries.logs_mono hg' ((le_max_left _ _).trans (le_max_right _ _))
  have m3 : logs C₃ g ≤ logs (max C₁ (max C₂ C₃)) g :=
    FlowSeries.logs_mono hg' ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨ℓ, A, hrange, h1⟩ := h1 g ⟨hg0, ga⟩
  obtain ⟨D, hD, h1⟩ := h1 ν Q a σ hν ha hσ hA
  have hK1 : (1 : ℝ) ≤ 3 * g ^ (-(1 / 3) : ℝ) := by
    have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg'.2.le
      (by norm_num : (-(1 / 3) : ℝ) ≤ 0)
    linarith only [this]
  have hl := (hrange σ hσ 1 ⟨le_rfl, hK1⟩).three_le
  have key (K : ℝ) (a1 : 1 ≤ K) (a2 : K ≤ 3 * g ^ (-(1 / 3) : ℝ)) :
      ∃ R, IsFreeBond σ K ℓ R ∧ IsTwoLengths L g σ K K ℓ A R R := by
    obtain ⟨R, hR⟩ := (h2 σ K ℓ hσ a1 hl).1
    have hr := hrange σ hσ K ⟨a1, a2⟩
    exact ⟨R, hR, hr, hr, le_rfl, by linarith only [a1], hR, hR⟩
  obtain ⟨R₁, -, hR₁⟩ := key 1 le_rfl hK1
  have e0 : 0 ≤ g ^ (49 / 100 : ℝ) := by positivity
  have g3 : 0 ≤ g ^ 3 := by positivity
  refine ⟨leadingStrength ν D, ((h3 g σ 1 1 A ℓ R₁ R₁ D ν Q gb hR₁ hν hD).1).trans
    (mul_le_mul_of_nonneg_right m1 (by positivity)), fun K a1 a2 => ?_⟩
  have hK0 : 0 < K := by linarith only [a1]
  obtain ⟨R, hR, hT⟩ := key K a1 a2
  obtain ⟨c1, c2, c3⟩ := h1 K ⟨a1, a2⟩ R hR
  have d1 := (h3 g σ K K A ℓ R R D ν Q gb hT hν hD).2.1
  have d2 := (h4 g σ K K A ℓ R R D ν Q gc hT hν hD).1
  have d3 := h5 g σ K A ℓ R D ν Q gd hT.range hR hν hD
  have p1 : logs C₁ g * ((g ^ (49 / 100 : ℝ)) ^ 3 + (g ^ (49 / 100 : ℝ)) ^ 4 * K) ≤
      logs (max C₁ (max C₂ C₃)) g * ((g ^ (49 / 100 : ℝ)) ^ 3 + (g ^ (49 / 100 : ℝ)) ^ 4 * K) :=
    mul_le_mul_of_nonneg_right m1 (by positivity)
  have p2 : logs C₂ g * (g ^ (49 / 100 : ℝ) + (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2) ≤
      logs (max C₁ (max C₂ C₃)) g * (g ^ (49 / 100 : ℝ) + (g ^ (49 / 100 : ℝ)) ^ 5 * K ^ 2) :=
    mul_le_mul_of_nonneg_right m2 (by positivity)
  have p3 : logs C₃ g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 3 * K) ≤
      logs (max C₁ (max C₂ C₃)) g *
        ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 3 * K) :=
    mul_le_mul_of_nonneg_right m3 (by positivity)
  have g23 : g ^ 3 ≤ g ^ 2 := pow_le_pow_of_le_one hg0.le hg'.2.le (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · exact (abs_sub_le _ _ _).trans ((add_le_add c1 d1).trans (by linarith only [p1]))
  · exact (abs_sub_le _ _ _).trans ((add_le_add c2 d2).trans (by linarith only [p2, g23]))
  · rw [abs_le] at c3 d3 ⊢
    constructor <;> linarith only [c3.1, c3.2, d3.1, d3.2, p3]

/-- The errors of (7.37) for `g^{-1/16} ≤ K ≤ 3 g^{-1/3}`. -/
private lemma eventually_square (C : ℕ) : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), ∀ K : ℝ,
    g ^ (-(1 / 16) : ℝ) ≤ K → K ≤ 3 * g ^ (-(1 / 3) : ℝ) →
    2 * (logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 3 * K)) +
        3 * g ^ 3 + (g ^ (146 / 100 : ℝ) +
          logs C g * (g ^ (49 / 100 : ℝ)) ^ 2 * g ^ (48 / 100 : ℝ)) ≤
      4 * g ^ (1104 / 1000 : ℝ) := by
  filter_upwards [eventually_term C 2 (1 / 8) (1104 / 1000) (by norm_num),
    eventually_term C 3 (-(1 / 3)) (1104 / 1000) (by norm_num),
    eventually_term C 2 (48 / 100) (1104 / 1000) (by norm_num),
    eventually_natPow 3 3 (1104 / 1000) (by norm_num),
    eventually_const_mul_rpow_le_rpow 1 (by norm_num : (1104 / 1000 : ℝ) < 146 / 100),
    eventually_pos] with g e1 e2 e3 e4 e5 hg K hK hK'
  have s0 : 0 < g ^ (-(1 / 16) : ℝ) := by positivity
  have s1 : ((g ^ (-(1 / 16) : ℝ)) ^ 2)⁻¹ = g ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_neg hg.le]; norm_num
  have s2 : (K ^ 2)⁻¹ ≤ g ^ (1 / 8 : ℝ) := by
    rw [← s1]; exact inv_anti₀ (by positivity) (by gcongr)
  have s3 : 0 < g ^ (1 / 8 : ℝ) := by positivity
  have s4 : 0 < g ^ (-(1 / 3) : ℝ) := by positivity
  have s5 : 0 < g ^ (48 / 100 : ℝ) := by positivity
  have t1 := e1 _ (s2.trans (le_mul_of_one_le_left s3.le (by norm_num)))
  have t2 := e2 K (hK'.trans (by linarith only [s4]))
  have t3 := e3 _ (le_mul_of_one_le_left s5.le (by norm_num))
  have p : 0 < g ^ (1104 / 1000 : ℝ) := by positivity
  rw [mul_add, mul_assoc (logs C g)]
  linarith only [t1, t2, t3, e4, e5, p]

/-- `g^{-1/3}/2 ≥ g^{-1/16}` for small `g`. -/
private lemma eventually_length : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ),
    2 * g ^ (-(1 / 16) : ℝ) ≤ g ^ (-(1 / 3) : ℝ) :=
  eventually_const_mul_rpow_le_rpow 2 (by norm_num)

/-- The choice of the shorter length: `n = ⌈g_r^{1/3} r⌉` or `n = 1`. -/
private theorem exists_length {η Q r : ℝ} (hη : 0 < η) (hQ : 0 < Q) (hr : 1 ≤ r)
    (hr' : coupling η Q r ^ (-(1 / 16) : ℝ) ≤ r) (h1 : coupling η Q r ≤ 1 / 8)
    (h2 : ∀ s, 2 * coupling η Q s ^ (-(1 / 16) : ℝ) ≤ coupling η Q s ^ (-(1 / 3) : ℝ)) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ r ∧ coupling η Q n ≤ 2 * coupling η Q r ∧
      coupling η Q n ^ (-(1 / 16) : ℝ) ≤ r / n ∧ r / n ≤ 3 * coupling η Q n ^ (-(1 / 3) : ℝ) := by
  have k0 := coupling_pos hη hQ r
  have hr0 : 0 < r := by linarith only [hr]
  -- a length with `r/n ≤ g_r^{-1/3}` is in the range
  have upper (n : ℕ) (n1 : 1 ≤ (n : ℝ)) (n2 : (n : ℝ) ≤ r)
      (h : r / n ≤ coupling η Q r ^ (-(1 / 3) : ℝ)) :
      coupling η Q n ≤ 2 * coupling η Q r ∧ r / n ≤ 3 * coupling η Q n ^ (-(1 / 3) : ℝ) := by
    have t0 : 0 < coupling η Q r ^ (-(1 / 3) : ℝ) := by positivity
    have c1 := coupling_comparable hη hQ n1 n2 (by linarith only [h1]) (by linarith only [h, t0])
    refine ⟨c1, ?_⟩
    have g0 := coupling_pos hη hQ n
    have e1 : (2 * coupling η Q r) ^ (-(1 / 3) : ℝ) ≤ coupling η Q n ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos g0 c1 (by norm_num)
    rw [Real.mul_rpow (by norm_num) k0.le] at e1
    have e2 : (1 / 3 : ℝ) ≤ 2 ^ (-(1 / 3) : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 3) : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    have e3 := mul_le_mul_of_nonneg_right e2 t0.le
    linarith only [e1, e3, h]
  set t := coupling η Q r ^ (1 / 3 : ℝ) with ht
  have t0 : 0 < t := by positivity
  have tk : coupling η Q r ^ (-(1 / 3) : ℝ) = t⁻¹ := by rw [ht, Real.rpow_neg k0.le]
  by_cases hc : 1 ≤ t * r
  · have t3 : t ^ 3 = coupling η Q r := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul k0.le]; norm_num
    have t2 : t ≤ 1 / 2 := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
      rw [t3]; norm_num; linarith only [h1]
    have n1 : t * r ≤ ⌈t * r⌉₊ := Nat.le_ceil _
    have n2 : (⌈t * r⌉₊ : ℝ) < t * r + 1 := Nat.ceil_lt_add_one (by positivity)
    have n3 : (1 : ℝ) ≤ ⌈t * r⌉₊ := hc.trans n1
    have n4 : (⌈t * r⌉₊ : ℝ) ≤ 2 * (t * r) := by linarith only [n2, hc]
    have n5 : (⌈t * r⌉₊ : ℝ) ≤ r := by
      have := mul_le_mul_of_nonneg_right t2 hr0.le
      linarith only [n4, this]
    have n0 : (0 : ℝ) < ⌈t * r⌉₊ := by linarith only [n3]
    have K1 : r / ⌈t * r⌉₊ ≤ t⁻¹ := by
      rw [div_le_iff₀ n0, inv_mul_eq_div, le_div_iff₀ t0, mul_comm]; exact n1
    have K2 : t⁻¹ / 2 ≤ r / ⌈t * r⌉₊ := by
      rw [le_div_iff₀ n0, div_mul_eq_mul_div, inv_mul_eq_div, div_div, div_le_iff₀ (by positivity)]
      linarith only [n4]
    obtain ⟨u1, u2⟩ := upper _ n3 n5 (by rw [tk]; exact K1)
    refine ⟨_, by exact_mod_cast n3, n5, u1, ?_, u2⟩
    have g0 := coupling_pos hη hQ ⌈t * r⌉₊
    have G1 : coupling η Q ⌈t * r⌉₊ ^ (-(1 / 3) : ℝ) ≤ t⁻¹ := by
      rw [← tk]
      exact Real.rpow_le_rpow_of_nonpos k0 (coupling_anti hη hQ n5) (by norm_num)
    linarith only [G1, K2, h2 (⌈t * r⌉₊ : ℝ)]
  · push Not at hc
    have K1 : r / ((1 : ℕ) : ℝ) ≤ coupling η Q r ^ (-(1 / 3) : ℝ) := by
      rw [Nat.cast_one, div_one, tk, ← one_div, le_div_iff₀ t0, mul_comm]; exact hc.le
    obtain ⟨u1, u2⟩ := upper 1 (by simp) (by simpa using hr) K1
    refine ⟨1, le_rfl, by simpa using hr, u1, ?_, u2⟩
    rw [Nat.cast_one, div_one]
    refine le_trans ?_ hr'
    exact Real.rpow_le_rpow_of_nonpos k0 (coupling_anti hη hQ hr) (by norm_num)

end PlanarDrift.FlowVariance

namespace PlanarDrift

open FlowVariance in
/-- (7.35) with `ā_r ĝ_r`, Step 4 of p.variance. -/
theorem Flow.SquareLeading.proof_of (h1 : Flow.SquareComparison.Stmt) (h2 : Flow.FreeBond.Stmt)
    (h3 : Flow.Coupling.Stmt) (h4 : Flow.Diffusivity.Stmt) (h5 : Flow.ModifiedSquare.Stmt)
    (h6 : Flow.SquareUnits.Stmt) (h7 : Flow.Anchor.Stmt) (h8 : Flow.Units.Stmt)
    (h9 : Flow.Running.Stmt) : Flow.SquareLeading.Stmt := by
  obtain ⟨C, N, g₀, hg₀, h1⟩ := square_of h1 h2 h3 h4 h5
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  obtain ⟨C₁, P₁, h9⟩ := h9 μ Q hμ
  refine ⟨max P₁ (max 1 (N + 1)), fun Cst P hCst hP => ?_⟩
  obtain ⟨hPa, hPb, hPc⟩ : P₁ ≤ P ∧ 1 ≤ P ∧ N + 1 ≤ P := by simpa only [max_le_iff] using hP
  have hN : N ≤ P - 1 := by linarith only [hPc]
  obtain ⟨η₁, hη₁, h7⟩ := h7 μ Q hμ Cst P hCst hPb
  obtain ⟨η₂, hη₂, h9⟩ := h9 Cst P hCst hPa
  obtain ⟨η₃, hη₃, hs⟩ := exists_eta_of_eventually (((eventually_le (by norm_num :
    (0 : ℝ) < 1 / 8)).and (eventually_le hg₀)).and ((eventually_length.and
    (eventually_values C)).and ((eventually_square C).and
    ((eventually_const_mul_rpow_le C₁ (by norm_num : (0 : ℝ) < 3 / 5)
      (by norm_num : (0 : ℝ) < 1 / 2)).and
    (eventually_const_mul_rpow_le_rpow 32 (by norm_num : (11 / 10 : ℝ) < 1104 / 1000)))))) hQ
  refine ⟨min η₁ (min η₂ η₃), by positivity, fun η hη hI r hr hr' => ?_⟩
  have hη0 : 0 < η := hη.1
  obtain ⟨hηa, hηb, hηc⟩ : η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₃ := by simpa only [le_min_iff] using hη.2
  have hs := hs η ⟨hη0, hηc⟩
  have hr0 : 0 < r := by linarith only [hr]
  have hdiff (t : ℝ) (ht : 1 ≤ t) : runningDiffusivity μ η t ∈ Icc (1 / 2 : ℝ) 2 := by
    have a1 : t ≤ coupling η Q t ^ (-(1 / 4) : ℝ) * t :=
      le_mul_of_one_le_left (by linarith only [ht])
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (coupling_pos hη0 hQ t)
        ((hs t).1.1.trans (by norm_num)) (by norm_num))
    have a2 := (h9 η ⟨hη0, hηb⟩ t ht (hI t ht) t t ht le_rfl a1).2.2.2.trans (hs 1).2.2.2.1
    rw [abs_le] at a2
    constructor <;> linarith only [a2.1, a2.2]
  obtain ⟨n, n1, n2, n3, n4, n5⟩ := exists_length hη0 hQ hr hr' (hs r).1.1 fun s => (hs s).2.1.1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  have g0 := coupling_pos hη0 hQ n
  have k0 := coupling_pos hη0 hQ r
  obtain ⟨hprob, -, hgood, -, hint⟩ := h8 μ Q hμ n hn1
  obtain ⟨hlaw, hval⟩ := hint n rfl
  have hA := isAnchored_dilate hη0.le hn1 hgood
    (h7 η ⟨hη0, hηa⟩ n (hI n hn1) n ⟨hn1, le_rfl⟩) le_rfl
    (Real.rpow_le_rpow_of_exponent_ge g0 ((hs n).1.1.trans (by norm_num)) hN)
  obtain ⟨Z, z1, z2⟩ := h1 _ ⟨g0, (hs n).1.2⟩ (μ.map (Drift.dilate n)) _ (n * η) _ hlaw
    (by positivity) (hdiff n hn1) hA
  have K1 : 1 ≤ r / n := (one_le_div hn0).2 n2
  have K0 : 0 < r / n := by linarith only [K1]
  obtain ⟨z2, z3, z4⟩ := z2 (r / n) K1 n5
  obtain ⟨v1, v2⟩ := (hs n).2.1.2 (r / n) K1 n5
  have v3 := (hs n).2.2.1 (r / n) n4 n5
  obtain ⟨w1, w2⟩ := hval η (r / n) hη0.le K0
  have w3 := h6 μ Q hμ n n1 η (r / n) hη0.le K0
  rw [div_mul_cancel₀ r hn0.ne'] at w1 w2 w3
  rw [w2] at z2
  rw [w1] at z3
  have e1 : ((r / n) ^ 2)⁻¹ * (meanSquare μ η r / (n : ℝ) ^ 2) = meanSquare μ η r / r ^ 2 := by
    field_simp
  rw [w3, e1] at z4
  have a1 := abs_replace (hdiff n hn1).1 (hdiff r hr).1 (z2.trans v1) (z3.trans v2) z1
  have a2 := rpow_le_eight g0 n3 (p := 1104 / 1000) (by norm_num) (by norm_num)
  have a3 := (hs r).2.2.2.2
  have a5 : runningCoupling μ η r =
      η ^ 2 * runningStrength μ η r / (4 * π * runningDiffusivity μ η r ^ 2) := rfl
  rw [← a5] at a1
  have a4 := abs_sub_le (meanSquare μ η r / r ^ 2)
    (2 * (Z / (4 * π * runningDiffusivity μ η n)))
    (2 * (runningDiffusivity μ η r * runningCoupling μ η r))
  exact a4.trans (by linarith only [z4, a1, a2, a3, v3])

end PlanarDrift
