module

public import PlanarDrift.Proofs.Bg.Elementary.LatticePartition
public import PlanarDrift.Proofs.Sharp.Basic
public import PlanarDrift.Statements.Sharp.Rate

/-! Assembly of `Sharp.Dyadic`, (13.8) along the powers of two, §13.3: from Lemma 13.1,
Lemma 13.2 and the asymptotics of `D_r`, `g_r` and `σ`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Laplacian

namespace PlanarDrift

open SharpBasic (tendsto_two_pow)

theorem rateSize_nonneg (R : ℝ) : 0 ≤ rateSize R := Real.sqrt_nonneg _

theorem eventually_rateSize_pos : ∀ᶠ R : ℝ in atTop, 0 < rateSize R := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with R hR
  exact Real.sqrt_pos.2 (div_pos (Real.log_pos hR) (by linarith))

/-- The bounds for one realization. `s`, `D`, `G`, `σ` are the sum `S_r(φ)`, `D_r`, `g_r^{1/2}` and
`ā_{r₀}` along the powers of two. -/
theorem sharp_dyadic_real {s D G σ : ℕ → ℝ} {ahom A : ℝ} (hh : 0 < ahom) (hA : 0 ≤ A)
    (hD : Tendsto (fun n : ℕ => D n / rateSize (2 ^ n)) atTop (𝓝 1))
    (hG : Tendsto (fun n : ℕ => G n / rateSize (2 ^ n)) atTop (𝓝 0))
    (hσ : Tendsto σ atTop (𝓝 ahom))
    (hs : limsup (fun n : ℕ => ENNReal.ofReal (|s n| / D n)) atTop = ENNReal.ofReal (A * ahom))
    {ε : ℝ} (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧
      (∀ᶠ n : ℕ in atTop, ∀ I : ℝ, |σ n * I - s n| ≤ κ * G n →
        |I| ≤ (A + ε) * rateSize (2 ^ n)) ∧
      ∃ᶠ n : ℕ in atTop, ∀ I : ℝ, |σ n * I - s n| ≤ κ * G n →
        (A - ε) * rateSize (2 ^ n) ≤ |I| := by
  have hρ := tendsto_two_pow.eventually eventually_rateSize_pos
  have hσ0 := hσ.eventually_const_lt hh
  have hD0 := hD.eventually_const_lt one_pos
  set κ := ε * ahom / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨κ, hκ0, ?_, ?_⟩
  · have h1 : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (|s n| / D n) < ENNReal.ofReal (A * ahom + κ) :=
      eventually_lt_of_limsup_lt (by
        rw [hs]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    have h2 : Tendsto (fun n : ℕ => ((A * ahom + κ) * (D n / rateSize (2 ^ n)) +
        κ * (G n / rateSize (2 ^ n))) / σ n) atTop (𝓝 (((A * ahom + κ) * 1 + κ * 0) / ahom)) :=
      ((hD.const_mul _).add (hG.const_mul _)).div hσ hh.ne'
    have h3 : ((A * ahom + κ) * 1 + κ * 0) / ahom < A + ε := by
      rw [div_lt_iff₀ hh, hκ]; nlinarith [mul_pos hε hh]
    filter_upwards [h1, h2.eventually_lt_const h3, hρ, hσ0, hD0] with n a1 a2 a3 a4 a5 I hI
    have b1 : 0 < D n := by
      have := mul_pos a5 a3
      rwa [div_mul_cancel₀ _ a3.ne'] at this
    have b2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 a1
    rw [div_lt_iff₀ b1] at b2
    have b3 : σ n * |I| ≤ |s n| + κ * G n := by
      have := abs_sub_abs_le_abs_sub (σ n * I) (s n)
      rw [abs_mul, abs_of_pos a4] at this
      linarith
    rw [div_lt_iff₀ a4] at a2
    have b4 := mul_lt_mul_of_pos_right a2 a3
    have b5 : ((A * ahom + κ) * (D n / rateSize (2 ^ n)) + κ * (G n / rateSize (2 ^ n))) *
        rateSize (2 ^ n) = (A * ahom + κ) * D n + κ * G n := by
      field_simp
    rw [b5] at b4
    refine le_of_mul_le_mul_left (b3.trans ?_) a4
    nlinarith
  · rcases hA.eq_or_lt with rfl | hA0
    · refine (hρ.mono fun n hn I _ => ?_).frequently
      nlinarith [abs_nonneg I, mul_pos hε hn]
    have h1 : ∃ᶠ n : ℕ in atTop, ENNReal.ofReal (A * ahom - κ) < ENNReal.ofReal (|s n| / D n) :=
      frequently_lt_of_lt_limsup (by isBoundedDefault) (by
        rw [hs]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    have h2 : Tendsto (fun n : ℕ => ((A * ahom - κ) * (D n / rateSize (2 ^ n)) -
        κ * (G n / rateSize (2 ^ n))) / σ n) atTop (𝓝 (((A * ahom - κ) * 1 - κ * 0) / ahom)) :=
      ((hD.const_mul _).sub (hG.const_mul _)).div hσ hh.ne'
    have h3 : A - ε < ((A * ahom - κ) * 1 - κ * 0) / ahom := by
      rw [lt_div_iff₀ hh, hκ]; nlinarith [mul_pos hε hh]
    refine (h1.and_eventually ((h2.eventually_const_lt h3).and (hρ.and (hσ0.and hD0)))).mono ?_
    rintro n ⟨a1, a2, a3, a4, a5⟩ I hI
    have b1 : 0 < D n := by
      have := mul_pos a5 a3
      rwa [div_mul_cancel₀ _ a3.ne'] at this
    have b2 : A * ahom - κ < |s n| / D n := by
      by_contra h
      exact absurd (ENNReal.ofReal_le_ofReal (not_lt.1 h)) (not_le.2 a1)
    rw [lt_div_iff₀ b1] at b2
    have b3 : |s n| - κ * G n ≤ σ n * |I| := by
      have := abs_sub_abs_le_abs_sub (s n) (σ n * I)
      rw [abs_mul, abs_of_pos a4, abs_sub_comm] at this
      linarith
    rw [lt_div_iff₀ a4] at a2
    have b4 := mul_lt_mul_of_pos_right a2 a3
    have b5 : ((A * ahom - κ) * (D n / rateSize (2 ^ n)) - κ * (G n / rateSize (2 ^ n))) *
        rateSize (2 ^ n) = (A * ahom - κ) * D n - κ * G n := by
      field_simp
    rw [b5] at b4
    refine le_of_mul_le_mul_left (le_trans ?_ b3) a4
    nlinarith

theorem Sharp.Dyadic.proof_of (hT : Sharp.Test.Stmt) (hI : Sharp.Iterated.Stmt)
    (hN : Sharp.RateNumbers.Stmt) : Sharp.Dyadic.Stmt := by
  intro μ hμ Q hQ
  obtain ⟨ω, hω1, hω2, hω3, -⟩ := Bg.LatticePartition.proof
  have hω : IsLatticeProfile ω := ⟨hω1, hω2, hω3⟩
  obtain ⟨A₁, hT⟩ := hT ω hω μ Q hQ
  obtain ⟨A₂, hI⟩ := hI ω hω μ Q hQ
  obtain ⟨P₁, hT⟩ := hT (max A₁ A₂) (le_max_left _ _)
  obtain ⟨P₂, hI⟩ := hI (max A₁ A₂) (le_max_right _ _)
  refine ⟨max P₁ P₂, fun Cst P hC hP => ?_⟩
  obtain ⟨η₁, hη₁, hT⟩ := hT Cst P hC ((le_max_left _ _).trans hP)
  obtain ⟨η₂, hη₂, hI⟩ := hI Cst P hC ((le_max_right _ _).trans hP)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη hind ahom hh hlim V φ M hV hVb hφ => ?_⟩
  obtain ⟨n1, n2, n3⟩ := hN μ Q η (max A₁ A₂) Cst P hQ.nondegenerate hη.1 _ rfl
  replace n3 := n3 ahom hlim
  have hφ' : IsTest univ φ := ⟨hφ.contDiff, hφ.compact, subset_univ _⟩
  filter_upwards [hT η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ hind V φ (2 * |M|) hV hVb hφ,
    hI η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ hind ahom hlim φ hφ'] with b h1 h2
  rw [show √(8 * Real.pi) * ahom * √(∫ x, φ x ^ 2) = √(8 * Real.pi) * √(∫ x, φ x ^ 2) * ahom by
    ring] at h2
  -- the hypothesis of Lemma 13.1
  have h3 : ∀ᶠ n : ℕ in atTop, M * rateSize (2 ^ n) ≤
      2 * |M| * (⟨μ, hμ, Q, η, max A₁ A₂, Cst, P, 2 ^ n⟩ : Scales).D := by
    filter_upwards [n1.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num),
      tendsto_two_pow.eventually eventually_rateSize_pos] with n a1 a2
    rw [lt_div_iff₀ a2] at a1
    have := mul_le_mul_of_nonneg_left a1.le (show 0 ≤ 2 * |M| by positivity)
    have := mul_le_mul_of_nonneg_right (le_abs_self M) a2.le
    linarith
  have hA : 0 ≤ √(8 * Real.pi) * √(∫ x, φ x ^ 2) := by positivity
  constructor
  · intro ε hε
    obtain ⟨κ, hκ, a1, -⟩ := sharp_dyadic_real hh hA n1 n2 n3 h2 hε
    filter_upwards [a1, h1 κ hκ, h3] with n a1 a2 a3 u p hu hM
    exact a1 _ (a2 u p hu (hM.trans (ENNReal.ofReal_le_ofReal a3)))
  · intro ε hε
    obtain ⟨κ, hκ, -, a1⟩ := sharp_dyadic_real hh hA n1 n2 n3 h2 hε
    refine (a1.and_eventually ((h1 κ hκ).and h3)).mono ?_
    rintro n ⟨a1, a2, a3⟩ u p hu hM
    exact a1 _ (a2 u p hu (hM.trans (ENNReal.ofReal_le_ofReal a3)))

end PlanarDrift
