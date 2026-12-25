module

public import PlanarDrift.Proofs.Flow.AssemblySteps
public import PlanarDrift.Statements.Flow.FourStep

/-! Helper file for `Flow.StepThree.Stmt` and `Flow.Middle.Stmt` (§7.9): the
propositions "Comparison", "Coupling" and "Diffusivity", for the diffusion
in units of an integer length `n`. The model is `Proofs/Flow/AssemblyTwoLengths.lean`. -/

public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PlanarDrift.StepThree

/-- The change of units with the hypothesis (7.6), in units of an integer length `n ≤ R`. -/
theorem exists_units (h5 : Flow.Anchor.Stmt) (h6 : Flow.Units.Stmt) (N : ℝ) {g₀ : ℝ}
    (hg₀ : 0 < g₀) :
    ∃ P₀ : ℝ, ∀ (μ : Measure Drift) [IsProbabilityMeasure μ] (Q : ℝ), IsDriftLaw μ Q →
      ∀ Cst P : ℝ, 1 ≤ Cst → P₀ ≤ P → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ R : ℝ,
        Induction μ Q η Cst P R → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ R →
          runningDiffusivity μ η n ∈ Icc (1 / 2 : ℝ) 2 →
          coupling η Q n ∈ Ioc 0 g₀ ∧ ∃ (ν : Measure Drift) (Q' a : ℝ), IsProbabilityMeasure ν ∧
            IsDriftLaw ν Q' ∧ 0 ≤ a ∧ IsAnchored ν a (runningDiffusivity μ η n)
              (coupling η Q n ^ (49 / 100 : ℝ)) (coupling η Q n ^ N) ∧
            ∀ K : ℝ, 0 < K → runningDiffusivity ν a K = runningDiffusivity μ η (K * n) ∧
              a ^ 2 * runningStrength ν a K = η ^ 2 * runningStrength μ η (K * n) := by
  refine ⟨max 1 (N + 1), fun μ _ Q hμ Cst P hCst hP => ?_⟩
  obtain ⟨η₁, hη₁, h5⟩ := h5 μ Q hμ Cst P hCst ((le_max_left _ _).trans hP)
  have hN : N ≤ P - 1 := by linarith only [(le_max_right 1 (N + 1)).trans hP]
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
  exact ⟨⟨g0, g2⟩, _, _, n * η, hprob, hlaw, by positivity, hA, fun K hK => hval η K hη0.le hK⟩

lemma one_le_range {g : ℝ} (h0 : 0 < g) (h1 : g ≤ 1) : 1 ≤ 3 * g ^ (-(1 / 3) : ℝ) := by
  have : 1 ≤ g ^ (-(1 / 3) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (by norm_num)
  linarith

/-- The difference of `ā` between two lengths, with the sharp form of the proposition
"Diffusivity". -/
theorem sharp_of (h1 : Flow.Comparison.Stmt) (h2 : Flow.FreeBond.Stmt)
    (h4 : Flow.DiffusivitySharp.Stmt) :
    ∃ (C : ℕ) (N g₀ : ℝ), 0 < g₀ ∧ ∀ g ∈ Ioc 0 g₀, ∀ (ν : Measure Drift) [IsProbabilityMeasure ν]
      (Q a σ : ℝ), IsDriftLaw ν Q → 0 ≤ a → σ ∈ Icc (1 / 2 : ℝ) 2 →
      IsAnchored ν a σ (g ^ (49 / 100 : ℝ)) (g ^ N) →
      ∀ K K' : ℝ, 1 ≤ K → K ≤ K' → K' ≤ 2 * K → K' ≤ 3 * g ^ (-(1 / 3) : ℝ) →
        |runningDiffusivity ν a K' - runningDiffusivity ν a K| ≤
          logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 2)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 4) +
            2 * g ^ 3 := by
  obtain ⟨L, N, g₁, hg₁, h1⟩ := h1
  obtain ⟨C₀, h2⟩ := h2
  obtain ⟨C, g₂, hg₂, h4⟩ := h4 L
  refine ⟨C, N, min 1 (min g₁ g₂), by positivity, fun g hg ν _ Q a σ hν ha hσ hA => ?_⟩
  have hg0 : 0 < g := hg.1
  have g1 : g ≤ 1 := hg.2.trans (min_le_left _ _)
  have ga : g ≤ g₁ := hg.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have gb : g ≤ g₂ := hg.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ℓ, A, hrange, h1⟩ := h1 g ⟨hg0, ga⟩
  obtain ⟨D, hD, h1⟩ := h1 ν Q a σ hν ha hσ hA
  have hl := (hrange σ hσ 1 ⟨le_rfl, one_le_range hg0 g1⟩).three_le
  intro K K' a1 a2 a3 a4
  obtain ⟨R, hR⟩ := (h2 σ K ℓ hσ a1 hl).1
  obtain ⟨R', hR'⟩ := (h2 σ K' ℓ hσ (a1.trans a2) hl).1
  have d := (h4 g σ K K' A ℓ R R' D ν Q gb ⟨hrange σ hσ K ⟨a1, a2.trans a4⟩,
    hrange σ hσ K' ⟨a1.trans a2, a4⟩, a2, a3, hR, hR'⟩ hν hD).2
  have e := (h1 K ⟨a1, a2.trans a4⟩ R hR).2
  have f := (h1 K' ⟨a1.trans a2, a4⟩ R' hR').2
  rw [abs_le] at d e f ⊢
  constructor <;> linarith only [d.1, d.2, e.1, e.2, f.1, f.2]

/-- The values and the combination of three lengths of `ā` in the range `4 ≤ K ≤ 3 g^{-1/3}`, with
the leading strength `Z`. -/
@[expose] def ThreeLengths (C : ℕ) (g σ : ℝ) (q d : ℝ → ℝ) (Z : ℝ) : Prop :=
  ∀ K K' : ℝ, 4 ≤ K → K ≤ K' → K' ≤ 2 * K → K' ≤ 3 * g ^ (-(1 / 3) : ℝ) →
    |q K - Z| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 3 + (g ^ (49 / 100 : ℝ)) ^ 4 * K) + 2 * g ^ 3 ∧
    |d K - σ| ≤ logs C g * g ^ (49 / 100 : ℝ) + g ^ 3 ∧
    |three d K' - three d K + 9 / 16 * (Z ^ 2 / (8 * π ^ 2 * σ ^ 3)) * log (K' / K)| ≤
      logs C g * ((g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 4)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹ +
        (g ^ (49 / 100 : ℝ)) ^ 4 * K⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 5 * K) + 4 * g ^ 3

lemma three_close {d e : ℝ → ℝ} {t δ : ℝ} (h1 : |d t - e t| ≤ δ) (h2 : |d (t / 2) - e (t / 2)| ≤ δ)
    (h3 : |d (t / 4) - e (t / 4)| ≤ δ) : |three d t - three e t| ≤ 2 * δ := by
  simp only [three, smul_eq_mul]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem threeLengths_of (h1 : Flow.Comparison.Stmt) (h2 : Flow.FreeBond.Stmt)
    (h3 : Flow.Coupling.Stmt) (h4 : Flow.DiffusivitySharp.Stmt) (h5 : Flow.DiffusivityThree.Stmt) :
    ∃ (C : ℕ) (N g₀ : ℝ), 0 < g₀ ∧ ∀ g ∈ Ioc 0 g₀, ∀ (ν : Measure Drift) [IsProbabilityMeasure ν]
      (Q a σ : ℝ), IsDriftLaw ν Q → 0 ≤ a → σ ∈ Icc (1 / 2 : ℝ) 2 →
      IsAnchored ν a σ (g ^ (49 / 100 : ℝ)) (g ^ N) →
      ∃ Z, ThreeLengths C g σ (fun K => a ^ 2 * runningStrength ν a K)
        (runningDiffusivity ν a) Z := by
  obtain ⟨L, N, g₁, hg₁, h1⟩ := h1
  obtain ⟨C₀, h2⟩ := h2
  obtain ⟨C₁, g₂, hg₂, h3⟩ := h3 L
  obtain ⟨C₂, g₃, hg₃, h4⟩ := h4 L
  obtain ⟨C₃, g₄, hg₄, h5⟩ := h5 L
  refine ⟨max C₁ (max C₂ C₃), N, min 1 (min g₁ (min g₂ (min g₃ g₄))), by positivity,
    fun g hg ν _ Q a σ hν ha hσ hA => ?_⟩
  have hg0 : 0 < g := hg.1
  obtain ⟨g1, ga, gb, gc, gd⟩ : g ≤ 1 ∧ g ≤ g₁ ∧ g ≤ g₂ ∧ g ≤ g₃ ∧ g ≤ g₄ := by
    simpa only [le_min_iff] using hg.2
  have hl : 0 ≤ log g⁻¹ := log_nonneg ((one_le_inv₀ hg0).2 g1)
  have mono : ∀ C C' : ℕ, C ≤ C' → logs C g ≤ logs C' g := fun C C' h => by
    unfold logs
    exact mul_le_mul (Nat.cast_le.2 h) (pow_le_pow_right₀ (le_add_of_nonneg_right hl) h)
      (pow_nonneg (add_nonneg zero_le_one hl) _) (Nat.cast_nonneg _)
  have m1 := mono _ _ (le_max_left C₁ (max C₂ C₃))
  have m2 := mono _ _ ((le_max_left C₂ C₃).trans (le_max_right C₁ _))
  have m3 := mono _ _ ((le_max_right C₂ C₃).trans (le_max_right C₁ _))
  obtain ⟨ℓ, A, hrange, h1⟩ := h1 g ⟨hg0, ga⟩
  obtain ⟨D, hD, h1⟩ := h1 ν Q a σ hν ha hσ hA
  have hl3 := (hrange σ hσ 1 ⟨le_rfl, one_le_range hg0 g1⟩).three_le
  have hfree : ∀ k : ℝ, ∃ R, 1 ≤ k → IsFreeBond σ k ℓ R := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨R, hR⟩ := (h2 σ k ℓ hσ hk hl3).1
      exact ⟨R, fun _ => hR⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose R hR using hfree
  refine ⟨leadingStrength ν D, fun K K' a1 a2 a3 a4 => ?_⟩
  have b1 : 1 ≤ K := le_trans (by norm_num) a1
  have b2 : 1 ≤ K' := b1.trans a2
  have r1 := hrange σ hσ K ⟨b1, a2.trans a4⟩
  have r2 := hrange σ hσ K' ⟨b2, a4⟩
  have hK0 : 0 < K := zero_lt_one.trans_le b1
  have two : IsTwoLengths L g σ K K' ℓ A (R K) (R K') := ⟨r1, r2, a2, a3, hR K b1, hR K' b2⟩
  have c1 := (h3 g σ K K' A ℓ (R K) (R K') D ν Q gb two hν hD).2.1
  have c2 := (h4 g σ K K' A ℓ (R K) (R K') D ν Q gc two hν hD).1
  have c3 := h5 g σ K K' A ℓ R D ν Q gd ⟨r1, r2, a1, a2, a3, hR⟩ hν hD
  have cmp : ∀ k : ℝ, 1 ≤ k → k ≤ K' → _ := fun k k1 k2 => h1 k ⟨k1, k2.trans a4⟩ (R k) (hR k k1)
  have e := cmp K b1 a2
  have t1 := three_close (d := runningDiffusivity ν a)
    (e := fun k => modifiedDiffusivity ν σ k (R k) D) (t := K) (cmp K b1 a2).2
    (cmp (K / 2) (by linarith only [a1]) (by linarith only [a2, hK0])).2
    (cmp (K / 4) (by linarith only [a1]) (by linarith only [a2, hK0])).2
  have t2 := three_close (d := runningDiffusivity ν a)
    (e := fun k => modifiedDiffusivity ν σ k (R k) D) (t := K') (cmp K' b2 le_rfl).2
    (cmp (K' / 2) (by linarith only [a1, a2]) (by linarith only [a1, a2])).2
    (cmp (K' / 4) (by linarith only [a1, a2]) (by linarith only [a1, a2])).2
  have n1 : 0 ≤ (g ^ (49 / 100 : ℝ)) ^ 3 + (g ^ (49 / 100 : ℝ)) ^ 4 * K := by positivity
  have n2 : 0 ≤ g ^ (49 / 100 : ℝ) := by positivity
  have n3 : 0 ≤ (g ^ (49 / 100 : ℝ)) ^ 2 * (K ^ 4)⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 3 * (K ^ 2)⁻¹ +
        (g ^ (49 / 100 : ℝ)) ^ 4 * K⁻¹ + (g ^ (49 / 100 : ℝ)) ^ 5 * K := by positivity
  have c1' := c1.trans (add_le_add_left (mul_le_mul_of_nonneg_right m1 n1) _)
  have c2' := c2.trans (mul_le_mul_of_nonneg_right m2 n2)
  have c3' := c3.trans (mul_le_mul_of_nonneg_right m3 n3)
  obtain ⟨e1, e2⟩ := e
  refine ⟨(abs_sub_le _ _ _).trans ((add_le_add e1 c1').trans_eq (by ring)),
    (abs_sub_le _ _ _).trans ((add_le_add e2 c2').trans_eq (add_comm _ _)), ?_⟩
  rw [abs_le] at c3' t1 t2 ⊢
  constructor <;> linarith only [c3'.1, c3'.2, t1.1, t1.2, t2.1, t2.2]

end PlanarDrift.StepThree
