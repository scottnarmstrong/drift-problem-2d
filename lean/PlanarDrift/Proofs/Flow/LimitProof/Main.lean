module

public import PlanarDrift.Proofs.Flow.LimitProof.Real
public import PlanarDrift.Statements.Elliptic.SecondOrder
public import PlanarDrift.Statements.Flow.Limit
public import PlanarDrift.Proofs.Closing.Flow4

/-! Proof of `Flow.Limit.Stmt` (Proposition 4.4, §4.2, proof §7.9) from `Flow.StepThree.Stmt`,
`Flow.Middle.Stmt` and `BC.SmallLengths.Stmt`, with `Flow.Step` and `Flow.Running`. The sums over
the lengths and the gluing of the three ranges are in `LimitProof/Real.lean`. -/

public section

open MeasureTheory Set Filter Topology Real

namespace PlanarDrift

theorem Flow.Limit.proof_of (h1 : Flow.StepThree.Stmt) (h2 : Flow.Middle.Stmt)
    (h3 : BC.SmallLengths.Stmt) : Flow.Limit.Stmt := by
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨C₃, P₁, h1⟩ := h1 μ Q hQ
  obtain ⟨P₂, h2⟩ := h2
  obtain ⟨C₀, c₀, hC₀, hc₀, h3⟩ := h3
  obtain ⟨P₃, h4⟩ := Flow.Step.proof
  obtain ⟨C_R, P₄, h5⟩ := Flow.Running.proof μ Q hQ
  set k := 4 * π / Q with hk
  have hk0 : 0 < k := by positivity
  set C₄ := C₀ * (k + √k ^ 3) with hC₄
  obtain ⟨C, hC⟩ := FlowLimit.limit_bounds C₃ C_R C₄
  refine ⟨C, max (max P₁ P₂) (max P₃ P₄), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨η₁, hη₁, h1⟩ := h1 Cst P hCst hP.1.1
  obtain ⟨η₂, hη₂, h2⟩ := h2 μ Q hQ Cst P hCst hP.1.2
  obtain ⟨η₃, hη₃, h4⟩ := h4 μ Q hQ Cst P hCst hP.2.1
  obtain ⟨η₄, hη₄, h5⟩ := h5 Cst P hCst hP.2.2
  -- `η` small
  have small : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), g ≤ 8⁻¹ ∧ C_R * g ^ (3 / 5 : ℝ) ≤ 1 / 4 ∧
      √k * g ^ (7 / 16 : ℝ) ≤ c₀ :=
    (eventually_le (by norm_num)).and
      ((eventually_const_mul_rpow_le C_R (by norm_num) (by norm_num)).and
        (eventually_const_mul_rpow_le (√k) (by norm_num) hc₀))
  obtain ⟨η₅, hη₅, hst⟩ := exists_eta_of_eventually small hQ0
  refine ⟨min (min η₁ η₂) (min (min η₃ η₄) η₅), by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ hind ahom hlim
  simp only [le_min_iff] at hη
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5⟩ := hη
  set g0 := η ^ 2 * Q / (4 * π) with hg0d
  have hg0 : 0 < g0 := g0_pos hη0 hQ0
  set x₀ := g0⁻¹ with hx₀
  have hx0 : 0 < x₀ := inv_pos.2 hg0
  have coup : ∀ t : ℝ, 1 ≤ t → coupling η Q t = (x₀ + log t)⁻¹ := fun t ht => by
    rw [coupling_eq, max_eq_right ht]
  have coup1 : coupling η Q 1 = g0 := by rw [coup 1 le_rfl, log_one, add_zero, hx₀, inv_inv]
  have hs := hst η ⟨hη0, e5⟩ 1
  rw [coup1] at hs
  obtain ⟨s1, s2, s3⟩ := hs
  have large : 8 ≤ x₀ := by
    rw [hx₀]
    simpa using inv_anti₀ hg0 s1
  have gle : ∀ t : ℝ, 1 ≤ t → coupling η Q t ≤ 1 := fun t _ =>
    (coupling_le_g0 hη0 hQ0 t).trans (s1.trans (by norm_num))
  -- the length `R = r` is admissible
  have adm : ∀ r : ℝ, 1 ≤ r → r ≤ coupling η Q r ^ (-(1 / 4) : ℝ) * r := fun r hr =>
    le_mul_of_one_le_left (by linarith)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (coupling_pos hη0 hQ0 r) (gle r hr)
        (by norm_num))
  have run : ∀ s t : ℝ, 1 ≤ s → s ≤ t →
      |runningDiffusivity μ η t - runningDiffusivity μ η s| ≤
          C_R * coupling η Q s ^ (3 / 5 : ℝ) ∧
        |runningDiffusivity μ η t - 1| ≤ C_R * g0 ^ (3 / 5 : ℝ) := by
    intro s t hs hst'
    have ht := hs.trans hst'
    obtain ⟨-, -, a2, a3⟩ := h5 η ⟨hη0, e4⟩ t ht (hind t ht) s t hs hst' (adm t ht)
    rw [coup1] at a3
    exact ⟨a2, a3⟩
  have bound : ∀ t, 1 ≤ t → runningDiffusivity μ η t ∈ Icc (1 / 2 : ℝ) 2 := fun t ht => by
    have := abs_le.1 ((run 1 t le_rfl ht).2.trans s2)
    constructor <;> linarith [this.1, this.2]
  -- the condition of the steps
  have cond : ∀ t : ℝ, 1 ≤ t → x₀ + log t ≤ t ^ 3 →
      1 ≤ coupling η Q t ^ (1 / 3 : ℝ) * t := by
    intro t ht hc
    have ht0 : 0 ≤ t := by linarith
    have hX : 0 < x₀ + log t := by linarith [log_nonneg ht]
    have e : (t ^ 3) ^ (1 / 3 : ℝ) = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
      norm_num
    have e' : coupling η Q t ^ (1 / 3 : ℝ) * t = (coupling η Q t * t ^ 3) ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (coupling_pos hη0 hQ0 t).le (by positivity), e]
    rw [e']
    refine Real.one_le_rpow ?_ (by norm_num)
    rw [coup t ht, inv_mul_eq_div, one_le_div hX]
    exact hc
  have hyps : FlowLimit.Hyps x₀ C₃ C_R C₄ ahom (runningDiffusivity μ η) := by
    refine ⟨large, bound, hlim, fun s t hs hst' => ?_, fun t t' ht hc htt ht2 => ?_,
      fun t t' ht hc htt ht2 => ?_, fun r r' hr hrr hr' => ?_, fun r hr hr' => ?_⟩
    · rw [← coup s hs]
      exact (run s t hs hst').1
    · rw [← coup t ht]
      exact (h4 η ⟨hη0, e3⟩ t ht (hind t ht) t t' (cond t ht hc) ht (adm t ht) htt ht2
        fun u hu => bound u hu.1).1
    · rw [← coup t ht]
      exact h1 η ⟨hη0, e1⟩ t ht (hind t ht) t t' (cond t ht hc) ht (adm t ht) htt ht2
    · have hκ : 1 ≤ x₀ ^ (1 / 16 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hr1 : 1 ≤ r := hκ.trans hr
      have hr1' : 1 ≤ r' := hr1.trans hrr
      have hX : 0 ≤ x₀ + log r' := by linarith [log_nonneg hr1']
      rw [← coup r' hr1']
      refine h2 η ⟨hη0, e2⟩ 1 le_rfl (hind 1 le_rfl) r r' ?_ hrr ?_
      · rw [coup1, Real.rpow_neg hg0.le, ← Real.inv_rpow hg0.le, ← hx₀]
        exact hr
      · rw [coup r' hr1', Real.rpow_neg (inv_nonneg.2 hX), Real.inv_rpow hX, inv_inv]
        exact hr'
    · -- small lengths
      have hr0 : 0 < r := by linarith
      have hη2 : η ^ 2 = k * g0 := by rw [hk, hg0d]; field_simp
      have hη' : η = √k * g0 ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hk0.le, ← hη2, Real.sqrt_sq hη0.le]
      have hr2 : r ≤ g0 ^ (-(1 / 16) : ℝ) := by
        rwa [Real.rpow_neg hg0.le, ← Real.inv_rpow hg0.le, ← hx₀]
      have hηr : η * r ≤ √k * g0 ^ (7 / 16 : ℝ) := by
        calc η * r ≤ √k * g0 ^ (1 / 2 : ℝ) * g0 ^ (-(1 / 16) : ℝ) := by
              rw [← hη']; gcongr
          _ = _ := by rw [mul_assoc, ← Real.rpow_add hg0]; norm_num
      have h := h3 μ Q η r hQ hη0 hr0 (hηr.trans s3)
      have hcube : (η * r) ^ 3 ≤ √k ^ 3 * g0 := by
        have c1 : (g0 ^ (7 / 16 : ℝ)) ^ 3 ≤ g0 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hg0.le]
          have := Real.rpow_le_rpow_of_exponent_ge hg0 (s1.trans (by norm_num))
            (by norm_num : (1 : ℝ) ≤ 7 / 16 * (3 : ℕ))
          rwa [Real.rpow_one] at this
        calc (η * r) ^ 3 ≤ (√k * g0 ^ (7 / 16 : ℝ)) ^ 3 := by gcongr
          _ = √k ^ 3 * (g0 ^ (7 / 16 : ℝ)) ^ 3 := mul_pow _ _ _
          _ ≤ _ := by gcongr
      refine h.trans ?_
      rw [show C₄ / x₀ = C₀ * (k * g0 + √k ^ 3 * g0) by rw [hx₀, div_inv_eq_mul, hC₄]; ring, hη2]
      gcongr
  obtain ⟨b1, b2⟩ := hC x₀ ahom _ hyps
  refine ⟨fun r hr => ?_, fun r hr hr' => ?_⟩
  · rw [coup r hr]
    exact b1 r hr
  · have hX : 0 ≤ x₀ + log r := by linarith [log_nonneg hr]
    rw [coup r hr] at hr' ⊢
    rw [Real.rpow_neg (inv_nonneg.2 hX), Real.inv_rpow hX, inv_inv] at hr'
    exact b2 r hr ((Real.rpow_le_rpow hx0.le (by linarith [log_nonneg hr]) (by norm_num)).trans hr')

end PlanarDrift
