module

public import PlanarDrift.Proofs.Sharp.Basic
public import PlanarDrift.Proofs.Sharp.Iterated.Frame
public import PlanarDrift.Proofs.Sharp.Iterated.Power
public import PlanarDrift.Statements.Sharp.Iterated

/-! The upper bound in the law of the iterated logarithm, §13.2: the assembly of
`Sharp.IteratedUpper`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace PlanarDrift

namespace SharpIterated

/-- `λ v = α √2 (v² / g)^{1/2} D` for `λ = α (2 log g⁻¹)^{1/2}`. -/
lemma level_eq {g v : ℝ} (hg : 0 < g) (α : ℝ) :
    α * √(2 * Real.log g⁻¹) * √v = α * √(2 * (v / g)) * √(g * Real.log g⁻¹) := by
  rw [mul_assoc, mul_assoc, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two,
    Real.sqrt_mul hg.le, Real.sqrt_div' _ hg.le]
  have := (Real.sqrt_pos.2 hg).ne'
  field_simp

/-- `(2V)^{1/2} = (8π)^{1/2} ā ‖φ‖`. -/
lemma sqrt_limit {a I : ℝ} (ha : 0 ≤ a) :
    √(2 * (4 * Real.pi * a ^ 2 * I)) = √(8 * Real.pi) * a * √I := by
  rw [show 2 * (4 * Real.pi * a ^ 2 * I) = 8 * Real.pi * a ^ 2 * I by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq ha]

/-- `g^{1/2} ≤ D` for `log g⁻¹ ≥ 1`. -/
lemma sqrt_le_D {g : ℝ} (hg : 0 < g) (h : 1 ≤ Real.log g⁻¹) : √g ≤ √(g * Real.log g⁻¹) :=
  Real.sqrt_le_sqrt (le_mul_of_one_le_right hg.le h)

lemma exists_radius {φ : Plane → ℝ} (hφ : HasCompactSupport φ) :
    ∃ ρ : ℝ, tsupport φ ⊆ Metric.ball 0 ρ := hφ.isCompact.isBounded.subset_ball 0

lemma eq_zero_or_pos {φ : Plane → ℝ} (hφ : IsTest univ φ) :
    (∀ x, φ x = 0) ∨ 0 < ∫ x, φ x ^ 2 := by
  by_cases h : ∀ x, φ x = 0
  · exact .inl h
  · push Not at h
    obtain ⟨x, hx⟩ := h
    have hc := hφ.contDiff.continuous
    have hs : HasCompactSupport fun x => φ x ^ 2 :=
      hφ.compact.mono fun y hy h0 => hy (by simp [h0])
    exact .inr ((hc.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero hs
      (fun y => sq_nonneg _) (x := x) (pow_ne_zero 2 hx))

lemma tendsto_log_inv (η Q : ℝ) :
    Tendsto (fun n : ℕ => Real.log (coupling η Q (2 ^ n))⁻¹) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_inv_coupling η Q)

end SharpIterated

open SharpBasic SharpFrame SharpIterated in
/-- The upper bound in Lemma 13.2, §13.2. -/
theorem Sharp.IteratedUpper.proof_of (hP : Sharp.PowerSum.Stmt) (hT : Sharp.Tails.Stmt)
    (hV : Sharp.MainVariance.Stmt) (hO : Sharp.Omitted.Stmt) : Sharp.IteratedUpper.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨A₁, hT⟩ := hT ω hω μ Q hμ
  obtain ⟨A₂, hV⟩ := hV ω hω μ Q hμ
  obtain ⟨A₃, hO⟩ := hO ω hω μ Q hμ
  refine ⟨max A₁ (max A₂ A₃), fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  refine atAll_mono (atAll_and (hT A hA.1) (atAll_and (hV A hA.2.1) (hO A hA.2.2))) ?_
  rintro Cst P η - hη - ⟨hT, hV, hO⟩ ahom hah φ hφ
  set S : ℝ → Scales := fun r => ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩
  have hah0 : 0 ≤ ahom := ge_of_tendsto' hah fun r => by
    unfold runningDiffusivity; positivity
  rcases eq_zero_or_pos hφ with h0 | hpos
  · refine .of_forall fun b ε hε => .of_forall fun n => ?_
    have e : (S (2 ^ n)).testSum ω φ b = 0 := by simp [Scales.testSum, h0]
    rw [e, abs_zero]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  obtain ⟨ρ, hρ⟩ := exists_radius hφ.compact
  have hg : ∀ n : ℕ, 0 < (S (2 ^ n)).g := coupling_two_pow_pos hη hμ.nondegenerate
  have hL : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (S (2 ^ n)).g⁻¹ :=
    (tendsto_log_inv η Q).eventually_ge_atTop 1
  have hvar := hV ahom hah φ ρ hφ hρ
  have hα : ∀ k : ℕ, 1 + 1 / ((k : ℝ) + 2) ∈ Ioo (0 : ℝ) 2 := fun k => by
    have h1 : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    exact ⟨by positivity, by linarith⟩
  have hbc : ∀ k : ℕ, ∀ᵐ b ∂μ, ∀ᶠ n : ℕ in atTop,
      b ∉ {b | (1 + 1 / ((k : ℝ) + 2)) * √(2 * Real.log (S (2 ^ n)).g⁻¹) *
        √Var[(S (2 ^ n)).mainSum ω φ ρ; μ] ≤ |(S (2 ^ n)).mainSum ω φ ρ b|} := fun k => by
    refine ae_eventually_notMem_of_le ((hP η Q ((1 + 1 / ((k : ℝ) + 2)) ^ 2) hη hμ.nondegenerate
      (one_lt_pow₀ (lt_add_of_pos_right _ (by positivity)) two_ne_zero)).mul_left 6)
      (fun n => mul_nonneg (by norm_num) (Real.rpow_nonneg (hg n).le _)) ?_
    exact (hT ahom hah φ ρ hφ hρ hpos _ (hα k)).mono fun n h => h.1
  filter_upwards [ae_all_iff.2 hbc, (hO φ ρ hφ hρ).1] with b h1 h2 ε hε
  set G := √(8 * Real.pi) * ahom * √(∫ x, φ x ^ 2) with hG
  have hsq : Tendsto (fun n : ℕ => √(2 * (Var[(S (2 ^ n)).mainSum ω φ ρ; μ] / (S (2 ^ n)).g)))
      atTop (𝓝 G) := by
    rw [hG, ← sqrt_limit hah0]
    exact (hvar.const_mul 2).sqrt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 + 1 / ((k : ℝ) + 2)) * G < G + ε / 2 := by
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * G / ε)
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ hε] at hk
    have : 1 / ((k : ℝ) + 2) * G < ε / 2 := by
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      linarith
    linarith
  filter_upwards [h1 k, h2 (ε / 2) (by positivity), hL,
    (hsq.const_mul (1 + 1 / ((k : ℝ) + 2))).eventually_le_const hk] with n h3 h4 h5 h6
  replace h3 := not_le.1 h3
  rw [level_eq (hg n)] at h3
  have hD : (S (2 ^ n)).D = √((S (2 ^ n)).g * Real.log (S (2 ^ n)).g⁻¹) := rfl
  have h7 := sqrt_le_D (hg n) h5
  rw [← hD] at h3 h7
  have hD0 : 0 ≤ (S (2 ^ n)).D := Real.sqrt_nonneg _
  have h8 := mul_le_mul_of_nonneg_right h6 hD0
  have h9 := mul_le_mul_of_nonneg_left h7 (half_pos hε).le
  have h10 := abs_sub_abs_le_abs_sub ((S (2 ^ n)).testSum ω φ b) ((S (2 ^ n)).mainSum ω φ ρ b)
  rw [add_mul] at h8 ⊢
  linarith

end PlanarDrift
