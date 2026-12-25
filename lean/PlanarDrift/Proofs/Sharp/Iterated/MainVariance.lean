module

public import PlanarDrift.Proofs.Sharp.Iterated.Frame
public import PlanarDrift.Proofs.Sharp.Iterated.Power
public import PlanarDrift.Statements.Sharp.Iterated

/-! The variance of `S_r'`, §13.2: the assembly of `Sharp.MainVariance`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace PlanarDrift

namespace SharpIterated

/-- The inequality of Cauchy and Schwarz for a covariance. -/
lemma abs_cov_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ √(Var[X; μ] * Var[Y; μ]) := by
  have h1 : ∀ t : ℝ, 0 ≤ Var[X; μ] * (t * t) + 2 * cov[X, Y; μ] * t + Var[Y; μ] := fun t => by
    have h2 := variance_add (hX.const_mul t) hY
    rw [show Var[fun ω => t * X ω; μ] = t ^ 2 * Var[X; μ] from variance_const_mul t X μ,
      show cov[fun ω => t * X ω, Y; μ] = t * cov[X, Y; μ] from covariance_const_mul_left t] at h2
    have h3 := variance_nonneg ((fun ω => t * X ω) + Y) μ
    rw [h2] at h3
    linarith
  have h4 := discrim_le_zero h1
  rw [discrim] at h4
  exact Real.abs_le_sqrt (by linarith)

/-- The square root of the variance is a seminorm: `Y` in terms of `X` and `X - Y`. -/
lemma abs_variance_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |Var[Y; μ] - Var[X; μ]| ≤ 2 * √(Var[X; μ] * Var[fun ω => X ω - Y ω; μ]) +
      Var[fun ω => X ω - Y ω; μ] := by
  have hD : MemLp (fun ω => X ω - Y ω) 2 μ := hX.sub hY
  have e : Y = X - fun ω => X ω - Y ω := by ext ω; simp
  have h1 : Var[Y; μ] = Var[X; μ] - 2 * cov[X, fun ω => X ω - Y ω; μ] +
      Var[fun ω => X ω - Y ω; μ] := by
    conv_lhs => rw [e]
    exact variance_sub hX hD
  have h2 := abs_le.1 (abs_cov_le_sqrt hX hD)
  have h3 := variance_nonneg (fun ω => X ω - Y ω) μ
  rw [h1, abs_le]
  constructor <;> linarith [h2.1, h2.2]

end SharpIterated

open SharpFrame SharpIterated in
/-- `g⁻¹ var[S_r'] → 4π ā² ∫ φ²`, §13.2. -/
theorem Sharp.MainVariance.proof_of (hV : Sharp.Variance.Stmt) (hO : Sharp.Omitted.Stmt) :
    Sharp.MainVariance.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨A₁, hV⟩ := hV ω hω μ Q hμ
  obtain ⟨A₂, hO⟩ := hO ω hω μ Q hμ
  refine ⟨max A₁ A₂, fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  refine atAll_mono (atAll_and (hV A hA.1) (hO A hA.2)) ?_
  rintro Cst P η - hη - ⟨hV, hO⟩ ahom hah φ ρ hφ hρ
  set S : ℝ → Scales := fun r => ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩
  have hg : ∀ n : ℕ, 0 < (S (2 ^ n)).g := coupling_two_pow_pos hη hμ.nondegenerate
  have h1 := hV ahom hah φ hφ
  obtain ⟨-, hm, h2⟩ := hO φ ρ hφ hρ
  have h3 := ((h1.mul h2).sqrt.const_mul 2).add h2
  rw [mul_zero, Real.sqrt_zero, mul_zero, add_zero] at h3
  have h4 : Tendsto (fun n : ℕ => Var[(S (2 ^ n)).mainSum ω φ ρ; μ] / (S (2 ^ n)).g -
      Var[(S (2 ^ n)).testSum ω φ; μ] / (S (2 ^ n)).g) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hm] with n h
    have h5 := abs_variance_sub_le h.1 h.2
    have h6 := hg n
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos h6, div_le_iff₀ h6, add_mul,
      div_mul_cancel₀ _ h6.ne', div_mul_div_comm, Real.sqrt_div' _ (by positivity),
      Real.sqrt_mul_self h6.le, mul_assoc, div_mul_cancel₀ _ h6.ne']
    exact h5
  simpa using h4.add h1

end PlanarDrift
