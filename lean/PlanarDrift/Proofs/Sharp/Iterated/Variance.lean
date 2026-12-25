module

public import PlanarDrift.Proofs.Sharp.Iterated.Frame
public import PlanarDrift.Proofs.Sharp.Iterated.Power
public import PlanarDrift.Statements.Bg.RiemannSum
public import PlanarDrift.Statements.Sharp.Iterated

/-! (13.5), §13.2: the assembly of `Sharp.Variance`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace PlanarDrift

open SharpFrame SharpIterated in
/-- (13.5), §13.2. -/
theorem Sharp.Variance.proof_of (hN : Sharp.Numbers.Stmt) (hV : Sharp.VarianceSum.Stmt)
    (hC : Sharp.CovSum.Stmt) (hS : Sharp.Strength.Stmt) (hR : Bg.RiemannSum.Stmt) :
    Sharp.Variance.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨C, -, hN⟩ := hN μ Q hμ
  obtain ⟨A₁, hV⟩ := hV ω hω μ Q hμ
  obtain ⟨A₂, hC⟩ := hC ω hω μ Q hμ
  obtain ⟨A₃, hS⟩ := hS μ Q hμ
  refine ⟨max 100 (max A₁ (max A₂ A₃)), fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  refine atAll_mono (atAll_and (hN A hA.1) (atAll_and (hV A hA.2.1)
    (atAll_and (atAll_of_standing (hC A hA.2.2.1)) (hS A hA.2.2.2)))) ?_
  rintro Cst P η - hη - ⟨hN, hV, hC, hS⟩ ahom hah φ hφ
  set S : ℝ → Scales := fun r => ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩
  have hg : ∀ n : ℕ, 0 < (S (2 ^ n)).g := coupling_two_pow_pos hη hμ.nondegenerate
  have hg0 : Tendsto (fun n : ℕ => (S (2 ^ n)).g) atTop (𝓝 0) := tendsto_coupling η Q
  have hpow : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => (S (2 ^ n)).g ^ a) atTop (𝓝 0) :=
    fun a ha => by simpa [Real.zero_rpow ha.ne'] using hg0.rpow_const (Or.inr ha.le)
  have hreg := (hN 1 1 1 one_pos one_pos).mono fun n h => h.1
  -- the Riemann sum
  have hh : Tendsto (fun n : ℕ => (S (2 ^ n)).h) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hpow (1 / 10) (by norm_num)) ?_ (hreg.mono fun n h => h.h_le)
      exact hreg.mono fun n h => le_trans (by have := hg n; positivity) h.le_h
    · exact hreg.mono fun n h => lt_of_lt_of_le (by have := hg n; positivity) h.le_h
  have h1 := (hR (fun x => φ x ^ 2) (hφ.contDiff.continuous.pow 2)
    (hφ.compact.comp_left (g := fun t => t ^ 2) (by norm_num))).comp hh
  -- the covariances
  have h2 : Tendsto (fun n : ℕ => (S (2 ^ n)).covSum ω (EuclideanSpace.single 0 1) /
      (S (2 ^ n)).g) atTop (𝓝 (4 * Real.pi * ahom ^ 2)) := by
    have h3 : Tendsto (fun n : ℕ => (S (2 ^ n)).covSum ω (EuclideanSpace.single 0 1) /
        (S (2 ^ n)).g - (S (2 ^ n)).η ^ 2 * runningStrength μ (S (2 ^ n)).η (S (2 ^ n)).r₀ /
          (S (2 ^ n)).g) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hpow (1 / 2) (by norm_num))
      filter_upwards [hC] with n h
      have h := h (EuclideanSpace.single 0 1) (by simp)
      rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (hg n), div_le_iff₀ (hg n)]
      refine h.trans_eq ?_
      rw [← Real.rpow_add_one (hg n).ne']
      norm_num
    simpa using h3.add (hS ahom hah)
  have h3 : Tendsto (fun n : ℕ => Var[(S (2 ^ n)).testSum ω φ; μ] / (S (2 ^ n)).g -
      ((S (2 ^ n)).h ^ 2 * ∑ᶠ z : Fin 2 → ℤ, φ ((S (2 ^ n)).h • latticePoint z) ^ 2) *
        ((S (2 ^ n)).covSum ω (EuclideanSpace.single 0 1) / (S (2 ^ n)).g)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hV φ hφ (ε / 2) (by positivity)] with n h
    rw [Real.dist_eq, sub_zero, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (hg n),
      div_lt_iff₀ (hg n)]
    have := mul_pos hε (hg n)
    linarith
  have h4 := h3.add (h1.mul h2)
  rw [zero_add, mul_comm (∫ x, φ x ^ 2)] at h4
  refine h4.congr fun n => ?_
  simp only [Function.comp_apply]
  ring

end PlanarDrift
