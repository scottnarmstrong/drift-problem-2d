module

public import PlanarDrift.Proofs.Residual.LeadingB.True

/-! The leading field as a sum over the functions `ω_z φ(h ·)`, and the replacement of the local
residual by the true one in its expectation, §11.4. Used for `u.CU.mean` and for Lemma 13.1, §13.1.
-/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.LeadingB

variable {S : Scales} {C M : ℝ} {ω : Plane → ℝ} {φ ψ : Plane → Plane}

lemma TrueFacts.integrable (T : TrueFacts S M) (h : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (b : Drift) : Integrable fun y => ⟪S.trueField b y, resolventOp S.σ ψ y⟫ :=
  integrable_inner_of_bound (T.cont_slice b).measurable (continuous_resolventOp h T.sigma)
    (hasCompactSupport_resolventOp h hc _) fun y _ => T.bound b y

lemma TrueFacts.trueInt_sum (T : TrueFacts S M) {s : Finset (Fin 2 → ℤ)}
    {f : (Fin 2 → ℤ) → Plane → Plane} (h : ∀ z ∈ s, ContDiff ℝ 2 (f z))
    (hc : ∀ z ∈ s, HasCompactSupport (f z)) (b : Drift) :
    S.trueInt (fun y => ∑ z ∈ s, f z y) b = ∑ z ∈ s, S.trueInt (f z) b := by
  unfold Scales.trueInt
  simp only [resolventOp_sum s h T.sigma, inner_sum]
  exact integral_finsetSum _ fun z hz => T.integrable (h z hz) (hc z hz) b

lemma LocalFacts.integrable_localInt (F : LocalFacts S C) (z : Fin 2 → ℤ) {B : ℝ}
    (hψ : IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ) : Integrable (S.localInt z ψ) S.μ := by
  have hU : MeasurableSet (S.haloAt z) := (Spaces.isOpen_openSquare _ _).measurableSet
  have hm : Measurable (S.localInt z ψ) := (F.sigmaMeas z ψ B hψ).mono (Drift.sigma_le hU) le_rfl
  exact Integrable.of_bound hm.aestronglyMeasurable (C * S.δ * B) (.of_forall (F.le z ψ B hψ))

/-- The expectations with the local and with the true residual differ by at most `g^{P/5}`. -/
lemma integral_localInt_sub_le (F : LocalFacts S C) (T : TrueFacts S M) (hg : 0 < S.g)
    (hloc : ∀ (z : Fin 2 → ℤ) (φ : Plane → Plane) (B : ℝ),
      IsCkTest 2 1 (openSquare (latticePoint z) 4) B φ →
        eLpNorm (fun b => S.localInt z φ b - S.trueInt φ b) 2 S.μ ≤
          ENNReal.ofReal (S.g ^ (S.P / 5) * B)) {z : Fin 2 → ℤ} {B : ℝ}
    (hψ : IsCkTest 2 1 (openSquare (latticePoint z) 4) B ψ) :
    |∫ b, S.localInt z ψ b ∂S.μ - ∫ b, S.trueInt ψ b ∂S.μ| ≤ S.g ^ (S.P / 5) * B := by
  have h1 := F.integrable_localInt z hψ
  have h2 : Integrable (S.trueInt ψ) S.μ := (T.integral_trueInt hψ.contDiff hψ.compact).1
  have hB : 0 ≤ S.g ^ (S.P / 5) * B :=
    mul_nonneg (Real.rpow_nonneg hg.le _) (IsCkTest.nonneg hψ)
  rw [← integral_sub h1 h2, ← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff hB, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hm : AEStronglyMeasurable (fun b : Drift => S.localInt z ψ b - S.trueInt ψ b) S.μ :=
    (h1.sub h2).aestronglyMeasurable
  rw [← eLpNorm_one_eq_lintegral_enorm hm]
  exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans (hloc z ψ B hψ)

lemma sum_cellFun (hω : IsLatticeProfile ω) {s : Finset (Fin 2 → ℤ)}
    (hs : ∀ z ∉ s, cellFun S ω φ z = fun _ => 0) (y : Plane) :
    ∑ z ∈ s, cellFun S ω φ z y = φ (S.h • y) := by
  by_cases h0 : φ (S.h • y) = 0
  · simp [cellFun, h0]
  · simp only [cellFun]
    rw [← Finset.sum_smul]
    have h1 := hω.sum_eq_one y
    rw [finsum_eq_sum_of_support_subset (s := s) _ fun z hz => ?_] at h1
    · rw [h1, one_smul]
    · by_contra h2
      have := congrFun (hs z h2) y
      exact (smul_ne_zero hz h0) this

/-- The expectation of the leading field: the main term contains the true residual, and the sum is
the error of l.CU.local. -/
lemma integral_leading_eq (hω : IsLatticeProfile ω) (F : LocalFacts S C) (T : TrueFacts S M)
    {s : Finset (Fin 2 → ℤ)} (hs0 : ∀ z ∉ s, cellFun S ω φ z = fun _ => 0) {B : ℝ}
    (hc : ∀ z, IsCkTest 2 1 (openSquare (latticePoint z) 4) B (cellFun S ω φ z)) :
    ∫ b, S.leading ω b φ ∂S.μ =
      S.h * ((∑ z ∈ s, (∫ b, S.localInt z (cellFun S ω φ z) b ∂S.μ -
        ∫ b, S.trueInt (cellFun S ω φ z) b ∂S.μ)) +
          ∫ b, S.trueInt (fun y => φ (S.h • y)) b ∂S.μ) := by
  simp only [leading_eq_sum hs0]
  rw [integral_const_mul, integral_finsetSum _ fun z _ => F.integrable_localInt z (hc z),
    Finset.sum_sub_distrib]
  congr 1
  have e2 : ∀ b : Drift, S.trueInt (fun y => φ (S.h • y)) b =
      ∑ z ∈ s, S.trueInt (cellFun S ω φ z) b := by
    intro b
    rw [← T.trueInt_sum (fun z _ => (hc z).contDiff) (fun z _ => (hc z).compact)]
    congr 1
    exact funext fun y => (sum_cellFun hω hs0 y).symm
  simp only [e2]
  rw [integral_finsetSum _ fun z _ =>
    (T.integral_trueInt (hc z).contDiff (hc z).compact).1]
  ring

end PlanarDrift.LeadingB
