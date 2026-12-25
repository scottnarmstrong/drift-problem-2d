module

public import PlanarDrift.Defs.SharpBlocks
public import PlanarDrift.Defs.Drift
public import PlanarDrift.Proofs.Residual.LeadingA.Block
import PlanarDrift.Proofs.Residual.LeadingA.Cells

/-! For `Sharp.Omitted`, §13.2: the variance of a sum of bounded variables which are determined
by the drift in the halos is at most `(2N+1)² ∑ B²`, since the covariances vanish for `|z - z'|_∞ >
N` by (P2). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.Omitted

open LeadingLocal

variable {S : Scales}

lemma memLp_two {μ : Measure Drift} [IsProbabilityMeasure μ] {X : Drift → ℝ} {M : ℝ}
    (hX : Measurable X) (h : ∀ b, |X b| ≤ M) : MemLp X 2 μ :=
  memLp_of_eLpNorm_le (eLpNorm_le_of_bound hX h)

/-- The variance of a sum of local variables. -/
lemma variance_sum_le (hμ : IsDriftLaw S.μ S.Q) (hr : 1 ≤ S.r₀) (s : Finset (Fin 2 → ℤ))
    {X : (Fin 2 → ℤ) → Drift → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ z, Measurable[Drift.sigma (S.haloAt z)] (X z)) (hb : ∀ z b, |X z b| ≤ B) :
    Var[fun b => ∑ z ∈ s, (X z b - ∫ d, X z d ∂S.μ); S.μ] ≤
      (2 * S.N + 1) ^ 2 * (s.card * B ^ 2) := by
  classical
  have hm : ∀ z, Measurable (X z) := fun z =>
    (hX z).mono (Drift.sigma_le (measurableSet_haloAt S z)) le_rfl
  have h2 : ∀ z, MemLp (X z) 2 S.μ := fun z => memLp_two (hm z) (hb z)
  have hc : ∀ z z', cov[X z, X z'; S.μ] ≤ if z' - z ∈ box S.N then B ^ 2 else 0 := by
    intro z z'
    split_ifs with h
    · rw [sq]
      exact (le_abs_self _).trans (abs_cov_le_mul (h2 z) (h2 z') hB hB
        (eLpNorm_le_of_bound (hm z) (hb z)) (eLpNorm_le_of_bound (hm z') (hb z')))
    · exact (cov_eq_zero hμ hr (hX z) (hX z') (h2 z) (h2 z') h).le
  have hin : ∀ z, ∑ z' ∈ s, cov[X z, X z'; S.μ] ≤ (2 * S.N + 1) ^ 2 * B ^ 2 := by
    intro z
    refine (Finset.sum_le_sum fun z' _ => hc z z').trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h3 : (s.filter fun z' => z' - z ∈ box S.N).card ≤ (box S.N).card :=
      Finset.card_le_card_of_injOn (fun z' => z' - z)
        (fun z' hz' => (Finset.mem_filter.1 hz').2) fun _ _ _ _ h => sub_left_injective h
    rw [card_box] at h3
    gcongr
    exact_mod_cast h3
  have e : (fun b => ∑ z ∈ s, (X z b - ∫ d, X z d ∂S.μ)) =
      fun b => ∑ z ∈ s, X z b - ∑ z ∈ s, ∫ d, X z d ∂S.μ := by
    funext b
    rw [Finset.sum_sub_distrib]
  rw [e, variance_sub_const (Finset.measurable_fun_sum s fun z _ => hm z).aestronglyMeasurable,
    variance_fun_sum' fun z _ => h2 z]
  refine (Finset.sum_le_card_nsmul s _ _ fun z _ => hin z).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

end PlanarDrift.Omitted
