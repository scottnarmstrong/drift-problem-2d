module

public import PlanarDrift.Proofs.Elliptic.NormsGrid.Averages
public import PlanarDrift.Proofs.Bg.FracNorms.Divergence
public import PlanarDrift.Proofs.Bg.FracNorms.Cells
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Basic.Square

/-! Target `Bg.DivergenceNorm`, node `b.divergence.square` (§12.3): the norm of order `-s` of
`∇·e` and `curl e` from the norm of `e` in `C^α`, `α > 1 - s`. On a cell of generation `i` the field
differs from its value at the centre by at most `3^{-αi} ‖e‖_{C^α}`, so that the average of the
divergence is at most `4 · 3^{(1-α)i} ‖e‖_{C^α} / l`; then (6.17). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace FracNorms

variable {z : Plane} {l : ℝ}

/-- The oscillation of a Hölder continuous field on the boundary of a cell. -/
lemma norm_sub_le_on_frontier (hC : Bg.Cells.Stmt) (hl : 0 < l) {α K : ℝ} (hα : 0 ≤ α)
    (hK : 0 ≤ K) {e : Plane → Plane} (he : Continuous e)
    (h : holderNorm α z l e ≤ ENNReal.ofReal K) (i : ℕ) (k : Fin 2 → Fin (3 ^ i)) :
    ∀ x ∈ frontier (cell z l i k), ‖e x - e (subCentre z l (3 ^ i) k)‖ ≤
      K * ((3 : ℝ) ^ (-α)) ^ i := by
  have hli : 0 < l / 3 ^ i := by positivity
  have hcl : IsClosed {x | ‖e x - e (subCentre z l (3 ^ i) k)‖ ≤ K * ((3 : ℝ) ^ (-α)) ^ i} :=
    isClosed_le (he.sub continuous_const).norm continuous_const
  refine fun x hx => (hcl.closure_subset_iff.2 fun y hy => ?_) (frontier_subset_closure hx)
  refine ((Norms.holderNorm_bounds hl hK h).2 y (cell_subset hC hl i k hy) _
    (cell_subset hC hl i k (Hoelder.self_mem_openSquare _ hli))).trans ?_
  gcongr
  calc (‖y - subCentre z l (3 ^ i) k‖ / l) ^ α ≤ (((3 : ℝ) ^ i)⁻¹) ^ α := by
        gcongr
        rw [div_le_iff₀ hl, inv_mul_eq_div]
        exact Basic.norm_sub_le_of_mem hy
    _ = _ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num),
          ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring

/-- The bound for a function whose averages over squares are controlled by the oscillation of `e` on
the boundary. -/
lemma negNorm_le_of_flux (hC : Bg.Cells.Stmt) {s α CA : ℝ} (hα : 0 ≤ α) (hsα : 1 - s < α)
    (hA : ∀ (z : Plane) (l : ℝ), 0 < l → ∀ G : Plane → ℝ,
      MemLp G 2 (volume.restrict (openSquare z l)) → negNorm s z l G ≤ ENNReal.ofReal CA *
        ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * i))) * avgNorm 2 z l (cellMean z l i G))
    (hCA : 0 < CA) {e : Plane → Plane} (he : Continuous e) {G : Plane → ℝ} (hG : Continuous G)
    (hflux : ∀ (z a : Plane) (t M : ℝ), 0 < t → (∀ x ∈ frontier (openSquare z t), ‖e x - a‖ ≤ M) →
      |⨍ x in openSquare z t, G x| ≤ 4 * M / t) (hl : 0 < l) :
    negNorm s z l G ≤ ENNReal.ofReal
      ((CA * 4 * ∑' i : ℕ, ((3 : ℝ) ^ (1 - s - α)) ^ i + 1) / l) * holderNorm α z l e := by
  set r := (3 : ℝ) ^ (1 - s - α) with hr
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 < r := by positivity
  have hS : 0 ≤ ∑' i : ℕ, r ^ i := tsum_nonneg fun _ => by positivity
  rcases eq_or_ne (holderNorm α z l e) ∞ with ht | ht
  · rw [ht, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  set K := (holderNorm α z l e).toReal with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hKe : holderNorm α z l e = ENNReal.ofReal K := (ENNReal.ofReal_toReal ht).symm
  have hL2 : MemLp G 2 (volume.restrict (openSquare z l)) := by
    have hK := (Spaces.isBounded_openSquare z l).isCompact_closure
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      hG.continuousOn
    exact MemLp.of_bound hG.aestronglyMeasurable B
      (ae_restrict_of_forall_mem (Norms.isOpen_openSquare z l).measurableSet
        fun x hx => hB x (subset_closure hx))
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have hi : ∀ i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * i))) * avgNorm 2 z l (cellMean z l i G) ≤
      ENNReal.ofReal (4 * K / l * r ^ i) := by
    intro i
    have hm : AEStronglyMeasurable (cellMean z l i G) (squareMeasure z l) := by
      refine (Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_).aestronglyMeasurable
      exact stronglyMeasurable_const.indicator (measurableSet_cell i k)
    have hp : ∀ x, ‖cellMean z l i G x‖ ≤ 4 * (K * ((3 : ℝ) ^ (-α)) ^ i) / (l / 3 ^ i) := by
      intro x
      by_cases hx : ∃ k, x ∈ cell z l i k
      · obtain ⟨k, hk⟩ := hx
        rw [cellMean_of_mem hC hl hk]
        exact hflux _ _ _ _ (by positivity)
          (norm_sub_le_on_frontier hC hl hα hK0 he hKe.le i k)
      · have h0 : cellMean z l i G x = 0 :=
          Finset.sum_eq_zero fun k _ => indicator_of_notMem (fun h => hx ⟨k, h⟩) _
        rw [h0, norm_zero]
        positivity
    have h := eLpNorm_le_of_ae_bound (p := 2) hm (ae_of_all _ hp)
    rw [measure_univ, ENNReal.one_rpow, one_mul] at h
    refine (mul_le_mul' le_rfl h).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have e1 : (3 : ℝ) ^ (-(s * i)) = ((3 : ℝ) ^ (-s)) ^ i := by
      rw [← Real.rpow_mul_natCast (by norm_num)]; congr 1; ring
    have e2 : r = 3 * (3 : ℝ) ^ (-s) * (3 : ℝ) ^ (-α) := by
      rw [hr, show 1 - s - α = 1 + -s + -α by ring, Real.rpow_add (by norm_num),
        Real.rpow_add (by norm_num), Real.rpow_one]
    rw [e1, e2, mul_pow, mul_pow]
    field_simp
  refine (hA z l hl G hL2).trans ((mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hi)).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left _), tsum_mul_left,
    ← ENNReal.ofReal_mul hCA.le, hKe, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc CA * (4 * K / l * ∑' i : ℕ, r ^ i) = (CA * 4 * ∑' i : ℕ, r ^ i) / l * K := by ring
    _ ≤ _ := by gcongr; linarith

end FracNorms

open FracNorms in
/-- `b.divergence.square`, the norms of negative order. -/
theorem Bg.DivergenceNorm.proof_of (hC : Bg.Cells.Stmt) (hA : TK.Averages.Stmt) :
    Bg.DivergenceNorm.Stmt := by
  intro s α hs hs2 hsα _
  obtain ⟨CA, hCA, hA⟩ := hA s hs
  refine ⟨CA * 4 * ∑' i : ℕ, ((3 : ℝ) ^ (1 - s - α)) ^ i + 1, fun e z l he hl => ?_⟩
  have hc : ∀ (v : Plane) (i : Fin 2), Continuous fun x => fderiv ℝ e x v i := fun v i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp
      ((he.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact ⟨negNorm_le_of_flux hC (by linarith) hsα (hA ℝ) hCA he.continuous
      ((hc _ 0).add (hc _ 1))
      (fun z a t M ht h => (Bg.DivergenceMean.proof e z a t M he ht h).1) hl,
    negNorm_le_of_flux hC (by linarith) hsα (hA ℝ) hCA he.continuous
      ((hc _ 1).sub (hc _ 0))
      (fun z a t M ht h => (Bg.DivergenceMean.proof e z a t M he ht h).2) hl⟩

/-- `b.divergence.square`, the norms of negative order. -/
theorem Bg.DivergenceNorm.proof : Bg.DivergenceNorm.Stmt :=
  Bg.DivergenceNorm.proof_of Bg.Cells.proof TK.Averages.proof

end PlanarDrift
