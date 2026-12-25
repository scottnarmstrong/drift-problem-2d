module

public import PlanarDrift.Proofs.Flow.Comparison.Gauge
public import PlanarDrift.Proofs.Flow.Comparison.Shift
public import PlanarDrift.Proofs.Flow.ComparisonB.FreeConv
public import PlanarDrift.Proofs.Elliptic.GaugeNorms.Affine
public import PlanarDrift.Proofs.Closing.Model1

/-! For `Flow.Close.Stmt`, §7.7: shifts of the drift by a point of `ℤ²`: the good cells, the
functions `𝖯_θ N`, and the free resolvent. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FlowClose

variable {a σ δ : ℝ}

private theorem mem_square_add (p c x : Plane) (l : ℝ) :
    p + x ∈ openSquare (p + c) l ↔ x ∈ openSquare c l := by
  simp [openSquare]

/-- A shift of the drift shifts the good cells. -/
theorem goodCell_shift (ha : 0 ≤ a) (b : Drift) (p y : Plane)
    (hg : IsGoodCell a b σ δ (p + y)) : IsGoodCell a (Drift.shift p b) σ δ y := by
  have h1 : (Drift.shift p b : Plane → Plane) =ᵐ[volume] fun y => b (p + y) := by
    filter_upwards [Drift.shift_ae_eq (b := b) p] with y hy
    rw [hy, add_comm]
  have h := Gauge.Affine.proof a 1 1 1 b (fun y => b (p + y)) (.refl ℝ Plane) p ha one_pos one_pos
    b.measurable_coe b.norm_value_le (by ext1 y; rw [one_smul]; rfl) fun q => (one_smul ℝ _).symm
  rw [one_mul, div_one, density_congr h1.symm, residual_congr h1.symm, stream_congr h1.symm] at h
  have e1 : density a (Drift.shift p b) 1 = rescale p 1 (density a b 1) := funext fun y => (h y).1
  have e2 : residual a (Drift.shift p b) 1 = fun y => residual a b 1 (p + y) := funext fun y => by
    have h4 := (h y).2.1
    rw [one_smul, one_smul] at h4
    exact h4
  have e3 : stream a (Drift.shift p b) 1 = rescale p 1 (stream a b 1) :=
    funext fun y => (h y).2.2.trans (one_mul _)
  have eh : holderNorm (1 / 8) y 1 (fun y => residual a b 1 (p + y)) =
      holderNorm (1 / 8) (p + y) 1 (residual a b 1) := by
    refine (Norms.holderNorm_eq one_pos _).trans (Eq.trans ?_ (Norms.holderNorm_eq one_pos _).symm)
    simp only [add_assoc]
  rw [IsGoodCell, e1, e2, e3]
  refine ⟨by rw [eh]; exact hg.residual, fun k hk => ?_⟩
  have e4 := (CG.Affine.proof p (y + (1 : ℝ) • latticePoint k) 1 1 σ (density a b 1)
    (stream a b 1) one_pos one_pos).2.2
  rw [e4, mul_one, one_smul, ← add_assoc]
  refine hg.excess k ?_
  obtain ⟨x, hx1, hx2⟩ := hk
  refine ⟨p + x, ?_, (mem_square_add p y x 1).2 hx2⟩
  rw [add_assoc]
  exact (mem_square_add p _ x 1).2 hx1

/-- The cells of a square with an odd side near a point of `ℤ²`. -/
theorem goodCells_shift (ha : 0 ≤ a) (b : Drift) {r : ℝ}
    (hg : ∀ z : Fin 2 → ℤ, ‖latticePoint z‖ ≤ r → IsGoodCell a b σ δ (latticePoint z))
    {z : Fin 2 → ℤ} {m : ℕ} (hm : Odd m) (hz : ‖latticePoint z‖ + m ≤ r) :
    IsGoodCells a (Drift.shift (latticePoint z) b) σ δ 0 m := by
  intro k
  obtain ⟨j, hj⟩ := hm
  have hm0 : (m : ℝ) ≠ 0 := by rw [hj]; positivity
  have e : subCentre 0 (m : ℝ) m k = latticePoint fun i => (k i : ℤ) - j := by
    ext i
    simp only [subCentre, latticePoint, PiLp.zero_apply, div_self hm0]
    have h3 : (m : ℝ) = 2 * j + 1 := by rw [hj]; push_cast; ring
    push_cast
    linarith
  rw [e]
  refine goodCell_shift ha b _ _ ?_
  rw [← FlowSeries.latticePoint_add]
  refine hg _ ?_
  rw [FlowSeries.latticePoint_add]
  refine (norm_add_le _ _).trans (le_trans ?_ hz)
  gcongr
  refine FlowSeries.norm_le_of_mem fun i => ?_
  have h1 : (0 : ℝ) ≤ k i := Nat.cast_nonneg _
  have h2 : ((k i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (k i).2
  have h3 : (m : ℝ) = 2 * j + 1 := by rw [hj]; push_cast; ring
  simp only [latticePoint, PiLp.zero_apply, sub_zero]
  push_cast
  rw [abs_lt]
  constructor <;> linarith

/-- The resolvent of the shifted drift. -/
theorem mean_shift {K : ℝ} (hK : 0 < K) (b : Drift) (p x : Plane) {N : Plane → ℝ}
    (hN : Continuous N) : resolventMean a (Drift.shift p b) K (fun y => N (y + p)) x =
      resolventMean a b K N (x + p) := by
  rw [add_comm x p, resolventMean, resolventMean, FlowComparison.resolventLaw_shift a hK,
    integral_map (by fun_prop) hN.aestronglyMeasurable]
  simp only [add_comm]

/-- The free resolvent commutes with shifts. -/
theorem freeMean_shift (r : ℝ) (p x : Plane) (f : Plane → ℝ) :
    resolventMean 0 0 r (fun y => f (y + p)) x = resolventMean 0 0 r f (x + p) := by
  rw [freeMean_eq, freeMean_eq]
  conv_rhs => rw [← integral_add_right_eq_self _ p]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [add_sub_add_right_eq_sub]

end PlanarDrift.FlowClose
