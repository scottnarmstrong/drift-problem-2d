module

public import PlanarDrift.Defs.Norms

/-! Background on triadic partitions, for the definitions of `PlanarDrift/Defs/Norms.lean`:
`b.triadic` (§6.3) and `b.poincare.multiscale` (Lemma 6.3 (i), §6.3). Ports of an earlier project,
whose definitions of
`subCentre`, `cell` and `cellMean` are the same. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- `b.triadic`: a square is, up to a null set, the disjoint union of its `N²` subsquares; the cells
are the case `N = 3^i`, by definition. The last clause says that the cells of a cell are cells, and
that all cells of later generations arise in this way. -/
def Bg.Cells.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l →
    (∀ N : ℕ, 0 < N →
      Pairwise (fun k k' => Disjoint (openSquare (subCentre z l N k) (l / N))
        (openSquare (subCentre z l N k') (l / N))) ∧
      (∀ k, openSquare (subCentre z l N k) (l / N) ⊆ openSquare z l ∧
        volume.real (openSquare (subCentre z l N k) (l / N)) = (l / N) ^ 2) ∧
      volume (openSquare z l \ ⋃ k, openSquare (subCentre z l N k) (l / N)) = 0) ∧
    ∀ i j : ℕ,
      (∀ K K', ∃ K'', cell (subCentre z l (3 ^ i) K) (l / 3 ^ i) j K' = cell z l (i + j) K'') ∧
      ∀ K'', ∃ K K', cell (subCentre z l (3 ^ i) K) (l / 3 ^ i) j K' = cell z l (i + j) K''

/-- `b.triadic`: on `L²` of the square the averages `G ↦ G_i` are increasing orthogonal projections
which converge to the identity. `E` is `ℝ` or the plane. The fourth clause holds almost everywhere
only, because `cellMean` is zero on the lines between the cells. The norm is the normalized one. -/
def Bg.CellMean.Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (z : Plane) (l : ℝ)
    (G H : Plane → E), 0 < l → MemLp G 2 (volume.restrict (openSquare z l)) →
    MemLp H 2 (volume.restrict (openSquare z l)) →
    (∀ i K, ∀ x ∈ cell z l i K, cellMean z l i G x = ⨍ y in cell z l i K, G y) ∧
    (∀ i, MemLp (cellMean z l i G) 2 (volume.restrict (openSquare z l)) ∧
      ∫ x in openSquare z l, ⟪cellMean z l i G x, H x⟫ =
        ∫ x in openSquare z l, ⟪G x, cellMean z l i H x⟫) ∧
    (∀ i j, i ≤ j → cellMean z l i (cellMean z l j G) = cellMean z l i G) ∧
    (∀ i j, i ≤ j → cellMean z l j (cellMean z l i G) =ᵐ[volume] cellMean z l i G) ∧
    (∀ i, avgNorm 2 z l G ^ 2 = avgNorm 2 z l (cellMean z l i G) ^ 2 +
      avgNorm 2 z l (fun x => G x - cellMean z l i G x) ^ 2) ∧
    Tendsto (fun i => avgNorm 2 z l (fun x => G x - cellMean z l i G x)) atTop (𝓝 0)

/-- `b.poincare.multiscale`: the oscillation of `u ∈ H¹` in the cells of generation `i` is bounded
by the averages of its gradient over the cells of the generations `i, i+1, …`, with the weights
`(j+1) 3^{-i-j}`. For `i = 0` the left side is the distance of `u` from its mean. For `u ∈ H¹₀` the
mean is not needed. Port of `MultiscalePoincare` of an earlier project; the case of a general `i` is
the case `i = 0` in each cell and Minkowski's
inequality for the sum over the cells. The series converges, since each average is at most the norm
of `p`. -/
def Bg.MultiscalePoincare.Stmt : Prop :=
  ∃ C : ℝ, ∀ (z : Plane) (l : ℝ) (u : Plane → ℝ) (p : Plane → Plane), 0 < l →
    (IsH1 (openSquare z l) u p → ∀ i : ℕ,
      avgNorm 2 z l (fun x => u x - cellMean z l i u x) ≤ ENNReal.ofReal (C * l) *
        ∑' j : ℕ, ENNReal.ofReal ((j + 1) / 3 ^ (i + j)) * avgNorm 2 z l (cellMean z l (i + j) p)) ∧
    (IsH10 (openSquare z l) u p →
      avgNorm 2 z l u ≤ ENNReal.ofReal (C * l) *
        ∑' j : ℕ, ENNReal.ofReal ((j + 1) / 3 ^ j) * avgNorm 2 z l (cellMean z l j p))

end PlanarDrift
