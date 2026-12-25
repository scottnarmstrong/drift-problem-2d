module

public import PlanarDrift.Defs.Excess

/-! Subsection 12.1, the flux defect: (12.2), (12.3), (12.4), (12.5) and
Lemma 12.1 (§§12–12.1). Everything is deterministic, in a square of any side, for a field
`𝐚 = (ρ, k)` with `IsCoeff`. The constants are universal; the bounds of `ρ`, `ρ⁻¹`, `k` only make
the integrals finite.

**Reading.** A bound of the defect is a hypothesis `defect V ρ k σ ≤ ENNReal.ofReal E` with `0 ≤ E`,
so `E` is any upper bound of `ℰ₀(V)`. The paper has `|p| = 1`; here `p` is any vector, and the
right sides have the factor `|p|` (all sides are linear in `p`). The averages of vector fields are
Bochner integrals of fields in `L²(V)`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

/-- (12.2), §12.1: `q·𝖥(V)p = ½ (p, σp)·𝐀(V;𝐚)(q, -σq)` for all vectors, where the right side
is written by polarization. This says that `fluxDefect`, which is defined by its entries, is the
matrix of the paper.

Proof: `coarseForm V ρ k` is a quadratic form (`u.CG.min`), so the right side is bilinear in `p`,
`q`, and for the unit vectors it is the definition. -/
def Excess.FluxDefectForm.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ : ℝ), IsCoeff (openSquare z l) ρ k →
    ∀ p q : Plane, ⟪q, matVec (fluxDefect (openSquare z l) ρ k σ) p⟫ =
      (coarseForm (openSquare z l) ρ k (p + q) (σ • (p - q)) -
        coarseForm (openSquare z l) ρ k (p - q) (σ • (p + q))) / 8

/-- (12.3), second half, §12.1: `𝖥(V; 𝐚ᵗ, σ) = 𝖥(V; 𝐚, σ)ᵗ`. The first half is
`Coarse.defect_neg` (`Proofs/Elliptic/CoarseBasic.lean`). Proof: replace `G` by `-G`, and `(F, G)`
by `(-F, -G)`, in (3.9). No property of `ρ`, `k` or `V` is needed. -/
def Excess.FluxDefectTranspose.Stmt : Prop :=
  ∀ (V : Set Plane) (ρ k : Plane → ℝ) (σ : ℝ),
    fluxDefect V ρ (-k) σ = (fluxDefect V ρ k σ).transpose

/-- (12.4), §12.1: for the pair `(u, w)` of `V` and `p` and any `v ∈ H¹(V)`,
`Z(v-u)² = Z(v)² - p·⨍(𝐚+σ)∇v - ⨍𝐚∇v·∇φ + σ|p|² + Z(w)²`. With `v = 0` it is the relation of the
energies, `Z(u)² = σ|p|² + Z(w)²`.

Proof: the pointwise identities of §6.2 and the orthogonality in `IsPair.flux`. -/
def Excess.PairEnergy.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ : ℝ), IsCoeff (openSquare z l) ρ k →
    ∀ (p : Plane) (u w φ : Plane → ℝ) (Du Dw Dφ : Plane → Plane),
      IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ →
    ∀ (v : Plane → ℝ) (Dv : Plane → Plane), IsH1 (openSquare z l) v Dv →
      ⨍ x in openSquare z l, ρ x * ‖Dv x - Du x‖ ^ 2 =
        (⨍ x in openSquare z l, ρ x * ‖Dv x‖ ^ 2) -
          ⟪p, ⨍ x in openSquare z l, (flux ρ k Dv x + σ • Dv x)⟫ -
          (⨍ x in openSquare z l, ⟪flux ρ k Dv x, Dφ x⟫) + σ * ‖p‖ ^ 2 +
          ⨍ x in openSquare z l, ρ x * ‖Dw x‖ ^ 2

/-- (12.5), §12.1: an `𝐚`-harmonic and an `𝐚ᵗ`-harmonic function with the same boundary
values have the same energy. Proof: both are `⨍𝐚∇v·∇v*`, by `Bg.WeakSolH10` for the test function
`v - v*`. -/
def Excess.SameEnergy.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ), IsCoeff (openSquare z l) ρ k →
    ∀ (v v' : Plane → ℝ) (Dv Dv' : Plane → Plane),
      IsH1 (openSquare z l) v Dv → IsWeakSol (openSquare z l) ρ k 0 0 Dv →
      IsH1 (openSquare z l) v' Dv' → IsWeakSol (openSquare z l) ρ (-k) 0 0 Dv' →
      IsH10 (openSquare z l) (fun x => v x - v' x) (fun x => Dv x - Dv' x) →
      avgEnergy (openSquare z l) ρ Dv = avgEnergy (openSquare z l) ρ Dv'

/-- Lemma 12.1 (i), §12.1, proof §12.1. For the pair `(u, w)` of `V` and `p`:
`𝖥(V)p = ⨍(𝐚-σ)∇u`, `Z(w) ≤ ½ σ^{1/2} ℰ₀(V) |p|`, and `Z(u)² ≤ (2 + ℰ₀(V)²) |p|²` (§12.1). For every
`V`: `|𝖥(V)| ≤ 2(1 + ℰ₀(V)) ℰ₀(V)`; this uses that there is a pair (Lemma 6.1).

Proof: the minimizers of (3.9) for `(p, σp)` are `∇u + ∇w` and `𝐚∇u - 𝐚ᵗ∇w`; (6.7) with
`v = w` and (3.11). -/
def Excess.FluxDefectPair.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ E : ℝ), IsCoeff (openSquare z l) ρ k →
    σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E → defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E →
    OpNormLE (fluxDefect (openSquare z l) ρ k σ) (2 * (1 + E) * E) ∧
    ∀ (p : Plane) (u w φ : Plane → ℝ) (Du Dw Dφ : Plane → Plane),
      IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ →
      matVec (fluxDefect (openSquare z l) ρ k σ) p =
          ⨍ x in openSquare z l, (flux ρ k Du x - σ • Du x) ∧
        avgEnergy (openSquare z l) ρ Dw ≤ √σ / 2 * E * ‖p‖ ∧
        avgEnergy (openSquare z l) ρ Du ^ 2 ≤ (2 + E ^ 2) * ‖p‖ ^ 2

/-- Lemma 12.1 (ii), §12.1, proof §12.1: if `ψ` is `𝐚`-harmonic in `V` with the boundary
values `p·x`, then `|⨍(𝐚-σ)∇ψ - 𝖥(V)p| ≤ ℰ₀(V)² |p|`. Inputs: (i), (12.5) for `ψ - u` and `w`,
(3.11). -/
def Excess.FluxDefectAffine.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ E : ℝ), IsCoeff (openSquare z l) ρ k →
    σ ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E → defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E →
    ∀ (p : Plane) (ψ : Plane → ℝ) (Dψ : Plane → Plane), IsH1 (openSquare z l) ψ Dψ →
      IsWeakSol (openSquare z l) ρ k 0 0 Dψ →
      IsH10 (openSquare z l) (fun x => ψ x - ⟪p, x⟫) (fun x => Dψ x - p) →
      ‖(⨍ x in openSquare z l, (flux ρ k Dψ x - σ • Dψ x)) -
        matVec (fluxDefect (openSquare z l) ρ k σ) p‖ ≤ E ^ 2 * ‖p‖

/-- Lemma 12.1 (iii), §12.1, proof §12.1: the change of `σ`. The first claim is used
for cells and for whole excesses, by its application to each cell.

Inputs: (ii) for `σ` and `σ'` with the same `ψ` (`Bg.Dirichlet`), (6.8), (i),
Lemma 6.2 (i), `Coarse.defect_neg`. -/
def Excess.ChangeSigma.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ σ' E : ℝ),
    IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 → σ' ∈ Icc (1 / 2 : ℝ) 2 → 0 ≤ E →
    defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E →
    defect (openSquare z l) ρ k σ' ≤ ENNReal.ofReal (C * (E + |σ - σ'|)) ∧
    OpNormLE (fluxDefect (openSquare z l) ρ k σ' - fluxDefect (openSquare z l) ρ k σ -
      (σ - σ') • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (C * (E + |σ - σ'|) ^ 2)

/-- Lemma 12.1 (iv), §12.1, proof §12.1: the flux defect is additive up to squares of
defects. Here `𝒬_j(V)` is the family `cell z l j K`, and `E K` is an upper bound of the defect of
the cell.

Inputs: subadditivity of the quadratic forms (§3.3, `u.CG.subadditive`), (3.10) for the lower
bound `2σ` of the form at `(p, σp)` and `(q, -σq)`, `Excess.FluxDefectForm`, and the
Cauchy–Schwarz inequality for a nonnegative form. -/
def Excess.FluxDefectSum.Stmt : Prop :=
  ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ : ℝ), IsCoeff (openSquare z l) ρ k →
    σ ∈ Icc (1 / 2 : ℝ) 2 → ∀ (j : ℕ) (E : (Fin 2 → Fin (3 ^ j)) → ℝ),
    (∀ K, 0 ≤ E K ∧ defect (cell z l j K) ρ k σ ≤ ENNReal.ofReal (E K)) →
    OpNormLE (fluxDefect (openSquare z l) ρ k σ -
      (9 ^ j : ℝ)⁻¹ • ∑ K, fluxDefect (cell z l j K) ρ k σ) ((9 ^ j : ℝ)⁻¹ * ∑ K, E K ^ 2)

end PlanarDrift
