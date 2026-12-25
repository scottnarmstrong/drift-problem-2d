module

public import PlanarDrift.Defs.Coarse
public import PlanarDrift.Defs.Gauge
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! Section 12, deterministic part: the energy `Z_U`, pairs of solutions, the flux defect (12.2),
the corrected flux defect (12.9), and local gauges (§§12–12.3).

**Conventions.** The field `𝐚 = ρ I - k J` is the pair `(ρ, k)`, its transpose the pair `(ρ, -k)`.
Functions in `H¹` are given with their gradients. A function with the gradient `p` is `𝐚`-harmonic
in `V` if `IsWeakSol V ρ k 0 0 p`, and `𝐚ᵗ`-harmonic if `IsWeakSol V ρ (-k) 0 0 p`.

**Matrices.** The flux defects are `2 × 2` matrices. `|A| ≤ δ` in the paper is `OpNormLE A δ`, a
bound of the operator norm; so no norm on matrices is used. -/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace PlanarDrift

/-! ### Matrices -/

/-- The vector `A p`. -/
noncomputable def matVec (A : Matrix (Fin 2) (Fin 2) ℝ) (p : Plane) : Plane :=
  WithLp.toLp 2 (A.mulVec fun j => p j)

/-- `|A| ≤ δ` in the operator norm: `|A p| ≤ δ |p|` for every `p`. -/
def OpNormLE (A : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) : Prop := ∀ p : Plane, ‖matVec A p‖ ≤ δ * ‖p‖

/-- The matrix of the rotation `J` (`rot` of `Defs/Basic.lean`). -/
def rotMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-! ### Energies and pairs -/

/-- `Z_V(v) = (⨍_V ρ |∇v|²)^{1/2}`, §12.1, for a function `v` with the gradient `p`. For a
square of side `l` it is `l⁻¹ energyNorm V ρ p`. -/
noncomputable def avgEnergy (V : Set Plane) (ρ : Plane → ℝ) (p : Plane → Plane) : ℝ :=
  √(⨍ x in V, ρ x * ‖p x‖ ^ 2)

/-- `(u, w)` is the pair of `V` and `p` for the field `𝐚 = (ρ, k)`, with `φ = u + w - p·x`, §12.1.
It is the pair of Lemma 6.1 for `𝐦 = 𝐚ᵗ`: `u` is `𝐚`-harmonic, `w` is `𝐚ᵗ`-harmonic, `φ ∈ H¹₀(V)`,
and the field `𝐚∇u - 𝐚ᵗ∇w` (the minimizer `G` of (3.9) for the data `(p, σp)`) is in `σp +
(∇H¹(V))^⊥`.

These properties determine `∇u`, `∇w`, `∇φ` almost everywhere, and the identities (6.7),
(6.8) and `Z_V(u)² = σ|p|² + Z_V(w)²` follow from them by algebra. That there is a
pair is l.TK.pairs. For the pair of Lemma 6.1 for a general `𝐦 = (ρ, k)` write `(ρ, -k)` here. -/
structure IsPair (V : Set Plane) (ρ k : Plane → ℝ) (σ : ℝ) (p : Plane) (u w φ : Plane → ℝ)
    (Du Dw Dφ : Plane → Plane) : Prop where
  isH1_left : IsH1 V u Du
  isH1_right : IsH1 V w Dw
  isH10 : IsH10 V φ Dφ
  sum_eq : ∀ᵐ x ∂volume.restrict V, u x + w x = ⟪p, x⟫ + φ x
  sum_grad : ∀ᵐ x ∂volume.restrict V, Du x + Dw x = p + Dφ x
  harmonic_left : IsWeakSol V ρ k 0 0 Du
  harmonic_right : IsWeakSol V ρ (-k) 0 0 Dw
  flux : IsOrthGradients V fun x => flux ρ k Du x - flux ρ (-k) Dw x - σ • p

/-! ### Flux defects -/

/-- The flux defect `𝖥(V; 𝐚, σ)` of (12.2), §12.1, by its entries `eᵢ·𝖥eⱼ = ½ 𝐩·𝐀(V;𝐚)𝐪` with
`𝐩 = (eⱼ, σeⱼ)`, `𝐪 = (eᵢ, -σeᵢ)`. The bilinear form is written as `¼(𝐀[𝐩+𝐪] - 𝐀[𝐩-𝐪])`, where
`𝐀[·]` is the quadratic form `coarseForm`. That (12.2) then holds for all vectors `p`, `q` is
`Excess.FluxDefectForm.Stmt` (it needs that `coarseForm` is a quadratic form). -/
noncomputable def fluxDefect (V : Set Plane) (ρ k : Plane → ℝ) (σ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  let a : Plane := EuclideanSpace.single i 1
  let c : Plane := EuclideanSpace.single j 1
  (coarseForm V ρ k (c + a) (σ • (c - a)) - coarseForm V ρ k (c - a) (σ • (c + a))) / 8

/-- The corrected flux defect (12.9), §12.3:
`𝖥̃(V; 𝐚, σ) = 𝖥(V; 𝐚, σ) - σ ⨍_V (ρ-1) I + ⨍_V k J`. -/
noncomputable def correctedFluxDefect (V : Set Plane) (ρ k : Plane → ℝ) (σ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fluxDefect V ρ k σ - (σ * ⨍ x in V, (ρ x - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (⨍ x in V, k x) • rotMatrix

/-! ### Local gauges -/

/-- `(ρ, k, e)` satisfies in the open set `U` the identities of the gauge at the length `r` for the
drift `β` (`= η𝐛`): (3.3), the definition of the stream function, and (3.4),
§3.1. The proof of Lemma 12.3 uses nothing else about the two gauges ("the argument is
local", §12.3). So two drifts which are equal in `U` are one `β`, and no resolvent occurs in the
deterministic lemmas. The gauges of a drift have these properties in every bounded open set:
`Excess.LocalGauge.Stmt`. -/
structure IsLocalGauge (U : Set Plane) (r : ℝ) (β : Plane → Plane) (ρ k : Plane → ℝ)
    (e : Plane → Plane) : Prop where
  isCoeff : IsCoeff U ρ k
  contDiffOn : ContDiffOn ℝ 1 e U
  /-- (3.3): `r² ∇·e = ρ - 1`. -/
  divergence_eq : ∀ x ∈ U, r ^ 2 * divergence e x = ρ x - 1
  /-- `k = r² curl e`, (3.1). -/
  curl_eq : ∀ x ∈ U, r ^ 2 * curl e x = k x
  /-- (3.4): `ρβ = e - ∇ρ - J∇k`. -/
  current : ∃ p q, IsH1 U ρ p ∧ IsH1 U k q ∧
    ∀ᵐ x ∂volume.restrict U, ρ x • β x = e x - p x - rot (q x)

end PlanarDrift
