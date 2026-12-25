module

public import PlanarDrift.Defs.FlowChain

/-! The spaces of data and sources (`b.s7.localspace`, `x.s7.localspace`, `b.s7.torus`; §7.1,
§7.2, §7.3). `Defs/FlowSpace.lean` contains the definitions with the elementary proofs:
`LocalSpace.norm_ofH1`, `LocalSpace.toLp_ofH1`, `LocalSpace.norm_toLp_le`, and
`LocalSpace.negNorm_le_avgNorm`, which bounds the norm by that of `H¹`.

An operator between these spaces is given by its action on functions, almost everywhere; by the
first clause of `Flow.SpaceBasic.Stmt` this determines it. All constants are powers of the side
`ℓ`, so they are of the class `Λ`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

/-- `b.s7.localspace`: `H^{9/10}(U)` is a space of functions, "`H¹ ⊂ X ⊂ L²`". An element is
determined by its function in `U`; the function of `ofH1 h`, `h : IsH1 U f p`, is `f`; `H¹(U)` is
dense; and a source is determined by its function on the plane.

Proof. Injectivity: if `f_n ∈ H¹(U)` is a Cauchy sequence for `funNorm (1/10) 0 ℓ` which tends to
zero in `L²(U)`, then `∇f_n` tends to zero in `negNorm`. Test with `Ψ ∈ C_c^∞(U)`, and use that
every field `Ψ` with `posNorm (1/10) 0 ℓ Ψ ≤ 1` is a limit in `L²(U)` of test fields with a bounded
norm (cut off in a layer at the boundary, `Bg.LipLayer.Stmt`, and mollify). Density: the definition
of the completion. For sources: `outerPart`. -/
def Flow.SpaceBasic.Stmt : Prop :=
  (∀ ℓ : ℝ, 0 < ℓ →
    (∀ w w' : LocalSpace ℓ, w.fn =ᵐ[volume.restrict (openSquare 0 ℓ)] w'.fn → w = w') ∧
    (∀ (f : Plane → ℝ) (p : Plane → Plane) (h : IsH1 (openSquare 0 ℓ) f p),
      (LocalSpace.ofH1 h).fn =ᵐ[volume.restrict (openSquare 0 ℓ)] f) ∧
    ∀ (w : LocalSpace ℓ) (r : ℝ), 0 < r → ∃ (f : Plane → ℝ) (p : Plane → Plane)
      (h : IsH1 (openSquare 0 ℓ) f p), ‖w - LocalSpace.ofH1 h‖ < r) ∧
  ∀ u u' : SourceSpace, u.fn =ᵐ[volume] u'.fn → u = u'

/-- `b.s7.localspace`, cut-off, restriction and symmetries. (i) A source at `-x` has a datum at
`0`: extension by zero, and restriction to `U_0`. (ii) The product of a datum with a function `χ`
of class `C¹` which is supported in `(-1,1)²` is a source. (iii) A datum in a larger square gives
data at the points `x` whose squares are contained in it. (iv) A symmetry of the square acts on the
data as an isometry.

Proof. For functions in `H¹`, and then by density. (i), (iii): `TK.GridChange.Stmt` for the
gradient, with a ratio of the sides at most two, `log₂ ℓ` times, which gives a power of `ℓ`; a
source in `H¹` which vanishes outside `(-1,1)²` is extended by zero. (ii): `TK.Product.Stmt` for
`χ∇f`, and `f∇χ ∈ L²`. (iv): a symmetry permutes the cells of each generation. -/
def Flow.SpaceMaps.Stmt : Prop :=
  ∃ C : ℕ, ∀ ℓ : ℕ, 3 ≤ ℓ →
    (∀ x : Fin 2 → ℤ, ∃ J : SourceSpace →L[ℝ] LocalSpace ℓ, ‖J‖ ≤ C * (ℓ : ℝ) ^ C ∧
      ∀ u, (J u).fn =ᵐ[volume.restrict (openSquare 0 ℓ)] fun y => u.fn (y + latticePoint x)) ∧
    (∀ (χ : Plane → ℝ) (B : ℝ), ContDiff ℝ 1 χ → tsupport χ ⊆ openSquare 0 2 →
      (∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B) →
      ∃ M : LocalSpace ℓ →L[ℝ] SourceSpace, ‖M‖ ≤ C * (ℓ : ℝ) ^ C * B ∧
        ∀ w, (M w).fn =ᵐ[volume] fun y => χ y * w.fn y) ∧
    (∀ (ℓ' : ℕ) (x : Fin 2 → ℤ), ℓ + 2 * ‖x‖ ≤ ℓ' →
      ∃ J : LocalSpace ℓ' →L[ℝ] LocalSpace ℓ, ‖J‖ ≤ C * (ℓ' : ℝ) ^ C ∧
        ∀ w, (J w).fn =ᵐ[volume.restrict (openSquare 0 ℓ)] fun y => w.fn (y + latticePoint x)) ∧
    ∀ O : Plane ≃ₗᵢ[ℝ] Plane, IsSquareSymm O →
      ∃ S : LocalSpace ℓ →L[ℝ] LocalSpace ℓ, (∀ w, ‖S w‖ = ‖w‖) ∧
        ∀ w, (S w).fn =ᵐ[volume] w.fn ∘ O

/-- `b.s7.localspace`: the inclusion of the data in `L²(U)` is a limit of operators of finite rank,
the averages over the cells of generation `k`. This is the hypothesis of
`Bg.OperatorContinuity.Stmt`, and it gives the continuity in the operator norm of `b ↦ 𝖯^U(b)`.
Proof: `Bg.MultiscalePoincare.Stmt` and `Bg.FracDuality.Stmt` give the rate `3^{-9k/10}`
(logarithms aside). -/
def Flow.SpaceFinite.Stmt : Prop :=
  ∀ ℓ : ℝ, 0 < ℓ → ∃ (n : ℕ → ℕ) (φ : ∀ k, Fin (n k) → LocalSpace ℓ →L[ℝ] ℝ)
    (f : ∀ k, Fin (n k) → Lp ℝ 2 (squareMeasure 0 ℓ)),
    Tendsto (fun k => ∑ i, (φ k i).smulRight (f k i)) atTop (𝓝 (LocalSpace.toLp ℓ))

/-- `b.s7.torus`, §7.3 at `p = 0`: "`1-γ𝖧_0` is small on the constants, of size `θ`, and
invertible on the functions of mean zero". Let `u ∈ L²` vanish outside the square of side three,
and let `G` be the kernel of `(θ-σΔ)⁻¹`, `θ = K⁻²`. The sum of all translates of `G * u` by `ℤ²` is
`θ⁻¹ ∫u` plus a periodic function which is bounded in `H¹` of a period, uniformly in `K ≥ 1`; and
it changes by at most `C K⁻²` between `K` and `K' ∈ [K, 2K]`. (The square of side three contains a
period.)

Proof: the sum `v` solves `(θ-σΔ)v = ∑_n u(· + n)` and has the mean `θ⁻¹ ∫u` over a period
(`Bg.YukawaBasic.Stmt`); test the equation of `v` minus its mean with itself and use the inequality
of Poincaré on a period; the difference solves `(θ'-σΔ)(P'-P) = (θ-θ')P`. The factors `x_i` of
Lemma 7.6 are treated with `x_i (G*u) = G*(x_i u) - 2σ ∂_i G*G*u`. -/
def Flow.Torus.Stmt : Prop :=
  ∃ C : ℝ, ∀ (σ K K' : ℝ) (u : Plane → ℝ), σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → K ≤ K' → K' ≤ 2 * K →
    MemLp u 2 volume → (∀ x ∉ openSquare 0 3, u x = 0) →
    ∀ P : ℝ → Plane → ℝ, (∀ (k : ℝ) (x : Plane), P k x =
      (∑' n : Fin 2 → ℤ, ∫ y, σ⁻¹ * yukawa ((k ^ 2)⁻¹ / σ) (x + latticePoint n - y) * u y) -
        k ^ 2 * ∫ y, u y) →
    (∀ᵐ x, Summable fun n : Fin 2 → ℤ =>
      ∫ y, σ⁻¹ * yukawa ((K ^ 2)⁻¹ / σ) (x + latticePoint n - y) * u y) ∧
    ∃ p p' : Plane → Plane, IsH1 (openSquare 0 3) (P K) p ∧ IsH1 (openSquare 0 3) (P K') p' ∧
      h1Norm (openSquare 0 3) (P K) p ≤ ENNReal.ofReal C * eLpNorm u 2 volume ∧
      h1Norm (openSquare 0 3) (fun x => P K' x - P K x) (fun x => p' x - p x) ≤
        ENNReal.ofReal (C * (K ^ 2)⁻¹) * eLpNorm u 2 volume

end PlanarDrift
