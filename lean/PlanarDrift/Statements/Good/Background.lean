module

public import PlanarDrift.Defs.Sobolev

/-! Section 8: a background fact which only this part and the proof of Theorem A need. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- `b.sup.drift`: in a bounded open set `U`, for `|β| ≤ B` and `σ ∈ [1/2, 2]`, the solution of
`-σΔu + β·∇u = f` with zero boundary values satisfies `sup |u| ≤ C(U, B) ‖f‖_{L²(U)}`. It replaces
the quotation of Gilbarg–Trudinger, Theorem 8.16, at §4.6. For `h ∈ H²(U)` the user applies it to
`u - h`, whose right side `f + σΔh - β·∇h` is in `L²(U)`; so the embedding of `H²` in the continuous
functions is not needed. With `β = 0` it is the bound for `ū`. Existence is `u.model.killed.exist`
or `Bg.LaxMilgram`; these have no bound with a constant that is uniform in `β`.
 Proof: `(i)` For a mass `Λ = C B²` the solution `v` of `-σΔv + β·∇v + Λv = f` in `H¹₀(U)` satisfies
`sup |v| ≤ C ‖f‖`: test with `(v-m)₊`, absorb the drift, and use `Bg.SobolevW11`, which gives `|{v >
m'}| (m'-m) ≤ C ‖f‖ |{v > m}|^{3/2}`, and `Bg.Iteration`. `(ii)` `u - v` has the right side `Λv`,
which is bounded, so the function `sup|Λv| (e^{μD} - e^{μ(x₁ + D)})/c`, with `U ⊆ B_D` and `μ = 4B +
1`, bounds `±(u-v)`, by the maximum principle. -/
def Good.SupDrift.Stmt : Prop :=
  ∀ U : Set Plane, IsOpen U → Bornology.IsBounded U → ∀ B : ℝ, ∃ C : ℝ,
    ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ β : Plane → Plane, AEStronglyMeasurable β (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict U, ‖β x‖ ≤ B) → ∀ f u : Plane → ℝ, MemLp f 2 (volume.restrict U) →
        SolvesDirichlet U σ β f 0 u →
        ∀ᵐ x ∂volume.restrict U, ENNReal.ofReal |u x| ≤
          ENNReal.ofReal C * eLpNorm f 2 (volume.restrict U)

end PlanarDrift
