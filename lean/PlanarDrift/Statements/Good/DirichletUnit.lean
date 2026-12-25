module

public import PlanarDrift.Statements.Good.Dirichlet

/-! The parts of `Good.DirichletWeighted` and `Good.DirichletCompact`, for Section 13, §13.3,
in a gauged square of side one with centre `0`. The change of units and the passage from good
squares to gauged ones are in `Proofs/Sharp/Rate/Good.lean`. The proofs continue that of
Proposition 4.6, `dirichlet_unit` in `Proofs/Good/AssemblyDirichlet.lean`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- The solutions `u` and `v` of the two problems of Proposition 4.6, §4.3, after multiplication
of the first equation by the density: `-∇·(𝐚∇u) + 𝐞·∇u = ρf` and `-σΔv = f` in `U`, with `u = v = h`
on `∂U`. The gradients of `f`, `h`, `u`, `v` are `p`, `ph`, `pu`, `pv`. -/
structure IsDirichletPair (U : Set Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (σ : ℝ)
    (f h u v : Plane → ℝ) (p ph pu pv : Plane → Plane) (H : Fin 2 → Plane → Plane) : Prop where
  source : IsH1 U f p
  boundary : IsH2 U h ph H
  isH1 : IsH1 U u pu
  boundary_eq : ∃ q, IsH10 U (fun x => u x - h x) q
  eqn : IsGaugedSol U ρ k e 0 (fun x => ρ x * f x) pu
  isH1_hom : IsH1 U v pv
  boundary_eq_hom : ∃ q, IsH10 U (fun x => v x - h x) q
  eqn_hom : IsWeakSol U (fun _ => σ) 0 0 f pv

/-- The dual problem for the weight `dist^{-5/4}`: the solution `ψ` of `-Δψ = g₀ dist^{-5/4}` in
`{dist > τ}`, `= 0` elsewhere. The bounds do not depend on `τ`; so no question of convergence at the
boundary occurs.

Proof: as `exists_dual_solution` in `Proofs/Good/AssemblyDual.lean`. `Bg.LipLayerStrong` with `s =
5/4` and `g = g₀ 1_{dist > τ}` gives the energy `C t^{3/8} A` in the layers of width `t`, and the
sum over the layers of widths `2⁻ᵏ` converges with the weight `dist^{-1/24}`. For `ψ` use
`Bg.LipH10Layer`. (`exists_weight` of `Proofs/Good/Dirichlet/Weight.lean` asks for a power of `t` of
at least `1/2`; the same proof works for `3/8`.) -/
def Good.DualWeighted.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → U ⊆ openSquare 0 1 → ∃ K : ℝ, 0 < K ∧
    ∀ (g₀ : Plane → ℝ) (τ A : ℝ), MemLp g₀ 2 (volume.restrict U) → 0 < τ →
      A = ∫ x in {x ∈ U | τ < Metric.infDist x Uᶜ},
        g₀ x ^ 2 * Metric.infDist x Uᶜ ^ (-(5 / 4) : ℝ) →
      ∃ (ψ : Plane → ℝ) (s : Plane → Plane), IsH10 U ψ s ∧
        (∀ w q, IsH10 U w q → ∫ x in U, ⟪s x, q x⟫ = ∫ x in {x ∈ U | τ < Metric.infDist x Uᶜ},
          g₀ x * Metric.infDist x Uᶜ ^ (-(5 / 4) : ℝ) * w x) ∧
        ∫ x in U, ‖s x‖ ^ 2 ≤ K * A ∧ ∫ x in U, ψ x ^ 2 ≤ K * A ∧
        ∫⁻ x in U, ‖s x‖ₑ ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ≤
          ENNReal.ofReal (K * A) ∧
        ∫⁻ x in U, ‖ψ x‖ₑ ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(1 / 24) : ℝ)) ≤
          ENNReal.ofReal (K * A)

/-- `Good.DirichletWeighted` in the unit square: `u - v` in `L²(U)` with the weight `dist^{-5/4}`.

Proof: that of `dirichlet_unit`, with the dual solution of `Good.DualWeighted` for `g₀ = u - v`, and
then `τ → 0` by monotone convergence. The left side of the identity is `σ A`; the identity
`dirichlet_identity` needs the right side `g₀ · (dist^{-5/4} 1_{dist > τ} g₀)` in place of `g₀ ·
g₀`. In the term with `(𝐚-σ)∇u`, `Bg.InteriorHalf` in a Whitney square of side `ℓ` contains `ℓ |g₀|
dist^{-5/4} ≤ |g₀| dist^{-1/4}`, whose square with the weight `dist^{-1/24}` is at most a constant
times `g₀² dist^{-5/4}`. -/
def Good.WeightedUnit.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → U ⊆ openSquare 0 1 → ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
    ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ),
      IsGaugedSquare η b ρ k e σ r δ 0 1 → δ ≤ δ₀ →
    ∀ (f h u v : Plane → ℝ) (p ph pu pv : Plane → Plane) (H : Fin 2 → Plane → Plane),
      IsDirichletPair U ρ k e σ f h u v p ph pu pv H →
      (∫⁻ x in U, ‖u x - v x‖ₑ ^ 2 * ENNReal.ofReal (Metric.infDist x Uᶜ ^ (-(5 / 4) : ℝ))) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * δ) * (h1Norm U f p + h2Norm U h ph H)

/-- The interior regularity of `u - v`: in a square `W` of side `ℓ` with `4W ⊆ U` its distance from
the averages over the cells of generation `i` is at most `C δ 3^{-9i/10}`. The constant depends on
`ℓ`, and `δ₀` does not.

Proof: `-σΔ(u-v) = ∇·G + q` with `G = (𝐚-σ)∇u + r² f 𝐞` and `q = -r² 𝐞·∇f - 𝐞·∇u`, since
`(ρ-1) f = r² f ∇·𝐞`. The norms of `G` and `q` of order `-1/10` in `2W` are at most
`C δ` times the norms of the data: `Good.WhitneyLocal`, `TK.Product`, `Good.DirichletEnergy`, and
`r²|𝐞| ≤ δ`. Let `y ∈ H¹₀(2W)` solve the same equation; `TK.NormsDual` bounds `funNorm (1/10)` of
`y`. The rest `u - v - y` solves the homogeneous equation, and the inequality of
Caccioppoli bounds it by its norm in `L²(2W)`, which is that of `u - v` (Proposition 4.6,
`dirichlet_unit`) and of `y`. Then `TK.GridChange` and `TK.NormsGradient` in `W`. -/
def Good.InteriorUnit.Stmt : Prop :=
  ∀ U : Set Plane, IsLipschitzDomain U → U ⊆ openSquare 0 1 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ ℓ : ℝ, 0 < ℓ → ∃ C : ℝ, 0 < C ∧
    ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ),
      IsGaugedSquare η b ρ k e σ r δ 0 1 → δ ≤ δ₀ →
    ∀ (f h u v : Plane → ℝ) (p ph pu pv : Plane → Plane) (H : Fin 2 → Plane → Plane),
      IsDirichletPair U ρ k e σ f h u v p ph pu pv H →
      ∀ y : Plane, openSquare y (4 * ℓ) ⊆ U → ∀ i : ℕ,
        eLpNorm (fun x => (u x - v x) - cellMean y ℓ i (fun x => u x - v x) x) 2
            (volume.restrict (openSquare y ℓ)) ≤
          ENNReal.ofReal (C * δ * (3 : ℝ) ^ (-(9 / 10 * i) : ℝ)) *
            (h1Norm U f p + h2Norm U h ph H)

end PlanarDrift
