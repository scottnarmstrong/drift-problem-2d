module

public import PlanarDrift.Defs.Gauged

/-! Section 8, Proposition 8.8 "Zero boundary values" (§8.3, proof §8.3), and
Remark Remark 8.14 (§8.5). Section 9 uses (i) at §9.3; Section 10 uses (ii) and (iii)
at §10.1. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace PlanarDrift

/-- Proposition 8.8 (i), §8.3. The statement is for `w = ρ_r v`: a solution `w ∈ H¹₀(U)` of `S² 𝓛* w
= 1` or of `S² 𝓛* w = ρ_r` satisfies `0 ≤ w ≤ C ρ_r`. By `Good.GaugeProduct` the functions `w` and
`v` are in `H¹₀(U)` together. `U` is any open subset of `½□`: the paper's proof uses the comparison
lemma only, and no property of a Lipschitz domain.
 Proof, §8.3: `Good.DensityNorm` with `f = 1` bounds the functions `1` and `ρ` in
`H^{-9/10}(□)`; `Good.PotentialBound`, `Good.PotentialOrder`, `Good.PotentialExists`,
`Good.GaugeAdjoint`. -/
def Good.ExitDensity.Stmt : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (η σ r δ : ℝ) (b : Drift) (x : Plane) (S : ℝ),
    IsGoodSquare η σ r δ b x S → δ ≤ δ₀ → ∀ U : Set Plane, IsOpen U →
    U ⊆ openSquare x (1 / 2 * S) → ∀ (w : Plane → ℝ) (p : Plane → Plane), IsH10 U w p →
      (IsWeakAdjointSol U η b 0 (fun _ => (S ^ 2)⁻¹) w p ∨
        IsWeakAdjointSol U η b 0 (fun y => (S ^ 2)⁻¹ * density η b r y) w p) →
      ∀ᵐ y ∂volume.restrict U, 0 ≤ w y ∧ w y ≤ C * density η b r y

/-- Proposition 8.8 (ii), §8.3: the mean exit time `τ` from the disk with radius `4s` is at least
`c s²`
in the disk with radius `s`, for `S/64 ≤ s ≤ S/16`.

Proof, §8.3, assembled in `Proofs/Good/AssemblyExit.lean`: `Good.DirichletGauged` with `f =
1`, `h = 0` in the unit of a square with side `8s` and the domain `B_{1/2}` (`Good.Disk`) bounds the
difference to `G = (16s² - |y-x|²)/(4σ)` in `L²`. The norm of `L²` does not control lines, so the
step to a point `y₀` is different: Proposition 6.7 for `τ - G(y₀)` in a square of side `κs` around
`y₀`, with a small universal `κ`. The equation has no term of order zero, and its right side `ρ` is
the divergence of `(y-y₀)/2 + r²𝐞`. So `δ₀` depends on `κ`. -/
def Good.ExitTime.Stmt : Prop :=
  ∃ δ₀ c : ℝ, 0 < δ₀ ∧ 0 < c ∧ ∀ (η σ r δ : ℝ) (b : Drift) (x : Plane) (S s : ℝ),
    IsGoodSquare η σ r δ b x S → δ ≤ δ₀ → S / 64 ≤ s → s ≤ S / 16 →
    ∀ (τ : Plane → ℝ) (p : Plane → Plane), IsH10 (ball x (4 * s)) τ p →
      IsWeakDriftSol (ball x (4 * s)) η b 0 (fun _ => 1) τ p →
      ∀ᵐ y ∂volume.restrict (ball x s), c * s ^ 2 ≤ τ y

/-- Proposition 8.8 (iii), §8.3: the solution `u` of `𝓛u = 0` in `B_{2s}(x) ∖ B̄_{s/2}(x)` with the
boundary values one on the inner and zero on the outer circle is at least `1/4` on the circle of
radius `s`. The boundary values are those of a function `h ∈ C_c^∞(B_{2s}(x))` which is one on the
closed small disk; every such `h` is allowed, and they give the same `u`.
 Proof: `Good.DirichletGauged` for an annulus (`Good.Disk`), with the limit `log(2s/|y-x|)/log 4`,
which is `1/2` on the circle; then as for (ii), with `u` in the place of `τ` and no right side. -/
def Good.ExitRing.Stmt : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (η σ r δ : ℝ) (b : Drift) (x : Plane) (S s : ℝ),
    IsGoodSquare η σ r δ b x S → δ ≤ δ₀ → S / 64 ≤ s → s ≤ S / 16 →
    ∀ (u h : Plane → ℝ) (p q : Plane → Plane), IsTest (ball x (2 * s)) h →
      (∀ y ∈ closedBall x (s / 2), h y = 1) → IsH1 (annulus x (s / 2) (2 * s)) u p →
      IsH10 (annulus x (s / 2) (2 * s)) (fun y => u y - h y) q →
      IsWeakDriftSol (annulus x (s / 2) (2 * s)) η b 0 0 u p →
      ContinuousOn u (annulus x (s / 2) (2 * s)) → ∀ y, dist y x = s → 1 / 4 ≤ u y

/-- `u.s8.disk`, used at §8.3: disks and annuli are Lipschitz domains. -/
def Good.Disk.Stmt : Prop :=
  ∀ (x : Plane) (R : ℝ), 0 < R → IsLipschitzDomain (ball x R) ∧
    ∀ R' : ℝ, 0 < R' → R' < R → IsLipschitzDomain (annulus x R' R)

/-- Remark 8.14, §8.5: the solutions in an open set `V`, and hence all events which are
defined by a property of them, are determined by the class of the drift in `V`. For the suprema over
positive solutions the measurability for the information in `V` is `Density.SupMeasurable.Stmt`; for
one solution with fixed boundary values it is `Killed.Local` of part Model. -/
def Good.Locality.Stmt : Prop :=
  ∀ (η : ℝ) (V : Set Plane) (b b' : Plane → Plane), MeasurableSet V →
    b =ᵐ[volume.restrict V] b' →
    posSols η b V = posSols η b' V ∧ fluxSols η b V = fluxSols η b' V ∧
    ∀ (θ : ℝ) (f u : Plane → ℝ) (p : Plane → Plane),
      IsWeakDriftSol V η b θ f u p ↔ IsWeakDriftSol V η b' θ f u p

end PlanarDrift
