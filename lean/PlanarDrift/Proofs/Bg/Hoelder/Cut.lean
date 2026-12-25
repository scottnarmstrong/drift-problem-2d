module

public import PlanarDrift.Defs.Sobolev
import PlanarDrift.Proofs.Bg.Elementary.Cutoff
import PlanarDrift.Proofs.Bg.Spaces.Test

/-! Cutoff functions between two squares, with a bound for the gradient. Tool for `Bg.SobolevW11`
and `Bg.InteriorHolder` (§10.1, §6.4). -/

public section

open MeasureTheory Set Filter Topology
open scoped Gradient

namespace PlanarDrift.Hoelder

/-- The first order case of `Bg.Cutoff`. -/
theorem exists_cutoff : ∃ K : ℝ, 0 < K ∧ ∀ (z : Plane) (a b : ℝ), 0 ≤ a → a < b →
    ∃ θ : Plane → ℝ, IsTest (openSquare z b) θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      (∀ x, (∀ i, |x i - z i| ≤ a / 2) → θ x = 1) ∧ (∀ x ∈ openSquare z a, ∇ θ x = 0) ∧
      ∀ x, ‖∇ θ x‖ ≤ K / (b - a) := by
  obtain ⟨C, hC⟩ := Bg.Cutoff.proof
  refine ⟨max (C 1) 1, by positivity, fun z a b ha hab => ?_⟩
  obtain ⟨θ, h1, h2, h3, h4⟩ := hC z a b ha hab
  refine ⟨θ, h1, h2, h3, fun x hx => ?_, fun x => ?_⟩
  · have : θ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(Spaces.isOpen_openSquare z a).mem_nhds hx] with y hy
      exact h3 y fun i => (hy i).le
    rw [this.gradient_eq]
    simp
  · have h := h4 1 x
    rw [norm_iteratedFDeriv_one, pow_one] at h
    have e : ‖∇ θ x‖ = ‖fderiv ℝ θ x‖ := by simp [gradient]
    rw [e]
    refine h.trans ?_
    have : 0 < b - a := by linarith
    gcongr
    exact le_max_left _ _

end PlanarDrift.Hoelder
