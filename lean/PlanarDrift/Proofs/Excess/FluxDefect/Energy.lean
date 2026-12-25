module

public import PlanarDrift.Statements.Elliptic.Coarse
public import PlanarDrift.Statements.Excess.FluxDefect
public import PlanarDrift.Proofs.Excess.FluxDefect.Basic

/-! Two facts about energies: targets `Excess.PairEnergy` (12.4), §12.1, and
`Excess.SameEnergy` (12.5), §12.1. -/

public section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
open PlanarDrift.Contraction (average_mul)

namespace PlanarDrift

open FluxDefect

namespace FluxDefect

open Spaces

variable {z : Plane} {l : ℝ} {ρ k : Plane → ℝ} {σ : ℝ} {p : Plane} {u w φ : Plane → ℝ}
  {Du Dw Dφ : Plane → Plane}

/-- The field `σp` against a gradient: `⨍ (𝐚∇u - 𝐚ᵗ∇w)·∇v = σ p·⨍∇v`. -/
theorem pair_flux_grad (hc : IsCoeff (openSquare z l) ρ k)
    (h : IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ) {v : Plane → ℝ} {Dv : Plane → Plane}
    (hv : IsH1 (openSquare z l) v Dv) :
    (⨍ x in openSquare z l, ⟪flux ρ k Du x, Dv x⟫) -
      (⨍ x in openSquare z l, ⟪flux ρ (-k) Dw x, Dv x⟫) = σ * ⟪p, ⨍ x in openSquare z l, Dv x⟫ := by
  have h0 := h.flux.2 v Dv hv
  have a := DirichletAux.integrable_inner (memLp_flux hc h.isH1_left.gradMemLp) hv.gradMemLp
  have b := DirichletAux.integrable_inner (memLp_flux (isCoeff_neg hc) h.isH1_right.gradMemLp)
      hv.gradMemLp
  have c := DirichletAux.integrable_inner (memLp_const_sq (z := z) (l := l) p) hv.gradMemLp
  have h1 : ⨍ x in openSquare z l,
      ⟪flux ρ k Du x - flux ρ (-k) Dw x - σ • p, Dv x⟫ = 0 := by
    rw [setAverage_eq, h0, smul_zero]
  simp only [inner_sub_left, real_inner_smul_left] at h1
  rw [avg_sub (int_sub a b) (c.const_mul σ), avg_sub a b, average_mul,
    avg_inner p (integrable_sq hv.gradMemLp)] at h1
  linarith

/-- (6.8) for `𝐦 = 𝐚ᵗ`, §6.2, for every real `σ`. -/
theorem pair_gradient (hc : IsCoeff (openSquare z l) ρ k)
    (h : IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ) {v : Plane → ℝ} {Dv : Plane → Plane}
    (hv : IsH1 (openSquare z l) v Dv) :
    ⟪p, ⨍ x in openSquare z l, (flux ρ k Dv x + σ • Dv x)⟫ =
      2 * (⨍ x in openSquare z l, ρ x * ⟪Dv x, Du x⟫) -
        ⨍ x in openSquare z l, ⟪flux ρ k Dv x, Dφ x⟫ := by
  have h1 := pair_flux_grad hc h hv
  have hf := memLp_flux hc hv.gradMemLp
  have a := DirichletAux.integrable_inner (memLp_flux hc h.isH1_left.gradMemLp) hv.gradMemLp
  have b := DirichletAux.integrable_inner (memLp_flux (isCoeff_neg hc) h.isH1_right.gradMemLp)
      hv.gradMemLp
  have c := DirichletAux.integrable_inner (memLp_const_sq (z := z) (l := l) p) hf
  have d := DirichletAux.integrable_inner hf h.isH10.gradMemLp
  have m := integrable_rho_inner hc hv.gradMemLp h.isH1_left.gradMemLp
  have key : ∀ᵐ x ∂volume.restrict (openSquare z l),
      ⟪p, flux ρ k Dv x⟫ + ⟪flux ρ k Dv x, Dφ x⟫ =
        2 * (ρ x * ⟪Dv x, Du x⟫) - (⟪flux ρ k Du x, Dv x⟫ - ⟪flux ρ (-k) Dw x, Dv x⟫) := by
    filter_upwards [h.sum_grad] with x hx
    rw [real_inner_comm, ← inner_add_right, ← hx, inner_add_right, inner_flux_comm Dv Dw,
      inner_flux Dv, inner_flux Du, inner_rot_comm (Du x) (Dv x), real_inner_comm (Dv x) (Du x)]
    ring
  have e := avg_congr key
  rw [avg_add c d, avg_sub (m.const_mul 2) (int_sub a b), avg_sub a b, average_mul,
    avg_inner p (integrable_sq hf)] at e
  rw [(avg_flux hc σ hv.gradMemLp).1, inner_add_right, real_inner_smul_right]
  linarith

/-- The average of `∇u + ∇w` is `p`. -/
theorem pair_avg_sum (hl : 0 < l) (h : IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ) :
    (⨍ x in openSquare z l, Du x) + ⨍ x in openSquare z l, Dw x = p := by
  rw [← avg_add (integrable_sq h.isH1_left.gradMemLp) (integrable_sq h.isH1_right.gradMemLp),
    avg_congr h.sum_grad, avg_add (integrable_sq (memLp_const_sq p))
      (integrable_sq h.isH10.gradMemLp), avg_const hl, avg_grad_H10 h.isH10, add_zero]

/-- `Z(u)² = σ|p|² + Z(w)²`, §6.2, for every real `σ`. -/
theorem pair_energy (hl : 0 < l) (hc : IsCoeff (openSquare z l) ρ k)
    (h : IsPair (openSquare z l) ρ k σ p u w φ Du Dw Dφ) :
    ⨍ x in openSquare z l, ρ x * ‖Du x‖ ^ 2 =
      σ * ‖p‖ ^ 2 + ⨍ x in openSquare z l, ρ x * ‖Dw x‖ ^ 2 := by
  have h1 := pair_flux_grad hc h h.isH1_left
  have h2 := pair_flux_grad hc h h.isH1_right
  have h3 := congrArg (fun q => σ * ⟪p, q⟫) (pair_avg_sum hl h)
  simp only [inner_add_right, real_inner_self_eq_norm_sq] at h3
  simp only [DirichletAux.inner_flux_self, inner_flux_comm Dw Du, neg_neg] at h1 h2
  linarith

end FluxDefect

/-- (12.4), §12.1. -/
theorem Excess.PairEnergy.proof : Excess.PairEnergy.Stmt := by
  intro z l hl ρ k σ hc p u w φ Du Dw Dφ hpair v Dv hv
  have h2 := pair_energy hl hc hpair
  have h3 := pair_gradient hc hpair hv
  have iv := integrable_rho_sq hc hv.gradMemLp
  have iu := integrable_rho_sq hc hpair.isH1_left.gradMemLp
  have im := integrable_rho_inner hc hv.gradMemLp hpair.isH1_left.gradMemLp
  have e : ∀ x, ρ x * ‖Dv x - Du x‖ ^ 2 =
      (ρ x * ‖Dv x‖ ^ 2 - 2 * (ρ x * ⟪Dv x, Du x⟫)) + ρ x * ‖Du x‖ ^ 2 := fun x => by
    rw [norm_sub_sq_real]; ring
  simp only [e]
  rw [avg_add (int_sub iv (im.const_mul 2)) iu, avg_sub iv (im.const_mul 2), average_mul, h2]
  linarith

/-- (12.5), §12.1. -/
theorem Excess.SameEnergy.proof_of (hW : Bg.WeakSolH10.Stmt) : Excess.SameEnergy.Stmt := by
  intro z l hl ρ k hc v v' Dv Dv' hv hs hv' hs' h0
  have a := avg_flux_H10 hW hc hv.gradMemLp hs h0
  have b := avg_flux_H10 hW (isCoeff_neg hc) hv'.gradMemLp hs' h0
  simp only [inner_sub_right, DirichletAux.inner_flux_self] at a b
  rw [avg_sub (integrable_rho_sq hc hv.gradMemLp)
    (DirichletAux.integrable_inner (memLp_flux hc hv.gradMemLp) hv'.gradMemLp)] at a
  rw [avg_sub (DirichletAux.integrable_inner (memLp_flux (isCoeff_neg hc) hv'.gradMemLp)
      hv.gradMemLp)
    (integrable_rho_sq hc hv'.gradMemLp)] at b
  simp only [inner_flux_comm Dv Dv'] at a
  rw [avgEnergy, avgEnergy]
  congr 1
  linarith

end PlanarDrift
