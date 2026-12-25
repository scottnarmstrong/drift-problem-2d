module

public import PlanarDrift.Proofs.Good.AssemblyBasic
public import PlanarDrift.Statements.Good.DirichletLarge

/-! Target `Good.DirichletLarge`: Proposition 4.6, §4.3, for squares of side `S ≥ r`, with the
norm of `L²(U)`. The square with centre `0` and side `S` is `δ`-good at the length `r`, so it is a
gauged square with `C₁δ` in place of `δ` (`Good.OfGood`), and `Good.DirichletGauged` applies with
`z = 0`, `l = S`. The constants `δ₀`, `C` come from these two statements, so they depend on `U` only
and not on `S/r`. `Good.Dirichlet` is the case `S = r`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

/-- Proposition 4.6 for `S ≥ r`, §4.3, from its form for gauged squares. -/
theorem Good.DirichletLarge.proof_of (hG : Good.OfGood.Stmt) (hD : Good.DirichletGauged.Stmt) :
    Good.DirichletLarge.Stmt := by
  intro U hU hU1
  obtain ⟨C₁, hC₁, hG⟩ := hG
  obtain ⟨δ₀, C, hδ₀, hC, hD⟩ := hD U hU hU1
  have hC₁' : 0 < C₁ := one_pos.trans_le hC₁
  refine ⟨min (δ₀ / C₁) 1, C * C₁, by positivity, by positivity,
    fun μ η r S δ b hη hr hS hσ hδ hδ' hg f h u v p ph H hf hh hu hv => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 : δ * C₁ ≤ δ₀ := (le_div_iff₀ hC₁').1 (hδ'.trans (min_le_left _ _))
  have hsq : IsGoodSquare η (runningDiffusivity μ η r) r δ b 0 S :=
    IsGoodAt.isGoodSquare hg hη hr0 hS hσ ⟨hδ, hδ'.trans (min_le_right _ _)⟩
  have := hD η b _ _ _ _ r (C₁ * δ) 0 S (hG η _ r δ b 0 S hsq) (by linarith) f h u v p ph H hf hh
    (by simpa only [zero_add] using hu) hv
  rwa [← mul_assoc] at this

/-- The statement for `S = r` follows from the one for `S ≥ r`. -/
theorem Good.Dirichlet.of_dirichletLarge (h : Good.DirichletLarge.Stmt) : Good.Dirichlet.Stmt := by
  intro U hU hU1
  obtain ⟨δ₀, C, hδ₀, hC, h⟩ := h U hU hU1
  exact ⟨δ₀, C, hδ₀, hC, fun μ η r δ b hη hr => h μ η r r δ b hη hr le_rfl⟩

end PlanarDrift
