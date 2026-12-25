module

public import PlanarDrift.Statements.Elliptic.Interior
public import PlanarDrift.Proofs.Flow.Square.Cutoff
public import PlanarDrift.Proofs.Flow.Square.DriftTested
public import PlanarDrift.Proofs.Flow.Square.CellSquare
public import PlanarDrift.Proofs.Flow.Square.Equation
public import PlanarDrift.Proofs.Elliptic.Restrict
import PlanarDrift.Proofs.Residual.Tests.HaloNorm
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Lemma 7.2, §7.1: the interior estimate in one cell of the frame, for a solution of
(6.5) with `c₂ = 0`, `c₃ = -1` and `𝐠 = 0`. In place of the integration by parts of the
term `∫ φ² w 𝐞·∇w` of the paper we use that it is small; so the identity `∇·𝐞 = ρ - 1` does not
occur here, and the two equations of the lemma are one case. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowSquare

/-- A solution in the square with centre `z` and side `ℓ`, for a field whose excess in squares of
side at least one is at most `δ`, and a residual which is at most `δ`, uniformly in `ℓ`. -/
structure IsFrameSol (δ : ℝ) (z : Plane) (ℓ : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane) (σ c₁ : ℝ)
    (w : Plane → ℝ) (p : Plane → Plane) : Prop where
  coeff : IsCoeff (openSquare z ℓ) ρ k
  sigma : σ ∈ Icc (1 / 2 : ℝ) 2
  excess : ∀ (y : Plane) (h : ℝ), 1 ≤ h → openSquare y h ⊆ openSquare z ℓ →
    excess y h ρ k σ ≤ ENNReal.ofReal δ
  meas : AEStronglyMeasurable e (volume.restrict (openSquare z ℓ))
  sup : ∀ x ∈ openSquare z ℓ, ‖e x‖ ≤ δ
  osc : ∀ x ∈ openSquare z ℓ, ∀ y ∈ openSquare z ℓ, ‖e x - e y‖ ≤ 4 * δ * ‖x - y‖ ^ (1 / 8 : ℝ)
  coef : |c₁| ≤ 1
  isH1 : IsH1 (openSquare z ℓ) w p
  sol : IsPerturbedSol (openSquare z ℓ) ρ k e c₁ 0 (-1) 0 w p

variable {δ ℓ σ c₁ : ℝ} {z : Plane} {ρ k w : Plane → ℝ} {e p : Plane → Plane}

/-- Division by a length in an inequality of norms. -/
theorem le_ofReal_inv_mul {L X : ℝ} (hL : 0 < L) {N : ℝ≥0∞}
    (h : ENNReal.ofReal L * N ≤ ENNReal.ofReal X) : N ≤ ENNReal.ofReal (L⁻¹ * X) := by
  calc N = ENNReal.ofReal L⁻¹ * (ENNReal.ofReal L * N) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hL.ne']
        simp
    _ ≤ ENNReal.ofReal L⁻¹ * ENNReal.ofReal X := by gcongr
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- The flux is the sum of `𝐚p - σp` and `σp`. -/
theorem negNorm_flux_le {y : Plane} {l D N : ℝ} (hl : 0 < l) (hc : IsCoeff (openSquare y l) ρ k)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hp : MemLp p 2 (volume.restrict (openSquare y l))) (hD : 0 ≤ D)
    (hN : 0 ≤ N) (h1 : negNorm (1 / 10) y l (fun x => flux ρ k p x - σ • p x) ≤ ENNReal.ofReal D)
    (h2 : negNorm (1 / 10) y l p ≤ ENNReal.ofReal N) :
    negNorm (1 / 10) y l (flux ρ k p) ≤ ENNReal.ofReal (D + 2 * N) := by
  have hσp : MemLp (fun x => σ • p x) 2 (volume.restrict (openSquare y l)) := hp.const_smul σ
  have hd : MemLp (fun x => flux ρ k p x - σ • p x) 2 (volume.restrict (openSquare y l)) :=
    (hc.memLp_flux hp).sub hσp
  have hs := Norms.negNorm_add_le (1 / 10) hd hσp
  have e1 : (fun x => flux ρ k p x - σ • p x + σ • p x) = flux ρ k p :=
    funext fun x => sub_add_cancel _ _
  rw [e1] at hs
  have hσ' : ‖σ‖ₑ ≤ ENNReal.ofReal 2 := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by linarith [hσ.1])]
    exact ENNReal.ofReal_le_ofReal hσ.2
  rw [ENNReal.ofReal_add hD (by positivity), ENNReal.ofReal_mul zero_le_two]
  exact hs.trans (add_le_add h1
    ((Norms.negNorm_const_smul_le hl _ _ _).trans (mul_le_mul' hσ' h2)))

/-- Proposition 6.7 for such a solution, in a square of side `3L` between one and
three. -/
theorem exists_interior_bound (hI : TK.Interior.Stmt) : ∃ C : ℝ, 0 < C ∧
    ∀ (δ ℓ σ c₁ : ℝ) (z : Plane) (ρ k w : Plane → ℝ) (e p : Plane → Plane), 0 ≤ δ → δ ≤ 1 / 13 →
    IsFrameSol δ z ℓ ρ k e σ c₁ w p → ∀ (y : Plane) (L : ℝ), 1 / 3 ≤ L → L ≤ 1 →
    openSquare y (3 * L) ⊆ openSquare z ℓ →
    avgNorm ∞ y (2 * L) w + funNorm (1 / 10) y (2 * L) w p ≤
        ENNReal.ofReal (C * √(∫ x in openSquare y (3 * L), w x ^ 2)) ∧
      negNorm (1 / 10) y (2 * L) (flux ρ k p) ≤
        ENNReal.ofReal (C * √(∫ x in openSquare y (3 * L), w x ^ 2)) := by
  obtain ⟨C, hC, h⟩ := hI 1
  refine ⟨6 * C, by positivity, fun δ ℓ σ c₁ z ρ k w e p hδ hδ1 hF y L hL hL1 hsub => ?_⟩
  have hL0 : 0 < L := by linarith
  have hw := hF.isH1.mono (Norms.isOpen_openSquare y (3 * L)) hsub
  set S := √(∫ x in openSquare y (3 * L), w x ^ 2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hhold : ENNReal.ofReal L * holderNorm (1 / 8) y (3 * L) e ≤ ENNReal.ofReal 1 := by
    have h1 := ResidualTests.holderNorm_le_of_bounds (α := 1 / 8) (l := 3 * L)
        (by norm_num) (by linarith)
      (by positivity) (fun x hx => hF.sup x (hsub hx))
      (fun x hx x' hx' => hF.osc x (hsub hx) x' (hsub hx'))
    have h2 : (3 * L) ^ (1 / 8 : ℝ) ≤ 3 := by
      calc _ ≤ (3 : ℝ) ^ (1 / 8 : ℝ) := by gcongr; linarith
        _ ≤ 3 ^ (1 : ℝ) := by gcongr <;> norm_num
        _ = 3 := Real.rpow_one 3
    calc _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal 1 := by
          gcongr
          refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
          nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 4 * δ)]
      _ = _ := by simp
  have hM : avgNorm 2 y (3 * L) w +
      ENNReal.ofReal L * posNorm (1 / 10) y (3 * L) (0 : Plane → Plane)
      ≤ ENNReal.ofReal (S / (3 * L)) := by
    have h0 : posNorm (1 / 10) y (3 * L) (0 : Plane → Plane) = 0 := by
      have := Norms.posNorm_const_smul (z := y) (l := 3 * L) (1 / 10) 0 (0 : Plane → Plane)
      simp only [zero_smul, enorm_zero, zero_mul] at this
      exact this
    rw [h0, mul_zero, add_zero, Triadic.avgNorm_two_eq y (by linarith) hw.memLp]
    simp only [Real.norm_eq_abs, sq_abs]
    exact le_rfl
  obtain ⟨h1, h2⟩ := h y L σ δ ρ k e hL0 (hF.coeff.mono hsub) hF.sigma hδ (by linarith)
    (hF.excess y (3 * L) (by linarith) hsub) hhold c₁ 0 (-1) (by linarith [hF.coef]) (by simp)
    (by norm_num; nlinarith) 0 w p (S / (3 * L)) (by positivity) (isH1Loc_of_isH1 hw)
    (isPerturbedSol_mono (Norms.isOpen_openSquare z ℓ).measurableSet hsub hF.sol) hM
  have hMS : S / (3 * L) ≤ S := div_le_self hS0 (by linarith)
  have hsub2 : openSquare y (2 * L) ⊆ openSquare y (3 * L) :=
      Hoelder.openSquare_mono y (by linarith)
  have hw2 := hw.mono (Norms.isOpen_openSquare y (2 * L)) hsub2
  refine ⟨(le_self_add.trans h1).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · nlinarith [mul_nonneg hC.le hS0, mul_le_mul_of_nonneg_left hMS hC.le]
  have h3 : ENNReal.ofReal (2 * L) * negNorm (1 / 10) y (2 * L) p ≤
      ENNReal.ofReal (C * (S / (3 * L))) :=
    le_trans (le_add_self.trans (le_add_self.trans le_self_add)) h1
  have h5 : L⁻¹ ≤ 3 := by
    rw [inv_le_comm₀ hL0 (by norm_num)]; norm_num; linarith
  have hp := (le_ofReal_inv_mul (by positivity) h3).trans
    (ENNReal.ofReal_le_ofReal (q := 3 / 2 * (C * S)) (by
      have h6 : (2 * L)⁻¹ ≤ 3 / 2 := by rw [mul_inv]; linarith
      gcongr))
  have hd := (le_ofReal_inv_mul hL0 h2).trans
    (ENNReal.ofReal_le_ofReal (q := 3 * (C * 1 * S)) (by gcongr; linarith))
  refine (negNorm_flux_le (by positivity) (hF.coeff.mono (hsub2.trans hsub)) hF.sigma
    hw2.gradMemLp (by positivity) (by positivity) hd hp).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

end PlanarDrift.FlowSquare

end
