module

public import PlanarDrift.Statements.Sharp.TestSplit
public import PlanarDrift.Statements.Elliptic.Equations
public import PlanarDrift.Statements.Elliptic.Interior
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Elliptic.Coarse.Cover
import PlanarDrift.Proofs.Elliptic.NormsApi
import PlanarDrift.Proofs.Elliptic.NormsGrid.Changes
import PlanarDrift.Proofs.Elliptic.Restrict
import PlanarDrift.Proofs.Excess.Contraction.Tools
import PlanarDrift.Proofs.Good.Squares.Residual

/-! Target `Sharp.Test.InteriorCompare`, §13.1: a solution `u` of `-∇·(𝐚∇u) + 𝐞·∇u = 0` and an
`𝐚`-harmonic function `w` in one square. Proposition 6.7 bounds `∇u`, (8.3) bounds the
source `𝐞·∇u`, and Proposition 6.7 for `u - w` gives both estimates. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace InteriorCompare

variable {U : Set Plane} {ρ k : Plane → ℝ} {p q : Plane → Plane}

/-- The equation of the difference `u - w`, in the form of `TK.SourceField`. -/
theorem weakSol_diff (hc : IsCoeff U ρ k) (hp : MemLp p 2 (volume.restrict U))
    (hq : MemLp q 2 (volume.restrict U)) (e : Plane → Plane) (f : Plane → ℝ)
    (h1 : IsWeakSol U ρ k 0 (fun x => -⟪e x, p x⟫) p) (h2 : IsWeakSol U ρ k 0 0 q) :
    IsWeakSol U ρ k (fun x => ((0 : ℝ) * f x) • e x + (0 : Plane → Plane) x)
      (fun x => (0 : ℝ) * ⟪e x, p x - q x⟫ + 0 * f x + ⟪(-e) x, p x⟫) fun x => p x - q x := by
  intro φ hφ
  have a := h1 φ hφ
  have b := h2 φ hφ
  simp only [Contraction.flux_sub, inner_sub_left]
  rw [integral_sub
    (DirichletAux.integrable_inner (Contraction.memLp_flux hc hp) (hφ.memLp_gradient 2 _))
    (DirichletAux.integrable_inner (Contraction.memLp_flux hc hq) (hφ.memLp_gradient 2 _)), a, b]
  simp

/-- The excess in the concentric square of a third of the side. -/
theorem excess_third : ∃ C : ℝ, 0 < C ∧ ∀ (y : Plane) (l σ E : ℝ) (ρ k : Plane → ℝ), 0 < l →
    0 < σ → 0 ≤ E → IsCoeff (openSquare y (9 * l)) ρ k →
    excess y (9 * l) ρ k σ ≤ ENNReal.ofReal E →
    excess y (3 * l) ρ k σ ≤ ENNReal.ofReal (C * E) := by
  obtain ⟨C, hC, h⟩ := Norms.restrict_excess TK.SquaresCover.proof
  refine ⟨C * C, by positivity, fun y l σ E ρ k hl hσ hE hc hex => ?_⟩
  have h1 := h y y (9 * l) (5 * l) σ E ρ k (by positivity) (by linarith) hσ hE
    (Hoelder.openSquare_mono y (by linarith)) (by positivity) hc hex
  rw [mul_assoc]
  exact h y y (5 * l) (3 * l) σ (C * E) ρ k (by positivity) (by linarith) hσ (by positivity)
    (Hoelder.openSquare_mono y (by linarith)) (by positivity)
    (hc.mono (Hoelder.openSquare_mono y (by linarith))) h1

/-- The norm of the gradient, from the norm of order `9/10` in a square of side `m l`, `m ≥ 1`. -/
theorem negNorm_of_funNorm {y : Plane} {l m B : ℝ} (hm : 1 ≤ m) (hl : 0 < l) {f : Plane → ℝ}
    {X Z : ℝ≥0∞} (h : X + funNorm (1 / 10) y (m * l) f p + Z ≤ ENNReal.ofReal B) :
    ENNReal.ofReal l * negNorm (1 / 10) y (m * l) p ≤ ENNReal.ofReal B := by
  refine le_trans ?_ ((le_add_self.trans le_self_add).trans h)
  rw [funNorm]
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl).trans le_add_self

end InteriorCompare

open InteriorCompare

/-- §13.1, in one square, from Proposition 6.7 and `TK.SourceField`. -/
theorem Sharp.Test.InteriorCompare.proof_of (hI : TK.Interior.Stmt) (hS : TK.SourceField.Stmt) :
    Sharp.Test.InteriorCompare.Stmt := by
  obtain ⟨Cx, hCx, hx⟩ := excess_third
  obtain ⟨Ci, hCi, hi⟩ := hI (3 + Cx)
  obtain ⟨Cs, hCs, hs⟩ := hS
  obtain ⟨Cr, hCr, hr⟩ := Good.ResidualNorms.proof
  obtain ⟨Cg, hCg, hg⟩ := Norms.restrict_norms TK.GridChange.proof (s := 1 / 10) (m := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hCg0 : 0 < Cg := by linarith
  set A : ℝ := 3 + Cs * (9 * Cr * (Cg * Ci)) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨Ci * (1 + Cx) * A, by positivity, fun y l σ E d M ρ k e hl hc hσ hE hd hM hex he
    u w p q hu hw hpu hqw hub hdb => ?_⟩
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have h9 : 3 * (3 * l) = 9 * l := by ring
  have s39 : openSquare y (3 * l) ⊆ openSquare y (9 * l) :=
    Hoelder.openSquare_mono y (by linarith)
  have o3 := Norms.isOpen_openSquare y (3 * l)
  have loc : ∀ {m : ℝ} {v : Plane → ℝ} {r : Plane → Plane}, IsH1 (openSquare y m) v r →
      IsH1Loc (openSquare y m) v r := fun h _ _ hs =>
    h.mono (Norms.isOpen_openSquare _ _) (subset_closure.trans hs)
  have hdM : 0 ≤ d * M := mul_nonneg hd.1 hM
  -- the residual
  have he9 : holderNorm (1 / 8) y (9 * l) e ≤ ENNReal.ofReal (d / l) := by
    rw [ENNReal.ofReal_div_of_pos hl, ENNReal.le_div_iff_mul_le (by simp [hl]) (by simp), mul_comm]
    exact he
  have he3 : holderNorm (1 / 8) y (3 * l) e ≤ ENNReal.ofReal (d / l) :=
    (Norms.holderNorm_restrict (by norm_num) (by positivity) (by linarith) s39 e).trans he9
  have he3' : holderNorm (1 / 8) y (3 * l) (-e) ≤ ENNReal.ofReal (d / l) := by
    refine (GoodSquares.holderNorm_isometry (fun x => ?_) fun x z => ?_).trans_le he3
    · simp
    · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
  have hdl : 0 ≤ d / l := div_nonneg hd.1 hl.le
  -- the gradient of `u` in the square of side `3l`
  have a1 := (hi y (3 * l) σ E ρ k e (by positivity) (by rwa [h9]) hσ hE.1
    (by linarith [hE.2]) (by rwa [h9]) (by
      rw [h9, ENNReal.ofReal_mul (by norm_num), mul_assoc]
      refine (mul_le_mul' le_rfl he).trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hd.2])) 0 (-1) 0 (by simp) (by simp)
    (by simp) 0 u p M hM (by rw [h9]; exact loc hu) (by
      rw [h9]
      intro φ hφ
      simpa using hpu φ hφ) (by
      rw [h9, Norms.posNorm_zero, mul_zero, add_zero]
      exact hub)).1
  have a2 : ENNReal.ofReal l * negNorm (1 / 10) y (2 * (3 * l)) p ≤ ENNReal.ofReal (Ci * M) :=
    le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
      (negNorm_of_funNorm one_le_two (by positivity) a1)
  have a3 : ENNReal.ofReal l * negNorm (1 / 10) y (3 * l) p ≤ ENNReal.ofReal (Cg * (Ci * M)) := by
    have := (hg Plane y y (2 * (3 * l)) (3 * l) (by positivity) (by linarith) le_rfl
      (Hoelder.openSquare_mono y (by linarith)) p).2
    refine (mul_le_mul' le_rfl this).trans ?_
    rw [mul_left_comm, ENNReal.ofReal_mul hCg0.le]
    gcongr
  -- the source
  have hp3 := hu.gradMemLp.mono_measure (Measure.restrict_mono s39 le_rfl)
  have hc3 := hc.mono s39
  have hf3 : IsH1 (openSquare y (3 * l)) (fun x => u x - w x) (fun x => p x - q x) :=
    (hu.sub hw).mono o3 s39
  have b1 : sourceNorm (1 / 10) y (3 * l) (source y (3 * l) 0 fun x => ⟪(-e) x, p x⟫) ≤
      ENNReal.ofReal (9 * Cr * (Cg * Ci) * (d * M)) := by
    refine ((hr (-e) y (3 * l) (d / l) (by positivity) hdl he3').2 p hp3).trans ?_
    have h1 : Cr * (3 * l * (d / l)) * (3 * l) = 9 * Cr * d * l := by field_simp; ring
    have h2 : 0 ≤ 9 * Cr * d := mul_nonneg (by positivity) hd.1
    rw [h1, ENNReal.ofReal_mul h2, mul_assoc]
    refine (mul_le_mul' le_rfl a3).trans ?_
    rw [← ENNReal.ofReal_mul h2]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  obtain ⟨g, g1, g2⟩ := hs y (3 * l) (9 * Cr * (Cg * Ci) * (d * M)) ρ k e 0 0 0 0
    (fun x => p x - q x) (fun x => ⟪(-e) x, p x⟫) (fun x => u x - w x) (by positivity)
    (by positivity) MemLp.zero (GoodSquares.memLp_inner_field (by positivity) hdl he3' hp3)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he3) (loc hf3)
    (weakSol_diff hc3 hp3 (hw.gradMemLp.mono_measure (Measure.restrict_mono s39 le_rfl)) e _
      (Norms.weakSol_restrict (by linarith) hpu) (Norms.weakSol_restrict (by linarith) hqw)) b1
  -- the difference
  have d1 : avgNorm 2 y (3 * l) (fun x => u x - w x) ≤ ENNReal.ofReal (3 * (d * M)) := by
    refine (Norms.avgNorm_restrict (by positivity) (by positivity) s39 _).trans ?_
    rw [show 9 * l / (3 * l) = 3 by field_simp; norm_num, ENNReal.ofReal_mul (by norm_num)]
    gcongr
  have key := hi y l σ (Cx * E) ρ k e hl hc3 hσ (mul_nonneg hCx.le hE.1)
    (by nlinarith [hE.2]) (hx y l σ E ρ k hl hσ0 hE.1 hc hex) (by
      refine (mul_le_mul' le_rfl he3).trans ?_
      rw [← ENNReal.ofReal_mul hl.le, mul_div_cancel₀ _ hl.ne']
      exact ENNReal.ofReal_le_ofReal (by linarith [hd.2])) 0 0 0 (by simp) (by simp) (by simp)
    g (fun x => u x - w x) (fun x => p x - q x) (A * (d * M)) (by positivity) (loc hf3) g2 (by
      rw [hA, add_mul, ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc Cs]
      refine add_le_add d1 (le_trans ?_ g1)
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
  have hB : 0 ≤ Ci * A * (d * M) := by positivity
  refine ⟨(negNorm_of_funNorm one_le_two hl key.1).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · nlinarith [mul_nonneg hCx.le hB]
  · simp only [Contraction.flux_sub] at key
    refine key.2.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hE.1 hB]

end PlanarDrift
