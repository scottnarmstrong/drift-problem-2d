module

public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Proofs.Flow.Units.Holder
public import PlanarDrift.Statements.Flow.Units

/-! Target `Flow.Anchor.Stmt`, (7.6), §7.2: under the induction statement a square of
side `s` is `g^{49/100}`-good at the length `s`, except with probability at most `g^{P-1}`. -/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace PlanarDrift

namespace FlowUnits

/-- The only square of the grid of side `s` with centre `x` which meets the square with centre `x`
is that square. -/
private theorem eq_zero_of_inter {x : Plane} {s : ℝ} (hs : 0 < s) {z : Fin 2 → ℤ}
    (h : (openSquare (x + s • latticePoint z) s ∩ openSquare x s).Nonempty) : z = 0 := by
  obtain ⟨y, h1, h2⟩ := h
  funext i
  have h3 := abs_lt.1 (h1 i)
  have h4 := abs_lt.1 (h2 i)
  simp only [latticePoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h3
  have h5 : s * (z i : ℝ) < s * 1 := by linarith [h3.1, h4.2]
  have h6 : s * (-1 : ℝ) < s * z i := by linarith [h3.2, h4.1]
  have h7 : z i < 1 := by exact_mod_cast lt_of_mul_lt_mul_left h5 hs.le
  have h8 : -1 < z i := by exact_mod_cast lt_of_mul_lt_mul_left h6 hs.le
  simp only [Pi.zero_apply]
  omega

private theorem isGoodAt_of {μ : Measure Drift} {η s A B ε : ℝ} {x : Plane} {b : Drift}
    (hs : 0 < s) (h1 : residualNorm η s x b ≤ ENNReal.ofReal A) (hA : 2 * A ≤ ε)
    (h2 : gaugeExcess μ η s x s b ≤ ENNReal.ofReal B) (hB : B ≤ ε) :
    IsGoodAt μ η s ε x s b := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [← holderNorm_smul (1 / 8) x s hs.le]
    refine (holderNorm_eighth_le x hs _).trans ((mul_le_mul_right h1 2).trans ?_)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hA
  · have h0 : latticePoint 0 = 0 := by ext i; simp [latticePoint]
    rw [eq_zero_of_inter hs hz, h0, smul_zero, add_zero]
    exact h2.trans (ENNReal.ofReal_le_ofReal hB)

end FlowUnits

open FlowUnits in
/-- **(7.6)**, §7.2. -/
theorem Flow.Anchor.proof : Flow.Anchor.Stmt := by
  intro μ _ Q hμ Cst P hCst hP
  obtain ⟨η₀, hη₀, h⟩ := exists_eta_of_eventually
    ((eventually_log_pow_mul_rpow_le (2 * Cst * √P) 1
      (show (49 / 100 : ℝ) < 1 / 2 by norm_num)).and
      ((eventually_le_log_inv 1).and (eventually_le (a := 1 / 2) (by norm_num))))
    hμ.nondegenerate
  refine ⟨η₀, hη₀, fun η hη R hI s hs x => ?_⟩
  obtain ⟨hsmall, hlog, hhalf⟩ := h η hη s
  have hg := coupling_pos hη.1 hμ.nondegenerate s
  have hs0 : 0 < s := one_pos.trans_le hs.1
  have hS := hI s hs
  set g := coupling η Q s
  set L := log g⁻¹
  have hP0 : 0 < P := one_pos.trans_le hP
  have hL : 0 < L := one_pos.trans_le hlog
  have hCP : 0 ≤ Cst * √P * L * √g := by positivity
  rw [pow_one, ← sqrt_eq_rpow] at hsmall
  have hA : 2 * (Cst * √(P * L * g)) ≤ g ^ (49 / 100 : ℝ) := by
    refine le_trans ?_ hsmall
    have h1 : √L ≤ L := by
      rw [sqrt_le_left hL.le]
      nlinarith
    rw [sqrt_mul (by positivity), sqrt_mul hP0.le]
    calc 2 * (Cst * (√P * √L * √g)) ≤ 2 * (Cst * (√P * L * √g)) := by gcongr
      _ = _ := by ring
  have hB : Cst * √(P * g) * L ≤ g ^ (49 / 100 : ℝ) := by
    refine le_trans ?_ hsmall
    rw [sqrt_mul hP0.le]
    linarith
  have h1 := hS.residual_tail x (P * L) (by nlinarith) (by nlinarith [mul_pos hP0 hL])
  have h2 := hS.excess_tail x
  have h3 : exp (-(P * L)) = g ^ P := by
    rw [rpow_def_of_pos hg]
    simp only [L, log_inv]
    ring_nf
  rw [h3] at h1
  calc μ {b | ¬IsGoodAt μ η s (g ^ (49 / 100 : ℝ)) x s b}
      ≤ μ ({b | ENNReal.ofReal (Cst * √(P * L * g)) < residualNorm η s x b} ∪
          {b | ENNReal.ofReal (Cst * √(P * g) * L) < gaugeExcess μ η s x s b}) := by
        refine measure_mono fun b hb => ?_
        by_contra hc
        rw [mem_union, not_or] at hc
        exact hb (isGoodAt_of hs0 (not_lt.1 hc.1) hA (not_lt.1 hc.2) hB)
    _ ≤ ENNReal.ofReal (g ^ P) + ENNReal.ofReal (g ^ P) :=
        (measure_union_le _ _).trans (add_le_add h1 h2)
    _ ≤ ENNReal.ofReal (g ^ (P - 1)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 : g ^ P = g ^ (P - 1) * g := by
          rw [← rpow_add_one hg.ne', sub_add_cancel]
        have h5 : 0 < g ^ (P - 1) := by positivity
        rw [h4]
        nlinarith

end PlanarDrift
