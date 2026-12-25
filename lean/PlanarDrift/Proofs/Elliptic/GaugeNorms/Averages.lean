module

public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Proofs.Bg.FracNorms.Divergence
import PlanarDrift.Proofs.Bg.Basic.Square

/-! `Gauge.Averages` ((3.5), §3.1, and §3.4): the averages of `ρ_r - 1` and
of `k_r` in a square, by `Gauge.Divergence` and the divergence theorem `Bg.DivergenceMean`, with the
comparison value `a = 0` or the value of `𝐞_r` at the centre. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace GaugeNorms

/-- A bound in the open square holds on the frontier. -/
private lemma frontier_bound {e : Plane → Plane} (he : Continuous e) {y a : Plane} {t M : ℝ}
    (h : ∀ x ∈ openSquare y t, ‖e x - a‖ ≤ M) :
    ∀ x ∈ frontier (openSquare y t), ‖e x - a‖ ≤ M := fun _ hx =>
  closure_minimal h (isClosed_le (he.sub continuous_const).norm continuous_const)
    (frontier_subset_closure hx)

/-- The averages of `r²∇·e` and `r² curl e`. -/
private lemma averages_le {e : Plane → Plane} (he : ContDiff ℝ 1 e) {y a : Plane} {t M r : ℝ}
    (ht : 0 < t) (h : ∀ x ∈ openSquare y t, ‖e x - a‖ ≤ M) :
    |⨍ x in openSquare y t, r ^ 2 * divergence e x| ≤ r ^ 2 * (4 * M / t) ∧
      |⨍ x in openSquare y t, r ^ 2 * curl e x| ≤ r ^ 2 * (4 * M / t) := by
  have h1 := Bg.DivergenceMean.proof e y a t M he ht (frontier_bound he.continuous h)
  have h2 : ∀ f : Plane → ℝ, ⨍ x in openSquare y t, r ^ 2 * f x =
      r ^ 2 * ⨍ x in openSquare y t, f x := fun f => by
    rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]; ring
  rw [h2, h2, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r)]
  exact ⟨mul_le_mul_of_nonneg_left h1.1 (sq_nonneg r),
    mul_le_mul_of_nonneg_left h1.2 (sq_nonneg r)⟩

end GaugeNorms

open GaugeNorms in
/-- (3.5) and `u.GAUGE.subsquare`. -/
theorem Gauge.Averages.proof_of (hD : Gauge.Divergence.Stmt) : Gauge.Averages.Stmt := by
  intro η r b hη hr hb hb1 z
  obtain ⟨he, hdiv⟩ := hD η r b hη hr hb hb1
  set e := residual η b r
  have hρ : ∀ S : Set Plane, ⨍ x in S, (density η b r x - 1) =
      ⨍ x in S, r ^ 2 * divergence e x := fun S => by simp only [e, hdiv]
  have hr' : ∀ x, ‖r • e x‖ = r * ‖e x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  constructor
  · rcases eq_or_ne (⨆ x ∈ openSquare z r, ‖r • e x‖ₑ) ∞ with hN | hN
    · rw [hN, ENNReal.mul_top (by norm_num)]; exact le_top
    set N := (⨆ x ∈ openSquare z r, ‖r • e x‖ₑ) with hNd
    have h1 : ∀ x ∈ openSquare z r, ‖e x - 0‖ ≤ N.toReal / r := fun x hx => by
      have h2 : ‖r • e x‖ₑ ≤ N := le_iSup₂ (f := fun x _ => ‖r • e x‖ₑ) x hx
      rw [sub_zero, le_div_iff₀ hr, mul_comm, ← hr', ← toReal_enorm]
      exact ENNReal.toReal_mono hN h2
    have h3 := (averages_le (r := r) he hr h1).1
    rw [hρ, ← ENNReal.ofReal_toReal hN,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (h3.trans_eq ?_)
    field_simp
  · intro y t ht hsub
    have hy : y ∈ openSquare z r := hsub fun i => by simpa using ht
    have hfac : 0 < 4 * (r / t) ^ (1 / 100 : ℝ) := by positivity
    rcases eq_or_ne (holderNorm (99 / 100) z r fun x => r • e x) ∞ with hN | hN
    · rw [hN, ENNReal.mul_top (by simpa using hfac)]; exact ⟨le_top, le_top⟩
    set N := (holderNorm (99 / 100) z r fun x => r • e x) with hNd
    have hb2 := (Norms.holderNorm_bounds (K := N.toReal) hr ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal hN).ge).2
    have h1 : ∀ x ∈ openSquare y t, ‖e x - e y‖ ≤ N.toReal * (t / r) ^ (99 / 100 : ℝ) / r :=
      fun x hx => by
        have h2 := hb2 x (hsub hx) y hy
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le] at h2
        rw [le_div_iff₀ hr, mul_comm]
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (Basic.norm_sub_le_of_mem hx) hr.le) (by norm_num)
    have h3 := averages_le (r := r) he ht h1
    have h4 : r ^ 2 * (4 * (N.toReal * (t / r) ^ (99 / 100 : ℝ) / r) / t) =
        4 * (r / t) ^ (1 / 100 : ℝ) * N.toReal := by
      have h5 : (t / r) ^ (99 / 100 : ℝ) * (r / t) = (r / t) ^ (1 / 100 : ℝ) := by
        rw [← inv_div r t, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
        nth_rw 2 [← Real.rpow_one (r / t)]
        rw [← Real.rpow_add (by positivity)]
        norm_num
      rw [← h5]
      field_simp
    rw [h4] at h3
    rw [hρ, ← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_mul hfac.le]
    exact ⟨ENNReal.ofReal_le_ofReal h3.1, ENNReal.ofReal_le_ofReal h3.2⟩

end PlanarDrift
