module

public import PlanarDrift.Proofs.Elliptic.SmallA.Conv
public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Statements.Elliptic.Small
public import PlanarDrift.Statements.Model.Gauge
import PlanarDrift.Proofs.Elliptic.GaugeNorms.Divergence
import PlanarDrift.Proofs.Closing.Model1
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `BC.Series` (Lemma 5.1 (i), §5.1, proof §5.1). The density is bounded for
`ηr ≤ 1` by `Gauge.Density`, so the residual is the convolution of `G_r` with a field of size `Cη`,
and `ρ_r - 1` is its divergence. No smallness of `ηr` is needed. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace SmallA

theorem abs_divergence_le (e : Plane → Plane) (x : Plane) :
    |divergence e x| ≤ 2 * ‖fderiv ℝ e x‖ ∧ |curl e x| ≤ 2 * ‖fderiv ℝ e x‖ := by
  have h (i j : Fin 2) : |fderiv ℝ e x (EuclideanSpace.single i 1) j| ≤ ‖fderiv ℝ e x‖ := by
    refine (Hoelder.abs_apply_le_norm _ j).trans (((fderiv ℝ e x).le_opNorm _).trans (le_of_eq ?_))
    simp
  constructor
  · refine (abs_add_le _ _).trans ?_
    linarith [h 0 0, h 1 1]
  · refine (abs_sub _ _).trans ?_
    linarith [h 0 1, h 1 0]

/-- The Hölder norm of `r G_r * h`. -/
theorem holderNorm_vec_le {r B : ℝ} {h : Plane → Plane} (hr : 0 < r) (hB0 : 0 ≤ B)
    (hm : AEStronglyMeasurable h volume) (hB : ∀ᵐ x, ‖h x‖ ≤ B) (z : Plane) :
    holderNorm (99 / 100) z r (fun x => r • vec r h x) ≤ ENNReal.ofReal (9 * (r * B)) := by
  have h1 := holderNorm_le (f := fun x => r • vec r h x) (α := 99 / 100) (M := r * B)
    (H := 8 * (r * B)) (z := z) (by norm_num) hr (by positivity) (by positivity)
    (fun x _ => by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (norm_vec_le hr hm hB x) hr.le)
    (fun x hx y hy => by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
      set t := ‖x - y‖ / r with ht
      have ht0 : 0 ≤ t := by positivity
      have ht2 : t ≤ 2 := by
        rw [ht, div_le_iff₀ hr]; exact norm_sub_le_of_mem hx hy
      have h2 : t ≤ 2 * t ^ (99 / 100 : ℝ) := by
        rcases ht0.eq_or_lt with h0 | h0
        · rw [← h0]; positivity
        have h3 : t = t ^ (1 / 100 : ℝ) * t ^ (99 / 100 : ℝ) := by
          rw [← Real.rpow_add h0]; norm_num
        have h4 : t ^ (1 / 100 : ℝ) ≤ 2 := by
          calc _ ≤ (2 : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow ht0 ht2 (by norm_num)
            _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        calc t = t ^ (1 / 100 : ℝ) * t ^ (99 / 100 : ℝ) := h3
          _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
      calc r * ‖vec r h x - vec r h y‖ ≤ r * (4 * B / r * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (norm_vec_sub_le hr hB0 hm hB x y) hr.le
        _ = 4 * (r * B) * t := by rw [ht]; field_simp
        _ ≤ 4 * (r * B) * (2 * t ^ (99 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring)
  refine h1.trans (le_of_eq ?_)
  ring_nf

theorem residual_eq (η : ℝ) (b : Plane → Plane) (r : ℝ) :
    residual η b r = vec r fun y => (η * density η b r y) • b y := by
  funext x
  simp only [residual, vec_def, smul_smul]

end SmallA

open SmallA in
theorem BC.Series.proof : BC.Series.Stmt := by
  have hG : Gauge.Divergence.Stmt := Gauge.Divergence.proof_of Gauge.Density.proof
  obtain ⟨C, hC1, hC⟩ := Gauge.Density.proof 1
  refine ⟨9 * C, 1, by positivity, one_pos, fun η r b hη hr hA hb hb1 => ?_⟩
  obtain ⟨hc, hρ, -⟩ := hC η r b hη.le hr hA hb hb1
  have hdiv := (hG η r b hη.le hr hb hb1).2
  rw [residual_eq] at hdiv
  have hm : AEStronglyMeasurable (fun y => (η * density η b r y) • b y) volume :=
    ((hc.measurable.const_mul η).smul hb).aestronglyMeasurable
  have hB : ∀ᵐ y, ‖(η * density η b r y) • b y‖ ≤ η * C := .of_forall fun y => by
    have h0 : 0 ≤ density η b r y := (by positivity : 0 ≤ C⁻¹).trans (hρ y).1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ η * C * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hρ y).2 hη.le) (hb1 y)
          (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hB0 : 0 ≤ η * C := by positivity
  have hpos : 0 ≤ C * (η * r) := by positivity
  have hf (x : Plane) : r ^ 2 * ‖fderiv ℝ (residual η b r) x‖ ≤ 4 * (C * (η * r)) := by
    rw [residual_eq]
    calc _ ≤ r ^ 2 * (4 * (η * C) / r) :=
          mul_le_mul_of_nonneg_left (norm_fderiv_vec_le hr hB0 hm hB x) (by positivity)
      _ = _ := by field_simp
  refine ⟨fun x => ⟨?_, ?_, ?_, ?_⟩, fun z => ?_⟩
  · rw [← hdiv x, ← residual_eq, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2)]
    nlinarith [hf x, mul_le_mul_of_nonneg_left (abs_divergence_le (residual η b r) x).1
      (by positivity : 0 ≤ r ^ 2)]
  · rw [stream, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2)]
    nlinarith [hf x, mul_le_mul_of_nonneg_left (abs_divergence_le (residual η b r) x).2
      (by positivity : 0 ≤ r ^ 2)]
  · rw [norm_smul, Real.norm_of_nonneg hr.le, residual_eq]
    nlinarith [mul_le_mul_of_nonneg_left (norm_vec_le hr hm hB x) hr.le]
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [hf x]
  · rw [residual_eq]
    refine (holderNorm_vec_le hr hB0 hm hB z).trans (le_of_eq ?_)
    ring_nf

end PlanarDrift
