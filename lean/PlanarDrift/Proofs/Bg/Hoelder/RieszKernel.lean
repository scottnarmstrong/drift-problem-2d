module

public import PlanarDrift.Defs.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The function `(|x| max(d, |x|))⁻¹`, which bounds the difference of the kernel of Riesz at two
points at the distance `d`, and its norm in `L^p`, `1 < p < 2`. Tool for `Bg.FieldHolder`
(§10.4). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.Hoelder

/-- The radial profile `(r max(d, r))⁻¹`. -/
@[expose] noncomputable def rieszBound (d r : ℝ) : ℝ := (r * max d r)⁻¹

theorem rieszBound_nonneg {d r : ℝ} (hr : 0 ≤ r) : 0 ≤ rieszBound d r := by
  unfold rieszBound
  have : 0 ≤ max d r := le_max_of_le_right hr
  positivity

theorem measurable_rieszBound (d : ℝ) : Measurable (rieszBound d) := by
  unfold rieszBound; fun_prop

theorem inv_mul_inv_le {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : d ≤ a + b) :
    a⁻¹ * b⁻¹ ≤ rieszBound d a + rieszBound d b := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [inv_zero, zero_mul]
    exact add_nonneg (rieszBound_nonneg le_rfl) (rieszBound_nonneg hb)
  rcases hb.eq_or_lt with rfl | hb
  · rw [inv_zero, mul_zero]
    exact add_nonneg (rieszBound_nonneg ha.le) (rieszBound_nonneg le_rfl)
  have e : a⁻¹ * b⁻¹ = (a * (a + b))⁻¹ + (b * (a + b))⁻¹ := by field_simp; ring
  rw [e, rieszBound, rieszBound]
  have h1 : 0 < max d a := lt_max_of_lt_right ha
  have h2 : 0 < max d b := lt_max_of_lt_right hb
  gcongr
  · exact max_le h (by linarith)
  · exact max_le h (by linarith)

theorem rieszBound_scale {d : ℝ} (hd : 0 < d) (r : ℝ) :
    rieszBound d r = (d ^ 2)⁻¹ * rieszBound 1 (d⁻¹ * r) := by
  unfold rieszBound
  have : max d r = d * max 1 (d⁻¹ * r) := by
    rw [mul_max_of_nonneg _ _ hd.le, mul_one, mul_inv_cancel_left₀ hd.ne']
  rw [this, ← mul_inv]
  congr 1
  field_simp

private theorem integrable_one {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    Integrable fun x : Plane => rieszBound 1 ‖x‖ ^ p := by
  rw [integrable_fun_norm_addHaar volume (f := fun r : ℝ => rieszBound 1 r ^ p)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := 1 - p)
      (by linarith)).1
    refine h.congr_fun (fun r hr => ?_) measurableSet_Ioc
    simp only [rieszBound]
    rw [max_eq_left hr.2, mul_one, Real.inv_rpow hr.1.le, Real.rpow_sub hr.1, Real.rpow_one]
    rfl
  · have h := integrableOn_Ioi_rpow_of_lt (a := 1 - 2 * p) (by linarith) one_pos
    refine h.congr_fun (fun r (hr : 1 < r) => ?_) measurableSet_Ioi
    have hr0 : 0 < r := by linarith
    simp only [rieszBound]
    rw [max_eq_right hr.le, Real.inv_rpow (by positivity), Real.rpow_sub hr0, Real.rpow_one,
      ← sq, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    rfl

/-- The norm in `L^p`. -/
theorem exists_rieszBound_norm {p : ℝ} (hp : 1 < p) (hp2 : p < 2) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (d : ℝ) (y : Plane), 0 < d →
      MemLp (fun x => rieszBound d ‖x - y‖) (ENNReal.ofReal p) volume ∧
      (∫ x, ‖rieszBound d ‖x - y‖‖ ^ p) ^ (1 / p) = C * d ^ (2 / p - 2) := by
  have hp0 : 0 < p := by linarith
  refine ⟨(∫ x : Plane, rieszBound 1 ‖x‖ ^ p) ^ (1 / p), by
    refine Real.rpow_nonneg (integral_nonneg fun x => ?_) _
    exact Real.rpow_nonneg (rieszBound_nonneg (norm_nonneg _)) _, fun d y hd => ?_⟩
  have e (x : Plane) : ‖rieszBound d ‖x‖‖ ^ p = ((d ^ 2)⁻¹) ^ p * rieszBound 1 ‖d⁻¹ • x‖ ^ p := by
    rw [Real.norm_of_nonneg (rieszBound_nonneg (norm_nonneg _)), rieszBound_scale hd, norm_smul,
      Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (rieszBound_nonneg (by positivity))]
  have h1 : Integrable fun x : Plane => ‖rieszBound d ‖x‖‖ ^ p := by
    simp only [e]
    exact (((integrable_one hp hp2).comp_smul (inv_ne_zero hd.ne')).const_mul _)
  have hm : AEStronglyMeasurable (fun x : Plane => rieszBound d ‖x‖) volume :=
    ((measurable_rieszBound d).comp measurable_norm).aestronglyMeasurable
  have m : MemLp (fun x : Plane => rieszBound d ‖x‖) (ENNReal.ofReal p) volume := by
    refine (integrable_norm_rpow_iff hm (by simpa using hp0) (by simp)).1 ?_
    rwa [ENNReal.toReal_ofReal hp0.le]
  refine ⟨m.comp_measurePreserving (measurePreserving_sub_right volume y), ?_⟩
  rw [integral_sub_right_eq_self (fun x : Plane => ‖rieszBound d ‖x‖‖ ^ p) y]
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x : Plane => rieszBound 1 ‖x‖ ^ p) hd.le, finrank_euclideanSpace, Fintype.card_fin,
    smul_eq_mul, ← mul_assoc]
  have hI : 0 ≤ ∫ x : Plane, rieszBound 1 ‖x‖ ^ p :=
    integral_nonneg fun x => Real.rpow_nonneg (rieszBound_nonneg (norm_nonneg _)) _
  rw [Real.mul_rpow (by positivity) hI, mul_comm]
  congr 1
  rw [← Real.rpow_natCast d 2, ← Real.rpow_neg hd.le, ← Real.rpow_mul hd.le, ← Real.rpow_add hd,
    ← Real.rpow_mul hd.le]
  congr 1
  push_cast
  field_simp
  ring

/-- Hölder's inequality with this kernel. -/
theorem exists_integral_rieszBound_le {P : ℝ} (hP : 2 < P) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (D : Plane → ℝ) (d : ℝ) (y : Plane), 0 < d → (∀ x, 0 ≤ D x) →
      MemLp D (ENNReal.ofReal P) volume → Integrable (fun x => rieszBound d ‖x - y‖ * D x) ∧
      ∫ x, rieszBound d ‖x - y‖ * D x ≤
        C * d ^ (-(2 / P)) * (eLpNorm D (ENNReal.ofReal P) volume).toReal := by
  have hP0 : 0 < P := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = P / (P - 1) := ⟨_, rfl⟩
  have hP1 : 0 < P - 1 := by linarith
  have hp1 : 1 < p := by rw [hp, one_lt_div hP1]; linarith
  have hp2 : p < 2 := by rw [hp, div_lt_iff₀ hP1]; linarith
  have hpq : p.HolderConjugate P := by
    rw [hp]; exact (Real.HolderConjugate.conjExponent (by linarith : 1 < P)).symm
  obtain ⟨C, hC, h⟩ := exists_rieszBound_norm hp1 hp2
  refine ⟨C, hC, fun D d y hd hD hDm => ?_⟩
  obtain ⟨h1, h2⟩ := h d y hd
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal P) :=
    hpq.ennrealOfReal
  refine ⟨h1.integrable_mul hDm, ?_⟩
  have h3 := integral_mul_norm_le_Lp_mul_Lq hpq h1 hDm
  rw [h2] at h3
  have e1 : ∫ x, rieszBound d ‖x - y‖ * D x = ∫ x, ‖rieszBound d ‖x - y‖‖ * ‖D x‖ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [Real.norm_of_nonneg (hD x), Real.norm_of_nonneg (rieszBound_nonneg (norm_nonneg _))]
  have e2 : (eLpNorm D (ENNReal.ofReal P) volume).toReal = (∫ x, ‖D x‖ ^ P) ^ (1 / P) := by
    rw [hDm.eLpNorm_eq_integral_rpow_norm (by simpa using hP0) (by simp),
      ENNReal.toReal_ofReal hP0.le, ENNReal.toReal_ofReal (by positivity), one_div]
  have e3 : 2 / p - 2 = -(2 / P) := by rw [hp]; field_simp; ring
  rw [e1, e2, ← e3]
  exact h3

end PlanarDrift.Hoelder
