module

public import PlanarDrift.Statements.Bg.Regularity
public import PlanarDrift.Proofs.Bg.Harnack.Circles
public import PlanarDrift.Proofs.Bg.SpacesNew.Sandwich

/-! Stampacchia's bound for a nonnegative function in `H¹₀` whose Dirichlet integral over each
superlevel set is at most `B²` times the area of the set. For the target `Bg.Harnack`
(`b.harnack.classical`, §9.2), where it replaces the maximum principle. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.HarnackProof

/-- The part of a nonnegative function of `H¹₀` above a level `h ≥ 0` is in `H¹₀`. -/
theorem isH10_above {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U) {G : Plane → ℝ}
    {r : Plane → Plane} (hG : IsH10 U G r) (hG0 : ∀ᵐ x ∂volume.restrict U, 0 ≤ G x) {h : ℝ}
    (hh : 0 ≤ h) : IsH10 U (fun x => max (G x - h) 0) ({x | h < G x}.indicator r) :=
  Bg.H10Sandwich.proof U hU _ G _ r (isH1_posPart hU hb hG.toIsH1 h) hG
    (hG0.mono fun _ hx => ⟨le_max_right _ _, max_le (by linarith) hx⟩)

/-- Sobolev's inequality of `W^{1,1}` in `L²` with integrals. -/
private theorem integral_sq_le {C : ℝ} {U : Set Plane} {w : Plane → ℝ} {s : Plane → Plane}
    (hC0 : 0 ≤ C) (hb : Bornology.IsBounded U) (hw : IsH10 U w s)
    (hC : eLpNorm w 2 (volume.restrict U) ≤
      ENNReal.ofReal C * eLpNorm s 1 (volume.restrict U)) :
    ∫ x in U, w x ^ 2 ≤ (C * ∫ x in U, ‖s x‖) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hs : Integrable s (volume.restrict U) := hw.gradMemLp.integrable one_le_two
  have h0 : 0 ≤ ∫ x in U, ‖s x‖ := integral_nonneg fun _ => norm_nonneg _
  have e : eLpNorm s 1 (volume.restrict U) = ENNReal.ofReal (∫ x in U, ‖s x‖) := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hs, eLpNorm_one_eq_lintegral_enorm hs.1]
  rw [e, ← ENNReal.ofReal_mul hC0] at hC
  have h := pow_le_pow_left₀ zero_le hC 2
  rw [sq_eLpNorm_two_eq_ofReal hw.memLp, ← ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- Stampacchia's bound: `G ≤ T` for `T² ≥ 16 C² B² |U|`. -/
theorem ae_le_of_levels {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (U : Set Plane) (u : Plane → ℝ) (p : Plane → Plane), IsOpen U → IsH10 U u p →
      eLpNorm u 2 (volume.restrict U) ≤ ENNReal.ofReal C * eLpNorm p 1 (volume.restrict U))
    {U : Set Plane} (hU : IsOpen U) (hb : Bornology.IsBounded U) {G : Plane → ℝ}
    {r : Plane → Plane} (hG : IsH10 U G r) (hG0 : ∀ᵐ x ∂volume.restrict U, 0 ≤ G x) {B T : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hBT : 16 * (C * B) ^ 2 * volume.real U ≤ T ^ 2)
    (hlev : ∀ h, 0 ≤ h → ∫ x in U, ‖{x | h < G x}.indicator r x‖ ^ 2 ≤
      B ^ 2 * (volume.restrict U).real {x | h < G x}) :
    ∀ᵐ x ∂volume.restrict U, G x ≤ T := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  set μ := volume.restrict U with hμ
  set a : ℝ → ℝ := fun h => μ.real {x | h < G x} with ha
  have ha0 : ∀ h, 0 ≤ a h := fun h => measureReal_nonneg
  have hset : ∀ h, NullMeasurableSet {x | h < G x} μ := fun h =>
    nullMeasurableSet_lt aemeasurable_const hG.memLp.aemeasurable
  have hstep : ∀ h h', 0 ≤ h → h < h' → (h' - h) ^ 2 * a h' ≤ (C * B) ^ 2 * a h ^ 2 := by
    intro h h' hh hhh
    have hw := isH10_above hU hb hG hG0 hh
    have h1 : ∫ x in U, ‖{x | h < G x}.indicator r x‖ ≤ B * a h := by
      have hi1 : Integrable (fun x => {x | h < G x}.indicator (fun _ => (1 : ℝ)) x) μ :=
        (integrable_const 1).indicator₀ (hset h)
      have hi2 : Integrable (fun x => ‖{x | h < G x}.indicator r x‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm hw.gradMemLp.aestronglyMeasurable).mp hw.gradMemLp
      have hle : ∫ x in U, ‖{x | h < G x}.indicator r x‖ ≤
          ∫ x, (B / 2 * {x | h < G x}.indicator (fun _ => (1 : ℝ)) x +
            1 / (2 * B) * ‖{x | h < G x}.indicator r x‖ ^ 2) ∂μ := by
        refine integral_mono (hw.gradMemLp.integrable one_le_two).norm
          ((hi1.const_mul _).add (hi2.const_mul _)) fun x => ?_
        by_cases hx : x ∈ {x | h < G x}
        · simp only [indicator_of_mem hx]
          have : B / 2 * 1 + 1 / (2 * B) * ‖r x‖ ^ 2 - ‖r x‖ =
              (B - ‖r x‖) ^ 2 / (2 * B) := by
            field_simp
            ring
          have h2 : 0 ≤ (B - ‖r x‖) ^ 2 / (2 * B) := by positivity
          linarith
        · simp only [indicator_of_notMem hx]
          simp
      refine hle.trans ?_
      rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
        integral_const_mul, integral_indicator₀ (hset h), setIntegral_const, smul_eq_mul, mul_one]
      have h3 := mul_le_mul_of_nonneg_left (hlev h hh) (by positivity : 0 ≤ 1 / (2 * B))
      refine (add_le_add_right h3 _).trans (le_of_eq ?_)
      simp only [ha]
      field_simp
      ring
    have h2 := integral_sq_le hC0 hb hw (hC U _ _ hU hw)
    have h3 : (h' - h) ^ 2 * a h' ≤ ∫ x in U, max (G x - h) 0 ^ 2 := by
      refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x => sq_nonneg _) hw.memLp.integrable_sq ((h' - h) ^ 2))
      refine mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => ?_) (sq_nonneg _)
      have hx' : h' < G x := hx
      exact pow_le_pow_left₀ (sub_nonneg.2 hhh.le) ((by linarith : h' - h ≤ G x - h).trans
        (le_max_left _ _)) 2
    refine h3.trans (h2.trans ?_)
    rw [← mul_pow, mul_assoc]
    have h4 : 0 ≤ ∫ x in U, ‖{x | h < G x}.indicator r x‖ := integral_nonneg fun _ => norm_nonneg _
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hC0) 2
  set V := volume.real U with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hind : ∀ n : ℕ, a (T * (1 - (1 / 2) ^ n)) ≤ V * (1 / 4) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, sub_self, mul_zero, mul_one, ha]
      refine (measureReal_mono (subset_univ _)).trans (le_of_eq ?_)
      rw [hμ, measureReal_restrict_apply_univ]
    | succ n ih =>
      have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
      have hp1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h1 := hstep (T * (1 - (1 / 2) ^ n)) (T * (1 - (1 / 2) ^ (n + 1)))
        (mul_nonneg hT.le (by linarith)) (mul_lt_mul_of_pos_left (by rw [pow_succ]; linarith) hT)
      have h2 : (1 / 4 : ℝ) ^ n = ((1 / 2) ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      set q : ℝ := (1 / 2) ^ n with hq
      have e : T * (1 - (1 / 2) ^ (n + 1)) - T * (1 - q) = T * q / 2 := by
        rw [pow_succ, ← hq]; ring
      rw [e] at h1
      rw [pow_succ (1 / 4 : ℝ) n, h2]
      rw [h2] at ih
      have h3 : a (T * (1 - q)) ^ 2 ≤ (V * q ^ 2) ^ 2 := pow_le_pow_left₀ (ha0 _) ih 2
      have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg (C * B)))
      have h5 : 16 * (C * B) ^ 2 * V * (V * q ^ 4) ≤ T ^ 2 * (V * q ^ 4) :=
        mul_le_mul_of_nonneg_right hBT (by positivity)
      have h6 : (T * q / 2) ^ 2 * a (T * (1 - (1 / 2) ^ (n + 1))) ≤
          (T * q / 2) ^ 2 * (V * (q ^ 2 * (1 / 4))) := by nlinarith
      exact le_of_mul_le_mul_left h6 (by positivity)
  have hz : a T = 0 := by
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n : ℕ => V * (1 / 4) ^ n) ?_
      fun n => ?_) (ha0 T)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).const_mul V
    · refine (measureReal_mono fun x hx => ?_).trans (hind n)
      have hx' : T < G x := hx
      have : 0 ≤ T * (1 / 2) ^ n := by positivity
      exact lt_of_le_of_lt (by linarith) hx'
  rw [ha, measureReal_eq_zero_iff] at hz
  rw [ae_iff]
  simpa only [not_le] using hz

end PlanarDrift.HarnackProof
