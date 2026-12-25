module

public import PlanarDrift.Statements.Bg.Translation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral

/-!
# The translation lemma

Proof of `Bg.TranslationCore.Stmt` (node `b.translation`), the translation lemma in the proof of
Lemma 8.4, §8.2, after Savaré.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

private theorem integrable_norm_sq {g : Plane → Plane} (hg : MemLp g 2 volume) :
    Integrable (fun x => ‖g x‖ ^ 2) volume := by
  simpa using hg.integrable_norm_pow (p := 2) (by norm_num)

private theorem norm_sq_convex {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (a b : Plane) :
    ‖(1 - η) • a + η • b‖ ^ 2 ≤ (1 - η) * ‖a‖ ^ 2 + η * ‖b‖ ^ 2 := by
  have e : ‖(1 - η) • a + η • b‖ ≤ (1 - η) * ‖a‖ + η * ‖b‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sub_nonneg.2 h1)]
  have := pow_le_pow_left₀ (norm_nonneg _) e 2
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (‖a‖ - ‖b‖),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (‖a‖ - ‖b‖))]

private theorem norm_add_sq_le {s : ℝ} (hs : 0 < s) (a b : Plane) :
    ‖a + b‖ ^ 2 ≤ (1 + s) * ‖a‖ ^ 2 + (1 + s⁻¹) * ‖b‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 : 2 * (‖a‖ * ‖b‖) ≤ s * ‖a‖ ^ 2 + s⁻¹ * ‖b‖ ^ 2 := by
    have := sq_nonneg (√s * ‖a‖ - (√s)⁻¹ * ‖b‖)
    have e1 : √s ^ 2 = s := Real.sq_sqrt hs.le
    have e2 : √s * (√s)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have e3 : (√s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, e1]
    nlinarith
  nlinarith

/-- `‖a + b‖² ≤ (1 + s) ‖a‖² + (1 + 1/s) ‖b‖²`, integrated. -/
private theorem integral_norm_add_sq_le {a b : Plane → Plane} (ha : MemLp a 2 volume)
    (hb : MemLp b 2 volume) {s : ℝ} (hs : 0 < s) :
    ∫ x, ‖a x + b x‖ ^ 2 ≤ (1 + s) * (∫ x, ‖a x‖ ^ 2) + (1 + s⁻¹) * (∫ x, ‖b x‖ ^ 2) := by
  have i1 := (integrable_norm_sq ha).const_mul (1 + s)
  have i2 := (integrable_norm_sq hb).const_mul (1 + s⁻¹)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  exact integral_mono (integrable_norm_sq (ha.add hb)) (i1.add i2) fun x => norm_add_sq_le hs _ _

/-- `‖e‖² = ‖q + e‖² - ‖q‖² - 2 ⟨q, e⟩`, integrated. -/
private theorem integral_norm_sq_sub {q e : Plane → Plane} (hq : MemLp q 2 volume)
    (he : MemLp e 2 volume) :
    ∫ x, ‖e x‖ ^ 2 = (∫ x, ‖q x + e x‖ ^ 2) - (∫ x, ‖q x‖ ^ 2) - 2 * (∫ x, ⟪q x, e x⟫) := by
  have i1 := integrable_norm_sq (hq.add he)
  have i2 := integrable_norm_sq hq
  have i3 : Integrable (fun x => 2 * ⟪q x, e x⟫) volume := by
    refine ((i1.sub i2).sub (integrable_norm_sq he)).congr (ae_of_all _ fun x => ?_)
    have := norm_add_sq_real (q x) (e x)
    simp only [Pi.sub_apply, Pi.add_apply]; linarith
  have h1 := integral_sub (i1.sub i2) i3
  have h2 := integral_sub i1 i2
  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
  rw [← integral_const_mul, ← h2, ← h1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have := norm_add_sq_real (q x) (e x)
  dsimp only; linarith

private theorem memLp_smul_bdd {g : Plane → Plane} (hg : MemLp g 2 volume) {c : Plane → ℝ}
    (hc : Continuous c) (hc1 : ∀ x, |c x| ≤ 1) : MemLp (fun x => c x • g x) 2 volume := by
  refine hg.of_le (hc.aestronglyMeasurable.smul hg.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc1 x)

/-- The energy of the convex combination: the translation is moved onto the cutoff. -/
private theorem integral_convex_shift_le {q : Plane → Plane} (hq : MemLp q 2 volume) {η : Plane → ℝ}
    (hη : Continuous η) (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1) {κ : ℝ} {h : Plane}
    (hlip : ∀ x, η (x + h) - η x ≤ κ) :
    ∫ x, ‖(1 - η x) • q x + η x • q (x - h)‖ ^ 2 ≤ (1 + κ) * ∫ x, ‖q x‖ ^ 2 := by
  have mp : MeasurePreserving (fun x : Plane => x - h) volume volume :=
    measurePreserving_sub_right volume h
  have hq' : MemLp (fun x => q (x - h)) 2 volume := hq.comp_measurePreserving mp
  have η1 : ∀ x, |η x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [h0 x], h1 x⟩
  have η2 : ∀ x, |1 - η x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [h1 x], by linarith [h0 x]⟩
  have i0 := integrable_norm_sq hq
  have i1 : Integrable (fun x => η x * ‖q (x - h)‖ ^ 2) volume :=
    (integrable_norm_sq hq').bdd_mul hη.aestronglyMeasurable (c := 1)
      (ae_of_all _ fun x => by simpa using η1 x)
  have i2 : Integrable (fun x => η x * ‖q x‖ ^ 2) volume :=
    i0.bdd_mul hη.aestronglyMeasurable (c := 1) (ae_of_all _ fun x => by simpa using η1 x)
  have i3 : Integrable (fun x => η (x + h) * ‖q x‖ ^ 2) volume :=
    i0.bdd_mul (hη.comp (continuous_add_const h)).aestronglyMeasurable (c := 1)
      (ae_of_all _ fun x => by simpa using η1 (x + h))
  have e1 : ∫ x, η x * ‖q (x - h)‖ ^ 2 = ∫ x, η (x + h) * ‖q x‖ ^ 2 := by
    rw [← integral_sub_right_eq_self (fun x => η (x + h) * ‖q x‖ ^ 2) h]
    simp
  have a1 := integral_add (i0.sub i2) i1
  have a2 := integral_add (i0.sub i2) i3
  simp only [Pi.sub_apply] at a1 a2
  calc _ ≤ ∫ x, ((‖q x‖ ^ 2 - η x * ‖q x‖ ^ 2) + η x * ‖q (x - h)‖ ^ 2) := by
        refine integral_mono (integrable_norm_sq ((memLp_smul_bdd hq (continuous_const.sub hη)
          η2).add (memLp_smul_bdd hq' hη η1))) ((i0.sub i2).add i1) fun x => ?_
        have := norm_sq_convex (h0 x) (h1 x) (q x) (q (x - h))
        dsimp only; linarith
    _ = ∫ x, ((‖q x‖ ^ 2 - η x * ‖q x‖ ^ 2) + η (x + h) * ‖q x‖ ^ 2) := by rw [a1, a2, e1]
    _ ≤ ∫ x, (1 + κ) * ‖q x‖ ^ 2 := by
        refine integral_mono ((i0.sub i2).add i3) (i0.const_mul _) fun x => ?_
        have := mul_le_mul_of_nonneg_right (hlip x) (sq_nonneg ‖q x‖)
        dsimp only; linarith
    _ = _ := integral_const_mul _ _

/-- `b.translation`: the translation lemma, core (§8.2). If the direction
`η (q(·-h) - q) + B` is admissible, so that the equation bounds its pairing with `q` from below by
`-t R`, then the increment `η (q(·-h) - q)` is at most `C t^(1/2)` in `L²`. -/
theorem Bg.TranslationCore.proof : Bg.TranslationCore.Stmt := by
  intro q B η M t R h hq hB hη hη01 hM ht0 ht1 hlip hBt eqn
  have h0 : ∀ x, 0 ≤ η x := fun x => (hη01 x).1
  have h1 : ∀ x, η x ≤ 1 := fun x => (hη01 x).2
  have hq' : MemLp (fun x => q (x - h)) 2 volume :=
    hq.comp_measurePreserving (measurePreserving_sub_right volume h)
  have η1 : ∀ x, |η x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [h0 x], h1 x⟩
  have η2 : ∀ x, |1 - η x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [h1 x], by linarith [h0 x]⟩
  have mE : MemLp (fun x => η x • (q (x - h) - q x)) 2 volume := memLp_smul_bdd (hq'.sub hq) hη η1
  have bA := integral_convex_shift_le hq hη h0 h1 hlip
  have bAB := integral_norm_add_sq_le ((memLp_smul_bdd hq (continuous_const.sub hη)
    η2).add (memLp_smul_bdd hq' hη η1)) hB ht0
  have e1 := integral_norm_sq_sub hq (mE.add hB)
  have bE := integral_norm_add_sq_le (mE.add hB) hB.neg one_pos
  have hd : ∀ x, q x + (η x • (q (x - h) - q x) + B x) =
      (1 - η x) • q x + η x • q (x - h) + B x := fun x => by module
  simp only [Pi.add_apply, Pi.neg_apply, add_neg_cancel_right, norm_neg, hd] at bAB e1 bE
  have hQ : 0 ≤ ∫ x, ‖q x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hb : 0 ≤ ∫ x, ‖B x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  generalize ∫ x, ‖(1 - η x) • q x + η x • q (x - h) + B x‖ ^ 2 = eAB at *
  generalize ∫ x, ‖(1 - η x) • q x + η x • q (x - h)‖ ^ 2 = eA at *
  generalize ∫ x, ‖η x • (q (x - h) - q x) + B x‖ ^ 2 = eD at *
  generalize ∫ x, ⟪q x, η x • (q (x - h) - q x) + B x⟫ = p at *
  generalize ∫ x, ‖q x‖ ^ 2 = Q at *
  generalize ∫ x, ‖B x‖ ^ 2 = b at *
  have a1 : (1 + t⁻¹) * b ≤ (t ^ 2 + t) * (M ^ 2 * Q) := by
    calc (1 + t⁻¹) * b ≤ (1 + t⁻¹) * ((M * t) ^ 2 * Q) := by gcongr
      _ = _ := by field_simp
  have a2 : (1 + t) * eA ≤ (1 + t) * ((1 + M * t) * Q) := by gcongr
  have a3 : t ^ 2 ≤ t := by nlinarith
  have a4 := mul_le_mul_of_nonneg_right a3 (mul_nonneg hM hQ)
  have a5 := mul_le_mul_of_nonneg_right a3 (mul_nonneg (sq_nonneg M) hQ)
  norm_num at bE
  nlinarith

end PlanarDrift
