module

public import PlanarDrift.Defs.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The second moments of `γ`, that is `γ̂(ξ) = |ψ̂(ℓξ)|² ξ·A(ξ)ξ` near `ξ = 0`, §9.1, in
physical variables. For `γ(z) = ∫∫ v(-p) v'(z-q) Γ(q-p) dp dq` with `∫ v = ∫ v' = 0` the integral of
`γ` is zero, and `∫ (ξ·z)² γ(z) dz = -2 (∫ (ξ·u) v(u) du) (∫ (ξ·u) v'(u) du) ∫ Γ`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.DensOctave

/-- The function `γ`, for scalar `v`, `v'`, `Γ`. -/
@[expose] noncomputable def smear (v v' Γ : Plane → ℝ) (z : Plane) : ℝ :=
  ∫ r : Plane × Plane, v (-r.1) * v' (z - r.2) * Γ (r.2 - r.1)

variable {v v' Γ P : Plane → ℝ} {ρ K : ℝ}

lemma measurePreserving_neg_shear : MeasurePreserving
    (fun r : Plane × Plane => (-r.1, -r.1 + r.2)) volume volume :=
  (measurePreserving_prod_add (volume : Measure Plane) (volume : Measure Plane)).comp
    ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume))

lemma smear_eq (hv : Measurable v) (hv' : Measurable v') (hΓ : Measurable Γ) (z : Plane) :
    smear v v' Γ z = ∫ r : Plane × Plane, v r.1 * Γ r.2 * v' (z - r.2 + r.1) := by
  have h := measurePreserving_neg_shear
  have hm : Measurable fun r : Plane × Plane => v (-r.1) * v' (z - r.2) * Γ (r.2 - r.1) :=
    ((hv.comp measurable_fst.neg).mul (hv'.comp (measurable_const.sub measurable_snd))).mul
      (hΓ.comp (measurable_snd.sub measurable_fst))
  have h2 := integral_map (μ := (volume : Measure (Plane × Plane))) h.measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [h.map_eq] at h2
  rw [smear, h2]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [neg_neg]
  rw [show z - (-r.1 + r.2) = z - r.2 + r.1 by abel, show -r.1 + r.2 - -r.1 = r.2 by abel]
  ring

/-- The integral of `γ` against a function of at most quadratic growth. -/
lemma integral_smear (hv : Measurable v) (hv' : Measurable v') (hΓ : Measurable Γ)
    (hP : Measurable P) (hvi : Integrable v) (hv'i : Integrable v')
    (hv0 : ∀ y, ρ < ‖y‖ → v y = 0) (hv0' : ∀ y, ρ < ‖y‖ → v' y = 0) (hρ : 0 ≤ ρ)
    (hΓi : Integrable fun w => (1 + ‖w‖) ^ 2 * Γ w) (hK : 0 ≤ K)
    (hPK : ∀ x, |P x| ≤ K * (1 + ‖x‖) ^ 2) :
    Integrable (fun z => P z * smear v v' Γ z) ∧ ∫ z, P z * smear v v' Γ z =
      ∫ r : Plane × Plane, v r.1 * Γ r.2 * ∫ z, P (z + r.2 - r.1) * v' z := by
  -- the function after the translation in `z`
  have hH : Integrable fun p : (Plane × Plane) × Plane =>
      v p.1.1 * Γ p.1.2 * (P (p.2 + p.1.2 - p.1.1) * v' p.2) := by
    have h1 : Integrable fun p : (Plane × Plane) × Plane =>
        K * (1 + 2 * ρ) ^ 2 * (v p.1.1 * ((1 + ‖p.1.2‖) ^ 2 * Γ p.1.2) * v' p.2) :=
      ((hvi.mul_prod hΓi).mul_prod hv'i).const_mul _
    refine h1.mono ?_ (.of_forall fun p => ?_)
    · exact (((hv.comp (measurable_fst.comp measurable_fst)).mul
        (hΓ.comp (measurable_snd.comp measurable_fst))).mul ((hP.comp ((measurable_snd.add
          (measurable_snd.comp measurable_fst)).sub (measurable_fst.comp measurable_fst))).mul
            (hv'.comp measurable_snd))).aestronglyMeasurable
    · by_cases h2 : ρ < ‖p.1.1‖
      · rw [hv0 _ h2]; simp
      by_cases h3 : ρ < ‖p.2‖
      · rw [hv0' _ h3]; simp
      have h4 : |P (p.2 + p.1.2 - p.1.1)| ≤ K * (1 + 2 * ρ) ^ 2 * (1 + ‖p.1.2‖) ^ 2 := by
        refine (hPK _).trans ?_
        rw [mul_assoc, ← mul_pow]
        gcongr
        have h5 : ‖p.2 + p.1.2 - p.1.1‖ ≤ ‖p.2‖ + ‖p.1.2‖ + ‖p.1.1‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
        nlinarith [not_lt.1 h2, not_lt.1 h3, mul_nonneg hρ (norm_nonneg p.1.2)]
      simp only [norm_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg hK, abs_of_nonneg (by positivity : 0 ≤ (1 + 2 * ρ) ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ (1 + ‖p.1.2‖) ^ 2)]
      calc _ ≤ |v p.1.1| * |Γ p.1.2| *
            (K * (1 + 2 * ρ) ^ 2 * (1 + ‖p.1.2‖) ^ 2 * |v' p.2|) := by gcongr
        _ = _ := by ring
  have hS : MeasurePreserving (fun p : (Plane × Plane) × Plane => (p.1, p.2 - p.1.2 + p.1.1))
      volume volume := by
    refine (MeasurePreserving.id (volume : Measure (Plane × Plane))).skew_product
      (μc := (volume : Measure Plane)) (μd := volume) (g := fun r z => z - r.2 + r.1)
      ((measurable_snd.sub (measurable_snd.comp measurable_fst)).add
        (measurable_fst.comp measurable_fst)) (.of_forall fun r => ?_)
    have := (measurePreserving_add_right (volume : Measure Plane) (-r.2 + r.1)).map_eq
    simpa only [sub_eq_add_neg, add_assoc] using this
  have hF : Integrable (fun p : (Plane × Plane) × Plane =>
      P p.2 * (v p.1.1 * Γ p.1.2 * v' (p.2 - p.1.2 + p.1.1)))
      ((volume : Measure (Plane × Plane)).prod volume) := by
    refine (hS.integrable_comp_of_integrable hH).congr (.of_forall fun p => ?_)
    simp only [Function.comp]
    rw [show p.2 - p.1.2 + p.1.1 + p.1.2 - p.1.1 = p.2 by abel]
    ring
  have e (z : Plane) : P z * smear v v' Γ z =
      ∫ r : Plane × Plane, P z * (v r.1 * Γ r.2 * v' (z - r.2 + r.1)) := by
    rw [smear_eq hv hv' hΓ, integral_const_mul]
  simp only [e]
  refine ⟨hF.integral_prod_right, ?_⟩
  rw [integral_integral_swap (f := fun (z : Plane) (r : Plane × Plane) =>
    P z * (v r.1 * Γ r.2 * v' (z - r.2 + r.1))) hF.swap]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only
  rw [← integral_const_mul, ← integral_add_right_eq_self _ (r.2 - r.1)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only
  rw [show z + (r.2 - r.1) - r.2 + r.1 = z by abel, show z + (r.2 - r.1) = z + r.2 - r.1 by abel]
  ring

lemma integrable_of_weight (hΓ : Measurable Γ) (hΓi : Integrable fun w => (1 + ‖w‖) ^ 2 * Γ w)
    {f : Plane → ℝ} (hf : Measurable f) (h : ∀ w, |f w| ≤ K * (1 + ‖w‖) ^ 2) :
    Integrable fun w => f w * Γ w := by
  refine (hΓi.norm.const_mul K).mono' (hf.mul hΓ).aestronglyMeasurable (.of_forall fun w => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖w‖) ^ 2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h w) (norm_nonneg _)

lemma integrable_inner_mul (hv : Measurable v) (hvi : Integrable v) (hv0 : ∀ y, ρ < ‖y‖ → v y = 0)
    (ξ : Plane) (n : ℕ) : Integrable fun u => ⟪ξ, u⟫ ^ n * v u := by
  have hm : Measurable fun u : Plane => ⟪ξ, u⟫ ^ n :=
    (by fun_prop : Continuous fun u : Plane => ⟪ξ, u⟫ ^ n).measurable
  refine (hvi.norm.const_mul ((‖ξ‖ * ρ) ^ n)).mono' (hm.mul hv).aestronglyMeasurable
    (.of_forall fun u => ?_)
  by_cases h : ρ < ‖u‖
  · rw [hv0 u h]; simp
  rw [norm_mul, norm_pow]
  gcongr
  exact (norm_inner_le_norm _ _).trans (by gcongr; exact not_lt.1 h)

/-- The second moments of `γ`. -/
lemma integral_inner_sq_smear (hv : Measurable v) (hv' : Measurable v') (hΓ : Measurable Γ)
    (hvi : Integrable v) (hv'i : Integrable v') (hv0 : ∀ y, ρ < ‖y‖ → v y = 0)
    (hv0' : ∀ y, ρ < ‖y‖ → v' y = 0) (hρ : 0 ≤ ρ)
    (hΓi : Integrable fun w => (1 + ‖w‖) ^ 2 * Γ w) (h0 : ∫ u, v u = 0) (h0' : ∫ u, v' u = 0)
    (ξ : Plane) :
    Integrable (fun z => ⟪ξ, z⟫ ^ 2 * smear v v' Γ z) ∧ ∫ z, ⟪ξ, z⟫ ^ 2 * smear v v' Γ z =
      -2 * (∫ u, ⟪ξ, u⟫ * v u) * (∫ u, ⟪ξ, u⟫ * v' u) * ∫ w, Γ w := by
  have hm : Measurable fun u : Plane => ⟪ξ, u⟫ :=
    (by fun_prop : Continuous fun u : Plane => ⟪ξ, u⟫).measurable
  have hb (x : Plane) : |⟪ξ, x⟫ ^ 2| ≤ ‖ξ‖ ^ 2 * (1 + ‖x‖) ^ 2 := by
    rw [abs_pow, ← mul_pow]
    gcongr
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr
    linarith
  obtain ⟨h1, h2⟩ := integral_smear hv hv' hΓ (hm.pow_const 2) hvi hv'i hv0 hv0' hρ hΓi
    (by positivity) hb
  refine ⟨h1, h2.trans ?_⟩
  set S := ∫ z, ⟪ξ, z⟫ ^ 2 * v' z with hS
  set m' := ∫ z, ⟪ξ, z⟫ * v' z with hm'
  have i1 := integrable_inner_mul hv' hv'i hv0' ξ 1
  have i2 := integrable_inner_mul hv' hv'i hv0' ξ 2
  have i3 := integrable_inner_mul hv hvi hv0 ξ 1
  simp only [pow_one] at i1 i3
  have e (r : Plane × Plane) : ∫ z, ⟪ξ, z + r.2 - r.1⟫ ^ 2 * v' z =
      S + 2 * (⟪ξ, r.2⟫ - ⟪ξ, r.1⟫) * m' := by
    have e1 (z : Plane) : ⟪ξ, z + r.2 - r.1⟫ ^ 2 * v' z = ⟪ξ, z⟫ ^ 2 * v' z +
        2 * (⟪ξ, r.2⟫ - ⟪ξ, r.1⟫) * (⟪ξ, z⟫ * v' z) + (⟪ξ, r.2⟫ - ⟪ξ, r.1⟫) ^ 2 * v' z := by
      rw [inner_sub_right, inner_add_right]; ring
    have a1 := i1.const_mul (2 * (⟪ξ, r.2⟫ - ⟪ξ, r.1⟫))
    have a2 : Integrable fun z => ⟪ξ, z⟫ ^ 2 * v' z +
        2 * (⟪ξ, r.2⟫ - ⟪ξ, r.1⟫) * (⟪ξ, z⟫ * v' z) := i2.add a1
    simp only [e1]
    rw [integral_add a2 (hv'i.const_mul _), integral_add i2 a1,
      integral_const_mul, integral_const_mul, h0', mul_zero, add_zero]
  simp only [e]
  have j1 : Integrable Γ := by
    simpa using integrable_of_weight (K := 1) hΓ hΓi (f := fun _ => 1) measurable_const fun w => by
      rw [abs_one, one_mul]; exact one_le_pow₀ (by linarith [norm_nonneg w])
  have j2 : Integrable fun w => ⟪ξ, w⟫ * Γ w :=
    integrable_of_weight (K := ‖ξ‖) hΓ hΓi hm fun w => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      gcongr
      nlinarith [norm_nonneg w]
  have e2 (r : Plane × Plane) : v r.1 * Γ r.2 * (S + 2 * (⟪ξ, r.2⟫ - ⟪ξ, r.1⟫) * m') =
      S * (v r.1 * Γ r.2) + 2 * m' * (v r.1 * (⟪ξ, r.2⟫ * Γ r.2)) -
        2 * m' * ((⟪ξ, r.1⟫ * v r.1) * Γ r.2) := by ring
  simp only [e2]
  have k1 := (hvi.mul_prod j1).const_mul S
  have k2 := (hvi.mul_prod j2).const_mul (2 * m')
  have k3 := (i3.mul_prod j1).const_mul (2 * m')
  have k4 : Integrable (fun r : Plane × Plane => S * (v r.1 * Γ r.2) +
      2 * m' * (v r.1 * (⟪ξ, r.2⟫ * Γ r.2))) (volume.prod volume) := k1.add k2
  rw [Measure.volume_eq_prod, integral_sub k4 k3, integral_add k1 k2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_prod_mul, integral_prod_mul v
      fun w => ⟪ξ, w⟫ * Γ w, integral_prod_mul (fun u => ⟪ξ, u⟫ * v u), h0]
  ring

/-- The integral of `γ`. -/
lemma integral_smear_eq_zero (hv : Measurable v) (hv' : Measurable v') (hΓ : Measurable Γ)
    (hvi : Integrable v) (hv'i : Integrable v') (hv0 : ∀ y, ρ < ‖y‖ → v y = 0)
    (hv0' : ∀ y, ρ < ‖y‖ → v' y = 0) (hρ : 0 ≤ ρ)
    (hΓi : Integrable fun w => (1 + ‖w‖) ^ 2 * Γ w) (h0' : ∫ u, v' u = 0) :
    Integrable (smear v v' Γ) ∧ ∫ z, smear v v' Γ z = 0 := by
  obtain ⟨h1, h2⟩ := integral_smear (P := fun _ => 1) hv hv' hΓ measurable_const hvi hv'i hv0 hv0'
    hρ hΓi zero_le_one fun x => by
      rw [abs_one, one_mul]; exact one_le_pow₀ (by linarith [norm_nonneg x])
  simp only [one_mul, h0', mul_zero, integral_zero] at h1 h2
  exact ⟨h1, h2⟩

end PlanarDrift.DensOctave
