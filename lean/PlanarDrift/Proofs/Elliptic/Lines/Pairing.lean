module

public import PlanarDrift.Proofs.Elliptic.Lines.Density
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Averages
public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Proofs.Residual.Comparison.Parts
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Tools for `TK.WeightedDrift`, §6.4: Hölder bounds and the pairing with the norm of order
`-1/10`, products of functions in `H¹` with functions of class `C¹`, and the divergence and the curl
of the field `ψ`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.Lines

variable {E : Type*} [NormedAddCommGroup E] {z : Plane} {l : ℝ}

/-- The two bounds in the norm of `C^{1/8}` of the square, in units of its side. -/
@[expose] def HBound (z : Plane) (l A : ℝ) (Ψ : Plane → E) : Prop :=
  (∀ x ∈ openSquare z l, ‖Ψ x‖ ≤ A) ∧
    ∀ x ∈ openSquare z l, ∀ y ∈ openSquare z l, ‖Ψ x - Ψ y‖ ≤ A * (‖x - y‖ / l) ^ (1 / 8 : ℝ)

lemma HBound.holderNorm_le (hl : 0 < l) {A : ℝ} (hA : 0 ≤ A) {Ψ : Plane → E}
    (h : HBound z l A Ψ) : holderNorm (1 / 8) z l Ψ ≤ ENNReal.ofReal (2 * A) := by
  rw [two_mul, ENNReal.ofReal_add hA hA]
  refine add_le_add (iSup₂_le fun x hx => ?_) ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h.1 x hx)
  · have hlp : 0 < l ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hl _
    calc _ ≤ ENNReal.ofReal (l ^ (1 / 8 : ℝ)) * ENNReal.ofReal (A / l ^ (1 / 8 : ℝ)) := by
          refine mul_le_mul_right (iSup₂_le fun x hx => iSup₂_le fun y hy => ?_) _
          refine ENNReal.div_le_of_le_mul ?_
          rw [← ofReal_norm, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((h.2 x hx y hy).trans_eq ?_)
          rw [Real.div_rpow (norm_nonneg _) hl.le]
          ring
      _ = ENNReal.ofReal A := by
          rw [← ENNReal.ofReal_mul hlp.le]
          congr 1
          field_simp

lemma HBound.neg {A : ℝ} {Ψ : Plane → E} (h : HBound z l A Ψ) : HBound z l A fun x => -Ψ x := by
  refine ⟨fun x hx => by simpa using h.1 x hx, fun x hx y hy => ?_⟩
  rw [← neg_sub', norm_neg]
  exact h.2 x hx y hy

/-- A bounded function with a bounded derivative. -/
lemma HBound.of_fderiv [NormedSpace ℝ E] {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) {Ψ : Plane → E}
    (hd : Differentiable ℝ Ψ) (h0 : ∀ x, ‖Ψ x‖ ≤ A) (h1 : ∀ x, ‖fderiv ℝ Ψ x‖ ≤ A / r) :
    HBound z (2 * r) (2 * A) Ψ := by
  refine ⟨fun x _ => (h0 x).trans (by linarith), fun x _ y _ => ?_⟩
  have ht : 0 ≤ ‖x - y‖ / (2 * r) := by positivity
  rcases le_total (‖x - y‖ / (2 * r)) 1 with h | h
  · have h2 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hd x) (fun x _ => h1 x) (mem_univ y) (mem_univ x)
    refine h2.trans ?_
    have h3 : ‖x - y‖ / (2 * r) ≤ (‖x - y‖ / (2 * r)) ^ (1 / 8 : ℝ) :=
      Real.self_le_rpow_of_le_one ht h (by norm_num)
    calc A / r * ‖x - y‖ = 2 * A * (‖x - y‖ / (2 * r)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  · have h3 : 1 ≤ (‖x - y‖ / (2 * r)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h (by norm_num)
    calc _ ≤ ‖Ψ x‖ + ‖Ψ y‖ := norm_sub_le _ _
      _ ≤ 2 * A * 1 := by linarith [h0 x, h0 y]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma HBound.smul [NormedSpace ℝ E] {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hl : 0 < l)
    {a : Plane → ℝ} {Ψ : Plane → E} (ha : HBound z l A a) (h : HBound z l B Ψ) :
    HBound z l (2 * (A * B)) fun x => a x • Ψ x := by
  have hAB := mul_nonneg hA hB
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [norm_smul]
    have := mul_le_mul (ha.1 x hx) (h.1 x hx) (norm_nonneg _) hA
    linarith
  · have e : a x • Ψ x - a y • Ψ y = a x • (Ψ x - Ψ y) + (a x - a y) • Ψ y := by
      rw [smul_sub, sub_smul]; abel
    have ht : 0 ≤ (‖x - y‖ / l) ^ (1 / 8 : ℝ) := by positivity
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h1 := mul_le_mul (ha.1 x hx) (h.2 x hx y hy) (norm_nonneg _) hA
    have h2 := mul_le_mul (ha.2 x hx y hy) (h.1 y hy) (norm_nonneg _) (by positivity)
    linarith

/-- The pairing of a field with a small norm of order `-1/10` and a Hölder continuous field. -/
theorem exists_pairing_le : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l A N : ℝ), 0 < l → 0 ≤ A → 0 ≤ N →
    ∀ G Ψ : Plane → Plane, HBound z l A Ψ →
      ENNReal.ofReal l * negNorm (1 / 10) z l G ≤ ENNReal.ofReal N →
      |∫ x in openSquare z l, ⟪G x, Ψ x⟫| ≤ C * l * A * N := by
  obtain ⟨C, hC, h⟩ :=
    TK.PosOfDecay.proof (1 / 10) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨2 * C, by positivity, fun z l A N hl hA hN G => ?_⟩
  have key : ∀ Ψ : Plane → Plane, HBound z l A Ψ →
      ENNReal.ofReal l * negNorm (1 / 10) z l G ≤ ENNReal.ofReal N →
      ∫ x in openSquare z l, ⟪G x, Ψ x⟫ ≤ 2 * C * l * A * N := fun Ψ hΨ hG => by
    have h1 : posNorm (1 / 10) z l Ψ ≤ ENNReal.ofReal (C * (2 * A)) := by
      rw [ENNReal.ofReal_mul hC.le]
      exact ((h Plane z l hl Ψ).2).trans (mul_le_mul_right (hΨ.holderNorm_le hl hA) _)
    have h2 := Norms.pairing_le hl (1 / 10) (G := G) (h1.trans_lt ENNReal.ofReal_lt_top).ne
    have h3 : ENNReal.ofReal (l * ⨍ x in openSquare z l, ⟪G x, Ψ x⟫) ≤
        ENNReal.ofReal (N * (C * (2 * A))) := by
      rw [ENNReal.ofReal_mul hl.le, ENNReal.ofReal_mul hN]
      calc _ ≤ ENNReal.ofReal l * (negNorm (1 / 10) z l G * posNorm (1 / 10) z l Ψ) :=
            mul_le_mul_right h2 _
        _ = (ENNReal.ofReal l * negNorm (1 / 10) z l G) * posNorm (1 / 10) z l Ψ :=
            (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul' hG h1
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    rw [Hoelder.setIntegral_eq_sq_mul hl]
    nlinarith
  intro Ψ hΨ hG
  refine abs_le.2 ⟨?_, key Ψ hΨ hG⟩
  have := key _ hΨ.neg hG
  simp only [inner_neg_right, integral_neg] at this
  linarith

/-- A function in `L²` against a bounded function. -/
lemma abs_integral_mul_le (hl : 0 < l) {S B : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) {f h : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) (hh : ContinuousOn h (openSquare z l))
    (hS' : ∀ x ∈ openSquare z l, |h x| ≤ S) (hB' : avgNorm 2 z l f ≤ ENNReal.ofReal B) :
    |∫ x in openSquare z l, f x * h x| ≤ l ^ 2 * (S * B) := by
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have hO := Spaces.isOpen_openSquare z l
  have hle : ∀ᵐ x ∂volume.restrict (openSquare z l), ‖f x * h x‖ ≤ S * ‖f x‖ := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hS' x hx) (norm_nonneg _)
  have hm : MemLp (fun x => f x * h x) 2 (volume.restrict (openSquare z l)) :=
    hf.of_le_mul (hf.aestronglyMeasurable.mul (hh.aestronglyMeasurable hO.measurableSet)) hle
  have hm' := (Norms.memLp_squareMeasure_iff hl).2 hm
  have h1 : avgNorm 1 z l (fun x => f x * h x) ≤ ENNReal.ofReal (S * B) := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans
      ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm'.aestronglyMeasurable
        (Norms.ae_squareMeasure hle) 2).trans ?_)
    rw [ENNReal.ofReal_mul hS]
    exact mul_le_mul_right hB' _
  rw [Hoelder.setIntegral_eq_sq_mul hl, abs_mul, abs_of_nonneg (by positivity : 0 ≤ l ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Norms.setAverage_eq_integral, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq_of_le ?_ h1)
  exact (eLpNorm_one_eq_lintegral_enorm hm'.aestronglyMeasurable).symm

/-! ### The derivatives of `ψ` -/

/-- What is used about `∇·ψ` and `curl ψ`. -/
structure IsDeriv (z : Plane) (r : ℝ) (g : Plane → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 g
  compact : HasCompactSupport g
  support : tsupport g ⊆ openSquare z (2 * r)
  le : ∀ x, ‖g x‖ ≤ 2 / r
  fderiv_le : ∀ x, ‖fderiv ℝ g x‖ ≤ 2 / r / r

lemma isDeriv_of_clm {r : ℝ} {ψ : Plane → Plane} (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ openSquare z (2 * r))
    (hb : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ (r ^ j)⁻¹) (Λ : (Plane →L[ℝ] Plane) →L[ℝ] ℝ)
    (hΛ : ∀ M, ‖Λ M‖ ≤ 2 * ‖M‖) : IsDeriv z r fun x => Λ (fderiv ℝ ψ x) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have hsub : tsupport (fun x => Λ (fderiv ℝ ψ x)) ⊆ tsupport ψ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ψ)
    refine support_fderiv_subset ℝ fun h0 => hx ?_
    simp [h0]
  refine ⟨Λ.contDiff.comp h1, hc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hs,
    fun x => (hΛ _).trans ?_, fun x => ?_⟩
  · have := hb 1 (by norm_num) x
    rw [norm_iteratedFDeriv_one, pow_one] at this
    rw [div_eq_mul_inv]
    linarith
  · have h2 := (Λ.hasFDerivAt (x := fderiv ℝ ψ x)).comp x
      (h1.differentiable one_ne_zero x).hasFDerivAt
    have h3 := hb 2 le_rfl x
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h3
    have h4 : ‖Λ‖ ≤ 2 := Λ.opNorm_le_bound (by norm_num) hΛ
    have h5 : fderiv ℝ (fun x => Λ (fderiv ℝ ψ x)) x = Λ.comp (fderiv ℝ (fderiv ℝ ψ) x) :=
      h2.fderiv
    rw [h5]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul h4 h3 (norm_nonneg _)
      (by norm_num)).trans_eq ?_)
    rw [div_div, div_eq_mul_inv, sq]

lemma norm_entry_le (M : Plane →L[ℝ] Plane) (i j : Fin 2) :
    ‖M (EuclideanSpace.single i 1) j‖ ≤ ‖M‖ := by
  refine (PiLp.norm_apply_le _ j).trans ((M.le_opNorm _).trans_eq ?_)
  simp

/-- An entry of a matrix, as a linear map. -/
@[expose] noncomputable def entry (i j : Fin 2) : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp
    (ContinuousLinearMap.apply ℝ Plane (EuclideanSpace.single i 1))

theorem isDeriv_divergence_curl {r : ℝ} {ψ : Plane → Plane} (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ openSquare z (2 * r))
    (hb : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ (r ^ j)⁻¹) :
    IsDeriv z r (divergence ψ) ∧ IsDeriv z r (curl ψ) := by
  constructor
  · refine isDeriv_of_clm hψ hc hs hb (entry 0 0 + entry 1 1) fun M => ?_
    exact (norm_add_le _ _).trans ((add_le_add (norm_entry_le M 0 0) (norm_entry_le M 1 1)).trans_eq
      (two_mul _).symm)
  · refine isDeriv_of_clm hψ hc hs hb (entry 0 1 - entry 1 0) fun M => ?_
    exact (norm_sub_le _ _).trans ((add_le_add (norm_entry_le M 0 1) (norm_entry_le M 1 0)).trans_eq
      (two_mul _).symm)

end PlanarDrift.Lines
