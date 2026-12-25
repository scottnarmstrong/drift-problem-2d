module

public import PlanarDrift.Proofs.Flow.Square.DriftTested
public import PlanarDrift.Proofs.Elliptic.Interior.Tools
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Lemma 7.1, §7.1: the pairings of the proof with real numbers for the norms, and the
absorption of the small terms of the energy estimate. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowSquare

variable {z : Plane} {l : ℝ}

/-- The inequality of Cauchy and Schwarz with the normalized norms. -/
theorem abs_setIntegral_mul_le (hl : 0 < l) {f g : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict (openSquare z l)))
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    |∫ x in openSquare z l, f x * g x| ≤
      l ^ 2 * ((avgNorm 2 z l f).toReal * (avgNorm 2 z l g).toReal) := by
  have h := NormsGrid.abs_integral_inner_le hl hf hg
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (NormsGrid.avgNorm_ne_top hl hf)
    (NormsGrid.avgNorm_ne_top hl hg)) h
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ← Norms.setAverage_eq_integral] at h1
  rw [Hoelder.setIntegral_eq_sq_mul hl, abs_mul, abs_of_nonneg (by positivity : 0 ≤ l ^ 2)]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h1) (by positivity)
  congr 2
  ext x
  simp [mul_comm]

theorem setIntegral_sq_eq (hl : 0 < l) {f : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict (openSquare z l))) :
    ∫ x in openSquare z l, f x ^ 2 = l ^ 2 * (avgNorm 2 z l f).toReal ^ 2 := by
  have h0 : 0 ≤ ∫ x in openSquare z l, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [Triadic.avgNorm_two_eq z hl hf, ENNReal.toReal_ofReal (by positivity), div_pow]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt h0]
  field_simp

theorem avgNorm_toReal_le (hl : 0 < l) {f : Plane → ℝ} {p : Plane → Plane}
    (hf : IsH1 (openSquare z l) f p) :
    (avgNorm 2 z l f).toReal ≤ (funNorm (1 / 10) z l f p).toReal :=
  ENNReal.toReal_mono (Norms.funNorm_ne_top hl _ hf) le_self_add

theorem funNorm_sub_toReal_le (hl : 0 < l) {f g : Plane → ℝ} {p q : Plane → Plane}
    (hf : IsH1 (openSquare z l) f p) (hg : IsH1 (openSquare z l) g q) :
    (funNorm (1 / 10) z l (fun x => f x - g x) (fun x => p x - q x)).toReal ≤
      (funNorm (1 / 10) z l f p).toReal + (funNorm (1 / 10) z l g q).toReal := by
  have h1 := Norms.funNorm_ne_top hl (1 / 10) hf
  have h2 := Norms.funNorm_ne_top hl (1 / 10) hg
  rw [← ENNReal.toReal_add h1 h2]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) ?_
  rw [funNorm, funNorm, funNorm]
  calc _ ≤ (avgNorm 2 z l f + avgNorm 2 z l g) +
        ENNReal.ofReal l * (negNorm (1 / 10) z l p + negNorm (1 / 10) z l q) := by
        gcongr
        exacts [NormsGrid.avgNorm_sub_le f g, Norms.negNorm_sub_le _ hf.gradMemLp hg.gradMemLp]
    _ = _ := by ring

/-- One half of (7.2), §7.1. -/
theorem exists_pair_drift : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l K : ℝ), 0 < l → 0 ≤ K →
    ∀ e : Plane → Plane, holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K →
    ∀ (φ v : Plane → ℝ) (q p : Plane → Plane), IsH1 (openSquare z l) φ q →
      IsH1 (openSquare z l) v p → |∫ x in openSquare z l, φ x * ⟪e x, p x⟫| ≤
        C * l * K * ((funNorm (1 / 10) z l v p).toReal * (funNorm (1 / 10) z l φ q).toReal) := by
  obtain ⟨C, hC, h⟩ := exists_pairing
  refine ⟨C, hC, fun z l K hl hK e he φ v q p hφ hv => ?_⟩
  refine (h z l K hl hK e he φ q p hφ hv.gradMemLp).trans ?_
  calc _ = C * l * K * ((l * (negNorm (1 / 10) z l p).toReal) *
        (funNorm (1 / 10) z l φ q).toReal) := by ring
    _ ≤ _ := by gcongr; exact mul_negNorm_toReal_le hl hv

/-- The product of a function with a bounded field. -/
theorem memLp_smul_field (hl : 0 < l) {K : ℝ} (hK : 0 ≤ K) {e : Plane → Plane}
    (he : holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K) {g : Plane → ℝ}
    (hg : MemLp g 2 (volume.restrict (openSquare z l))) :
    MemLp (fun x => g x • e x) 2 (volume.restrict (openSquare z l)) ∧
      (negNorm (1 / 10) z l fun x => g x • e x) ≤ ENNReal.ofReal K * avgNorm 2 z l g := by
  have hm := (Norms.isOpen_openSquare z l).measurableSet
  have hem := (continuousOn_of_holderNorm hl hK he).aestronglyMeasurable (μ := volume) hm
  have hb : ∀ᵐ x ∂volume.restrict (openSquare z l), ‖g x • e x‖ ≤ K * ‖g x‖ :=
    (ae_restrict_iff' hm).2 (.of_forall fun x hx => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((Norms.holderNorm_bounds hl hK he).1 x hx) (norm_nonneg _))
  have h1 : MemLp (fun x => g x • e x) 2 (volume.restrict (openSquare z l)) :=
    MemLp.of_le_mul hg (hg.aestronglyMeasurable.smul hem) hb
  refine ⟨h1, (Norms.negNorm_le_avgNorm hl _ h1).trans ?_⟩
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((Norms.memLp_squareMeasure_iff hl).2 h1).aestronglyMeasurable
    (Measure.ae_smul_measure hb _) 2

theorem memLp_inner_field (hl : 0 < l) {K : ℝ} (hK : 0 ≤ K) {e : Plane → Plane}
    (he : holderNorm (1 / 8) z l e ≤ ENNReal.ofReal K) {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict (openSquare z l))) :
    MemLp (fun x => ⟪e x, p x⟫) 2 (volume.restrict (openSquare z l)) := by
  have hm := (Norms.isOpen_openSquare z l).measurableSet
  have hem := (continuousOn_of_holderNorm hl hK he).aestronglyMeasurable (μ := volume) hm
  refine MemLp.of_le_mul (c := K) hp (hem.inner hp.aestronglyMeasurable)
    ((ae_restrict_iff' hm).2 (.of_forall fun x hx => (norm_inner_le_norm _ _).trans ?_))
  exact mul_le_mul_of_nonneg_right ((Norms.holderNorm_bounds hl hK he).1 x hx) (norm_nonneg _)

/-- §7.1: the absorption. `F`, `X` are the norms of `f` and `u` in `H^{9/10}`, `a` is the norm
of `u` in `L²`, `Y` that of the divergence of the flux, `L = ℓ²`, and `κ` is small. -/
theorem absorb {C F X a Y L κ : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L) (hF : 0 ≤ F) (hX : 0 ≤ X) (ha : 0 ≤ a)
    (hκ : 0 ≤ κ) (hκ1 : 64 * C ^ 2 * L * κ ≤ 1)
    (h1 : L * a ^ 2 ≤ L * (F * a) + κ * (2 * (F * X) + X ^ 2)) (h2 : X ≤ C * Y)
    (h3 : Y = L * (F + a) + κ * (2 * F + X)) : a ≤ 2 * F ∧ Y ≤ 6 * C * L * F := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hC2 : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
  have hCL : 1 ≤ C ^ 2 * L := one_le_mul_of_one_le_of_one_le (hC.trans hC2) hL
  have hκ2 : κ ≤ 1 / 64 := by
    have e1 := le_mul_of_one_le_left hκ hCL
    linarith only [e1, hκ1]
  have hκ3 : C * κ ≤ 1 / 64 := by
    have e1 := mul_le_mul_of_nonneg_right hC2 hκ
    have e2 := mul_le_mul_of_nonneg_right hL (mul_nonneg (sq_nonneg C) hκ)
    linarith only [e1, e2, hκ1]
  set T := L * (F + a) with hT
  have hFa : F + a ≤ T := le_mul_of_one_le_left (add_nonneg hF ha) hL
  have hT0 : 0 ≤ T := mul_nonneg hL0 (add_nonneg hF ha)
  have hTC : T ≤ C * T := le_mul_of_one_le_left hT0 hC
  have hCT : 0 ≤ C * T := mul_nonneg hC0 hT0
  have hX1 : X ≤ 2 * (C * T) := by
    have e1 : C * Y = C * T + C * κ * (2 * F + X) := by rw [h3]; ring
    have e2 : C * κ * (2 * F + X) ≤ 1 / 64 * (2 * F + X) :=
      mul_le_mul_of_nonneg_right hκ3 (add_nonneg (mul_nonneg zero_le_two hF) hX)
    linarith only [h2, e1, e2, hFa, hTC, hCT, ha]
  have h4 : 2 * (F * X) + X ^ 2 ≤ 8 * (C * T) ^ 2 := by
    have e1 : F ≤ C * T := by linarith only [hFa, hTC, ha]
    have e2 : F * X ≤ (C * T) * (2 * (C * T)) := mul_le_mul e1 hX1 hX hCT
    have e3 : X ^ 2 ≤ (2 * (C * T)) ^ 2 := pow_le_pow_left₀ hX hX1 2
    linarith only [e2, e3]
  have h5 : κ * (2 * (F * X) + X ^ 2) ≤ L * ((F + a) ^ 2 / 8) := by
    have e1 : 0 ≤ L * ((F + a) ^ 2 / 8) :=
      mul_nonneg hL0 (div_nonneg (sq_nonneg _) (Nat.ofNat_nonneg 8))
    calc _ ≤ κ * (8 * (C * T) ^ 2) := mul_le_mul_of_nonneg_left h4 hκ
      _ = (64 * C ^ 2 * L * κ) * (L * ((F + a) ^ 2 / 8)) := by rw [hT]; ring
      _ ≤ 1 * (L * ((F + a) ^ 2 / 8)) := mul_le_mul_of_nonneg_right hκ1 e1
      _ = _ := one_mul _
  have h6 : a ^ 2 ≤ F * a + (F + a) ^ 2 / 8 := by
    refine le_of_mul_le_mul_left ?_ (one_pos.trans_le hL)
    linarith only [h1, h5]
  have h7 : a ≤ 2 * F := by
    by_contra! h
    have ha0 : 0 < a := by linarith only [h, hF]
    have e1 : F * a ≤ a / 2 * a := mul_le_mul_of_nonneg_right (by linarith only [h]) ha
    have e2 : (F + a) ^ 2 ≤ (3 / 2 * a) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hF ha) (by linarith only [h]) 2
    linarith only [h6, e1, e2, mul_pos ha0 ha0]
  refine ⟨h7, ?_⟩
  have h8 : T ≤ 3 * (L * F) :=
    (mul_le_mul_of_nonneg_left (by linarith only [h7] : F + a ≤ 3 * F) hL0).trans_eq (by ring)
  have h9 : C * T ≤ 3 * (C * (L * F)) :=
    (mul_le_mul_of_nonneg_left h8 hC0).trans_eq (by ring)
  have h10 : κ * (2 * F + X) ≤ 1 / 64 * (2 * F + X) :=
    mul_le_mul_of_nonneg_right hκ2 (add_nonneg (mul_nonneg zero_le_two hF) hX)
  have h11 : L * F ≤ C * (L * F) := le_mul_of_one_le_left (mul_nonneg hL0 hF) hC
  have h12 : F ≤ L * F := le_mul_of_one_le_left hF hL
  rw [h3]
  linarith only [h8, h9, h10, h11, h12, hX1, hF]

end PlanarDrift.FlowSquare

end
