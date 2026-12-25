module

public import PlanarDrift.Proofs.Bg.Elementary.Cutoff
public import PlanarDrift.Proofs.Bg.Hoelder.Decay
public import PlanarDrift.Proofs.Elliptic.Norms.Dual
import PlanarDrift.Proofs.Bg.Basic.Gradient
import PlanarDrift.Proofs.Bg.Basic.L2

/-! Tool for `Good.InteriorUnit` (§13.3): the interior regularity of a solution of
`-σ Δw = ∇·G + q` in a square of side `2l`. The part with the right side is bounded in dual norms by
`TK.NormsDual`; the rest is harmonic, and Caccioppoli's inequality bounds its gradient in `L²`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.InteriorUnit

variable {E : Type*} [NormedAddCommGroup E]

/-- The normalized norm of `L²`. -/
theorem avgNorm_two_eq (z : Plane) {l : ℝ} (hl : 0 < l) (f : Plane → E) :
    avgNorm 2 z l f = ENNReal.ofReal l⁻¹ * eLpNorm f 2 (volume.restrict (openSquare z l)) := by
  have h0 : ENNReal.ofReal (l ^ 2)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [avgNorm, Triadic.squareMeasure_eq_smul z hl, eLpNorm_smul_measure_of_ne_zero h0, smul_eq_mul,
    ENNReal.ofReal_rpow_of_pos (by positivity)]
  congr 2
  rw [show (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 by simp, ← Real.sqrt_eq_rpow, Real.sqrt_inv,
    Real.sqrt_sq hl.le]

theorem side_mul_avgNorm_two (z : Plane) {l : ℝ} (hl : 0 < l) (f : Plane → E) :
    ENNReal.ofReal l * avgNorm 2 z l f = eLpNorm f 2 (volume.restrict (openSquare z l)) := by
  rw [avgNorm_two_eq z hl, ← mul_assoc, ← ENNReal.ofReal_mul hl.le, mul_inv_cancel₀ hl.ne',
    ENNReal.ofReal_one, one_mul]

/-- The gradient of a harmonic function in the square of half the side. -/
theorem exists_harmonic_gradient : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ : ℝ) (v : Plane → ℝ)
    (p : Plane → Plane), 0 < l → σ ∈ Icc (1 / 2 : ℝ) 2 → IsH1 (openSquare z (2 * l)) v p →
    IsWeakSol (openSquare z (2 * l)) (fun _ => σ) 0 0 0 p →
    ENNReal.ofReal l * avgNorm 2 z l p ≤ ENNReal.ofReal C * avgNorm 2 z (2 * l) v := by
  obtain ⟨C, hC, hCa⟩ := Hoelder.exists_caccioppoli_square (lam := 1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨K, hK⟩ := Bg.Cutoff.proof
  refine ⟨2 * √C * |K 1| + 1, by positivity, fun z l σ v p hl hσ hv hs => ?_⟩
  have h2l : 0 < 2 * l := by linarith
  obtain ⟨ζ, hζ, h01, h1, hd⟩ := hK z l (2 * l) hl.le (by linarith)
  have hgr : ∀ x, ‖∇ ζ x‖ ≤ |K 1| / l := fun x => by
    have h := hd 1 x
    rw [← Basic.norm_gradient_eq_iteratedFDeriv, pow_one, show 2 * l - l = l by ring] at h
    exact h.trans (by gcongr; exact le_abs_self _)
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hsub : openSquare z l ⊆ openSquare z (2 * l) := fun x hx i => (hx i).trans (by linarith)
  have hm := (Norms.isOpen_openSquare z l).measurableSet
  have h := hCa z (2 * l) (fun _ => σ) 0 v 0 p 0 h2l (NormsPf.isCoeff_const hσ0 _)
    (ae_of_all _ fun x => ⟨hσ.1, by norm_num; exact hσ.2, by simp⟩) hv MemLp.zero MemLp.zero hs ζ hζ
    h01 0
  simp only [Pi.zero_apply, norm_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, integral_zero, mul_zero, add_zero] at h
  have iv : Integrable (fun x => ‖v x‖ ^ 2) (volume.restrict (openSquare z (2 * l))) :=
    hv.memLp.norm.integrable_sq
  have ip : Integrable (fun x => ‖p x‖ ^ 2) (volume.restrict (openSquare z (2 * l))) :=
    hv.gradMemLp.norm.integrable_sq
  have b1 : ∫ x in openSquare z l, ‖p x‖ ^ 2 ≤
      ∫ x in openSquare z (2 * l), ζ x ^ 2 * ‖p x‖ ^ 2 := by
    have e : ∫ x in openSquare z l, ‖p x‖ ^ 2 = ∫ x in openSquare z l, ζ x ^ 2 * ‖p x‖ ^ 2 :=
      setIntegral_congr_fun hm fun x hx => by simp [h1 x fun i => (hx i).le]
    rw [e]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun x => by positivity) hsub.eventuallyLE
    refine ip.mono' ((hζ.contDiff.continuous.pow 2).aestronglyMeasurable.mul
      ip.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (h01 x).1 (h01 x).2)
  have b2 : ∫ x in openSquare z (2 * l), v x ^ 2 * ‖∇ ζ x‖ ^ 2 ≤
      (|K 1| / l) ^ 2 * ∫ x in openSquare z (2 * l), ‖v x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (iv.const_mul _)
      (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    rw [mul_comm]
    have := hgr x
    gcongr
  have b3 : √(∫ x in openSquare z l, ‖p x‖ ^ 2) ≤
      √C * (|K 1| / l) * √(∫ x in openSquare z (2 * l), ‖v x‖ ^ 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt (integral_nonneg fun x => by positivity)]
    exact b1.trans (h.trans ((mul_le_mul_of_nonneg_left b2 hC.le).trans_eq (by ring)))
  rw [side_mul_avgNorm_two z hl, avgNorm_two_eq z h2l, eLpNorm_two_eq_ofReal_sqrt hv.memLp,
    eLpNorm_two_eq_ofReal_sqrt (hv.gradMemLp.mono_measure (Measure.restrict_mono hsub le_rfl)),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (b3.trans ?_)
  set X := √(∫ x in openSquare z (2 * l), ‖v x‖ ^ 2)
  have e : √C * (|K 1| / l) * X = (2 * √C * |K 1|) * ((2 * l)⁻¹ * X) := by field_simp
  rw [e]
  gcongr
  linarith

/-- The distance from the averages over cells of a solution of `-σ Δw = ∇·G + q`. -/
theorem exists_interior_cells : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l σ : ℝ) (w q : Plane → ℝ)
    (p G : Plane → Plane), 0 < l → σ ∈ Icc (1 / 2 : ℝ) 2 →
    MemLp G 2 (volume.restrict (openSquare z (2 * l))) →
    MemLp q 2 (volume.restrict (openSquare z (2 * l))) → IsH1 (openSquare z (2 * l)) w p →
    IsWeakSol (openSquare z (2 * l)) (fun _ => σ) 0 G q p → ∀ i : ℕ,
    avgNorm 2 z l (fun x => w x - cellMean z l i w x) ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (-(9 / 10 * i) : ℝ)) * (avgNorm 2 z (2 * l) w +
        ENNReal.ofReal (2 * l) * negNorm (1 / 10) z (2 * l) G +
        ENNReal.ofReal ((2 * l) ^ 2) * negNorm (1 / 10) z (2 * l) q) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_harmonic_gradient
  obtain ⟨C₂, hC₂, H₂⟩ := TK.NormsDual.proof (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, H₃⟩ := TK.GridChange.proof (1 / 10) 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₄, hC₄, H₄⟩ := TK.NormsGradient.proof (1 / 10) (by norm_num) (by norm_num)
  refine ⟨C₄ * (C₁ + (C₁ + C₃) * C₂), by positivity, fun z l σ w q p G hl hσ hG hq hw hs i => ?_⟩
  have h2l : 0 < 2 * l := by linarith
  have hσ0 : 0 < σ := by linarith [hσ.1]
  set Q := openSquare z (2 * l) with hQ
  have hQo : IsOpen Q := Norms.isOpen_openSquare _ _
  have hsub : openSquare z l ⊆ Q := fun x hx i => (hx i).trans (by linarith)
  have hc := NormsPf.isCoeff_const hσ0 Q
  obtain ⟨y, r, hy1, hy2, hy3, -⟩ := Bg.Dirichlet.proof Q (fun _ => σ) 0 0 hQo
    (Spaces.isBounded_openSquare _ _) hc le_rfl 0 0
    ⟨MemLp.zero, MemLp.zero, fun φ _ i => by simp⟩ G q hG hq
  simp only [Pi.zero_apply, sub_zero] at hy2
  have hN := H₂ z (2 * l) σ 0 h2l hσ le_rfl G q y r hG hq hy2 hy3
  set N := ENNReal.ofReal (2 * l) * negNorm (1 / 10) z (2 * l) G +
    ENNReal.ofReal ((2 * l) ^ 2) * negNorm (1 / 10) z (2 * l) q with hNdef
  have hN' : funNorm (1 / 10) z (2 * l) y r ≤ ENNReal.ofReal C₂ * N := by
    refine hN.trans (le_of_eq ?_)
    rw [hNdef, ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_mul hC₂.le]
    ring
  have n1 : avgNorm 2 z (2 * l) y ≤ ENNReal.ofReal C₂ * N := le_self_add.trans hN'
  have n2 : ENNReal.ofReal l * negNorm (1 / 10) z (2 * l) r ≤ ENNReal.ofReal C₂ * N :=
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _).trans (le_add_self.trans hN')
  -- the harmonic part
  have hv : IsH1 Q (fun x => w x - y x) (fun x => p x - r x) := hw.sub hy1
  have hvs : IsWeakSol Q (fun _ => σ) 0 0 0 (fun x => p x - r x) := by
    intro φ hφ
    have e1 := hs φ hφ
    have e2 := hy3 φ hφ
    simp only [zero_mul, sub_zero] at e2
    have i1 := DirichletAux.integrable_inner (hc.memLp_flux hw.gradMemLp) (hφ.memLp_gradient 2 _)
    have i2 := DirichletAux.integrable_inner (hc.memLp_flux hy1.gradMemLp) (hφ.memLp_gradient 2 _)
    have e3 : ∫ x in Q, ⟪flux (fun _ => σ) 0 (fun x => p x - r x) x, ∇ φ x⟫ =
        (∫ x in Q, ⟪flux (fun _ => σ) 0 p x, ∇ φ x⟫) -
          ∫ x in Q, ⟪flux (fun _ => σ) 0 r x, ∇ φ x⟫ := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [flux, smul_sub]
    rw [e3, e1, e2]
    simp
  have m1 := H₁ z l σ _ _ hl hσ hv hvs
  have m2 : avgNorm 2 z (2 * l) (fun x => w x - y x) ≤
      avgNorm 2 z (2 * l) w + avgNorm 2 z (2 * l) y :=
    eLpNorm_sub_le (by norm_num)
  have hle : volume.restrict (openSquare z l) ≤ volume.restrict Q :=
    Measure.restrict_mono hsub le_rfl
  have m3 : negNorm (1 / 10) z l r ≤ ENNReal.ofReal C₃ * negNorm (1 / 10) z (2 * l) r := by
    refine le_trans (le_of_eq ?_) (H₃ Plane z z (2 * l) l h2l hl le_rfl (by linarith) r).2
    refine Norms.negNorm_congr _ ?_
    filter_upwards [ae_restrict_mem (Norms.isOpen_openSquare z l).measurableSet] with x hx
    rw [indicator_of_mem (hsub hx)]
  have hrW := hy1.gradMemLp.mono_measure hle
  have hvW := hv.gradMemLp.mono_measure hle
  have m4 : negNorm (1 / 10) z l p ≤
      avgNorm 2 z l (fun x => p x - r x) + negNorm (1 / 10) z l r := by
    have h := Norms.negNorm_add_le (1 / 10) hvW hrW
    simp only [sub_add_cancel] at h
    exact h.trans (add_le_add_left (Norms.negNorm_le_avgNorm hl _ hvW) _)
  have m5 := (H₄ z l hl w p (IsH1.mono (Norms.isOpen_openSquare z l) hsub hw)).1 i
  have e0 : ENNReal.ofReal (C₄ * l * 3 ^ (-((1 - 1 / 10) * i) : ℝ)) =
      ENNReal.ofReal (C₄ * (3 : ℝ) ^ (-(9 / 10 * i) : ℝ)) * ENNReal.ofReal l := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    norm_num
    ring_nf
  rw [e0, mul_assoc] at m5
  refine m5.trans ?_
  have m6 : ENNReal.ofReal l * negNorm (1 / 10) z l p ≤
      ENNReal.ofReal (C₁ + (C₁ + C₃) * C₂) * (avgNorm 2 z (2 * l) w + N) := by
    calc _ ≤ ENNReal.ofReal l * avgNorm 2 z l (fun x => p x - r x) +
          ENNReal.ofReal l * (ENNReal.ofReal C₃ * negNorm (1 / 10) z (2 * l) r) := by
          rw [← mul_add]
          exact mul_le_mul_right (m4.trans (add_le_add_right m3 _)) _
      _ ≤ ENNReal.ofReal C₁ * (avgNorm 2 z (2 * l) w + ENNReal.ofReal C₂ * N) +
          ENNReal.ofReal C₃ * (ENNReal.ofReal C₂ * N) := by
          refine add_le_add (m1.trans ?_) ?_
          · exact mul_le_mul_right (m2.trans (add_le_add_right n1 _)) _
          · rw [mul_left_comm]
            exact mul_le_mul_right n2 _
      _ = ENNReal.ofReal C₁ * avgNorm 2 z (2 * l) w +
          ENNReal.ofReal ((C₁ + C₃) * C₂) * N := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hC₁.le hC₃.le]
          ring
      _ ≤ _ := by
          rw [mul_add (ENNReal.ofReal (C₁ + (C₁ + C₃) * C₂))]
          exact add_le_add
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))) _)
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hC₁.le)) _)
  calc _ ≤ ENNReal.ofReal (C₄ * (3 : ℝ) ^ (-(9 / 10 * i) : ℝ)) *
        (ENNReal.ofReal (C₁ + (C₁ + C₃) * C₂) * (avgNorm 2 z (2 * l) w + N)) :=
        mul_le_mul_right m6 _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hNdef, add_assoc]
        congr 2
        ring

end PlanarDrift.InteriorUnit
