module

public import PlanarDrift.Statements.Elliptic.Small
public import PlanarDrift.Statements.Elliptic.Gauge
import PlanarDrift.Proofs.Elliptic.SmallB.Scales
import PlanarDrift.Proofs.Model.SetupSpace

/-! Target `BC.ExcessTail.Stmt`: clause (E) of the induction statement for `1 ≤ r ≤ η^{-2/5}`,
§§5.1–5.2. The field `𝐚_r - ā_r I` is given by the divergence and the curl of the residual, whose
linear part is bounded by `BC.LinearSup`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace SmallB

private theorem abs_entry_le (L : Plane →L[ℝ] Plane) (i j : Fin 2) :
    |L (EuclideanSpace.single i 1) j| ≤ ‖L‖ := by
  refine (PiLp.norm_apply_le (L (EuclideanSpace.single i 1)) j).trans ?_
  simpa using L.le_opNorm (EuclideanSpace.single i (1 : ℝ))

/-- Divergence and curl of two fields differ by the difference of the derivatives. -/
theorem abs_div_curl_le (e f : Plane → Plane) (x : Plane) :
    |divergence e x| + |curl e x| ≤ |divergence f x| + |curl f x| +
      4 * ‖fderiv ℝ e x - fderiv ℝ f x‖ := by
  set L := fderiv ℝ e x - fderiv ℝ f x with hL
  have h1 : divergence e x = divergence f x +
      (L (EuclideanSpace.single 0 1) 0 + L (EuclideanSpace.single 1 1) 1) := by
    simp only [divergence, hL, sub_apply, PiLp.sub_apply]; ring
  have h2 : curl e x = curl f x +
      (L (EuclideanSpace.single 0 1) 1 - L (EuclideanSpace.single 1 1) 0) := by
    simp only [curl, hL, sub_apply, PiLp.sub_apply]; ring
  have a1 := abs_entry_le L 0 0
  have a2 := abs_entry_le L 1 1
  have a3 := abs_entry_le L 0 1
  have a4 := abs_entry_le L 1 0
  rw [h1, h2]
  have b1 := abs_add_le (divergence f x)
    (L (EuclideanSpace.single 0 1) 0 + L (EuclideanSpace.single 1 1) 1)
  have b2 := abs_add_le (curl f x)
    (L (EuclideanSpace.single 0 1) 1 - L (EuclideanSpace.single 1 1) 0)
  have b3 := abs_add_le (L (EuclideanSpace.single 0 1) 0) (L (EuclideanSpace.single 1 1) 1)
  have b4 := abs_sub (L (EuclideanSpace.single 0 1) 1) (L (EuclideanSpace.single 1 1) 0)
  linarith only [a1, a2, a3, a4, b1, b2, b3, b4]

theorem sq_add_sq_le_of_abs {x y B : ℝ} (h : |x| + |y| ≤ B) : x ^ 2 + y ^ 2 ≤ B ^ 2 := by
  rw [← sq_abs x, ← sq_abs y]
  exact (pow_add_pow_le (abs_nonneg x) (abs_nonneg y) two_ne_zero).trans
    (pow_le_pow_left₀ (add_nonneg (abs_nonneg x) (abs_nonneg y)) h 2)

/-- The distance of `𝐚_r` from `σ I` at one point, by the linear part of the residual. -/
theorem field_le {η r σ T D S : ℝ} {b e : Plane → Plane} {x : Plane}
    (hdiv : r ^ 2 * divergence (residual η b r) x = density η b r x - 1)
    (hT : r ^ 2 * (|divergence e x| + |curl e x|) ≤ T)
    (hD : ‖r ^ 2 • (fderiv ℝ (residual η b r) x - fderiv ℝ e x)‖ ≤ D) (hσ : |σ - 1| ≤ S) :
    |density η b r x - σ| + |stream η b r x| ≤ T + 4 * D + S := by
  have hr : 0 ≤ r ^ 2 := sq_nonneg r
  have h2 := mul_le_mul_of_nonneg_left (abs_div_curl_le (residual η b r) e x) hr
  rw [norm_smul, Real.norm_of_nonneg hr] at hD
  have h4 : |density η b r x - 1| = r ^ 2 * |divergence (residual η b r) x| := by
    rw [← hdiv, abs_mul, abs_of_nonneg hr]
  have h5 : |stream η b r x| = r ^ 2 * |curl (residual η b r) x| := by
    rw [stream, abs_mul, abs_of_nonneg hr]
  have h6 : |density η b r x - σ| ≤ |density η b r x - 1| + |σ - 1| := by
    have := abs_sub (density η b r x - 1) (σ - 1)
    rwa [sub_sub_sub_cancel_right] at this
  linarith only [h2, h4, h5, h6, hT, hD, hσ]

/-- The size of the bound of the excess, §§5.1–5.2. -/
theorem size_le {A η q g P L s : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hP : 1 ≤ P)
    (hL : 1 ≤ L) (h : η ≤ q * √g) (hs : s ≤ √L) (hs0 : 0 ≤ s) :
    2 * (A * √(6 * P * L) * η * s) ≤ 6 * A * q * √(P * g) * L := by
  have hts : √(6 * P * L) * s ≤ 3 * √P * L := by
    refine (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    have : 0 ≤ P * L ^ 2 := by positivity
    linarith only [this]
  calc 2 * (A * √(6 * P * L) * η * s) = 2 * A * η * (√(6 * P * L) * s) := by ring
    _ ≤ 2 * A * (q * √g) * (3 * √P * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two hA)) hts
          (mul_nonneg (Real.sqrt_nonneg _) hs0)
          (mul_nonneg (mul_nonneg zero_le_two hA) (mul_nonneg hq (Real.sqrt_nonneg _)))
    _ = 6 * A * q * √(P * g) * L := by rw [Real.sqrt_mul (by linarith)]; ring

/-- The arithmetic of the exceptional probability, §5.1. -/
theorem prob_le {C r g P : ℝ} (hr : 0 < r) (hg : 0 < g) (hP : 1 ≤ P) (hL : 0 ≤ Real.log g⁻¹)
    (hC : C ≤ g⁻¹) (hrg : r ≤ g⁻¹) :
    C * r ^ 4 * Real.exp (-√(6 * P * Real.log g⁻¹) ^ 2) ≤ g ^ P := by
  have hgi : g⁻¹ = Real.exp (Real.log g⁻¹) := (Real.exp_log (by positivity)).symm
  rw [Real.sq_sqrt (by positivity)]
  calc C * r ^ 4 * Real.exp (-(6 * P * Real.log g⁻¹))
      ≤ g⁻¹ * g⁻¹ ^ 4 * Real.exp (-(6 * P * Real.log g⁻¹)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hC (pow_le_pow_left₀ hr.le hrg 4) (pow_nonneg hr.le 4) (inv_nonneg.2 hg.le))
          (Real.exp_pos _).le
    _ = Real.exp (5 * Real.log g⁻¹ - 6 * P * Real.log g⁻¹) := by
        rw [← pow_succ', hgi, Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
    _ ≤ Real.exp (-(P * Real.log g⁻¹)) := Real.exp_le_exp.2 (by
        linarith only [le_mul_of_one_le_left hL hP])
    _ = g ^ P := by
        rw [Real.rpow_def_of_pos hg, Real.log_inv]
        congr 1
        ring

end SmallB

open SmallB

/-- Clause (E) for small scales, §§5.1–5.2. -/
theorem BC.ExcessTail.proof_of (hS : BC.Series.Stmt) (hA : BC.Diffusivity.Stmt)
    (hE : BC.ExcessBound.Stmt) (hR : BC.Remainder.Stmt) (hL : BC.LinearSup.Stmt)
    (hD : Gauge.Divergence.Stmt) : BC.ExcessTail.Stmt := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hS⟩ := hS
  obtain ⟨C₂, c₂, hC₂, hc₂, hA⟩ := hA
  obtain ⟨C₃, c₃, hC₃, hc₃, hR⟩ := hR
  obtain ⟨C₄, hC₄, hL⟩ := hL
  intro μ _ Q hμ
  have hQ := hμ.nondegenerate
  set c := min (min c₁ c₂) (min c₃ (min (1 / (4 * C₁)) (1 / (4 * C₂)))) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨η₀, hη₀, hs⟩ := exists_scales hQ hc0 C₄
  set A := C₄ + 8 * C₃ + C₂ with hAdef
  have hA0 : 0 < A := by positivity
  refine ⟨max 1 (6 * A * √(8 * Real.pi / Q)), η₀, le_max_left _ _, hη₀,
    fun η r P hη hη0 hr hrη hP z => ?_⟩
  obtain ⟨s1, s2, hg, s4, s5, s6, s7⟩ := hs η r hη hη0 hr hrη
  set g := coupling η Q r with hgdef
  set L := Real.log g⁻¹ with hLdef
  have hr0 : 0 < r := one_pos.trans_le hr
  have hlog0 : 0 ≤ Real.log r := Real.log_nonneg hr
  have hL1 : 1 ≤ L := by linarith only [s7, hlog0]
  have t1 : η * r ≤ c₁ := s1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have t2 : η * r ≤ c₂ := s1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have t3 : η * r ≤ c₃ := s1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t4 : C₁ * (η * r) ≤ 1 / 4 := by
    have h : η * r ≤ 1 / (4 * C₁) := s1.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have t5 : C₂ * η ≤ 1 / 4 := by
    have h : η * r ≤ 1 / (4 * C₂) := s1.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h' : η ≤ 1 / (4 * C₂) := (le_mul_of_one_le_right hη.le hr).trans h
    rw [le_div_iff₀ (by positivity)] at h'
    linarith only [h']
  have hσ : |runningDiffusivity μ η r - 1| ≤ C₂ * η :=
    (hA μ Q η r hμ hη hr0 t2).trans (mul_le_mul_of_nonneg_left s2 hC₂.le)
  set σ := runningDiffusivity μ η r with hσdef
  set t := √(6 * P * L) with ht
  have ht1 : 1 ≤ t := Real.one_le_sqrt.2
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hP) hL1)
  set s := √(1 + Real.log r) with hsdef
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (le_add_of_nonneg_right hlog0)
  refine (measure_mono fun b hb => ?_).trans ((hL μ Q η r hμ hη hr z t ht1).trans
    (ENNReal.ofReal_le_ofReal (prob_le hr0 hg hP (zero_le_one.trans hL1) s5 s6)))
  by_contra hb'
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hb'
  rw [mem_ofPred_eq] at hb
  refine (not_le_of_gt hb) ?_
  have hbm := b.measurable_coe
  have hb1 := b.norm_value_le
  obtain ⟨hS, -⟩ := hS η r b hη hr0 t1 hbm hb1
  obtain ⟨cR, hdiv⟩ := hD η r b hη.le hr0 hbm hb1
  obtain ⟨-, hR⟩ := hR μ Q η r hμ hη hr t3 b
  have hρ (x : Plane) : 3 / 4 ≤ density η b r x ∧ density η b r x ≤ 5 / 4 := by
    have := abs_le.1 ((hS x).1.trans t4)
    constructor <;> linarith only [this.1, this.2]
  have hk (x : Plane) : |stream η b r x| ≤ 1 / 4 := (hS x).2.1.trans t4
  have cd := cR.continuous_fderiv one_ne_zero
  have cρ : Continuous (density η b r) := by
    have h1 : density η b r = fun x => r ^ 2 * divergence (residual η b r) x + 1 := by
      funext x; linarith only [hdiv x]
    rw [h1]; unfold divergence; fun_prop
  have ck : Continuous (stream η b r) := by
    unfold stream curl; fun_prop
  have hco : IsCoeff (openSquare z r) (density η b r) (stream η b r) :=
    ⟨cρ.aestronglyMeasurable, ck.aestronglyMeasurable, 2, two_pos, .of_forall fun x =>
      ⟨by linarith only [(hρ x).1], by linarith only [(hρ x).2], by linarith only [hk x]⟩⟩
  have hσ1 := abs_le.1 (hσ.trans t5)
  set B := A * t * η * s with hB
  have hB0 : 0 ≤ B := by positivity
  have hpt (x : Plane) (hx : x ∈ openSquare z r) :
      (density η b r x - σ) ^ 2 + stream η b r x ^ 2 ≤ B ^ 2 := by
    have h8 : η ≤ t * η * s := by
      calc η = 1 * η * 1 := by ring
        _ ≤ t * η * s := by gcongr
    have h10 : (8 * C₃ + C₂) * η ≤ (8 * C₃ + C₂) * (t * η * s) :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    have h11 : B = C₄ * t * η * s + (8 * C₃ + C₂) * (t * η * s) := by
      rw [hB, hAdef]; ring
    refine sq_add_sq_le_of_abs ((field_le (D := 2 * C₃ * η) (hdiv x) (hb' x hx) ?_ hσ).trans ?_)
      (B := B)
    · refine (hR x).2.trans ?_
      refine (mul_le_mul_of_nonneg_left (b := η + (η * r) ^ 2) (c := 2 * η)
        (by linarith only [s2]) hC₃.le).trans_eq (by ring)
    · rw [h11]
      linarith only [h10]
  have hsq : MeasurableSet (openSquare z r) := by
    have h : openSquare z r = ⋂ i : Fin 2, {x : Plane | |x i - z i| < r / 2} := by
      ext x; simp [openSquare]
    rw [h]
    exact .iInter fun i => measurableSet_lt (by fun_prop) (by fun_prop)
  refine (hE z r σ B _ _ hr0 hco (by linarith only [hσ1.1]) hB0
    ((ae_restrict_mem hsq).mono fun x hx => ⟨(hρ x).1, hpt x hx⟩)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (size_le hA0.le (Real.sqrt_nonneg _) hP hL1 s4 (Real.sqrt_le_sqrt s7)
    (Real.sqrt_nonneg _)).trans ?_
  have h1 : 0 ≤ √(P * g) * L := by positivity
  rw [mul_assoc _ _ L, mul_assoc _ _ L]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) h1

end PlanarDrift
