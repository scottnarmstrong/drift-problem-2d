module

public import PlanarDrift.Proofs.Density.Lower.Compare
public import PlanarDrift.Proofs.Closing.Density1
public import PlanarDrift.Proofs.Closing.Model1

/-! `Density.LowerPoint.Stmt`, Lemma 10.2 (i), §10.1: the lower bound for the
density at the point `x` for one realization. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DensLower

/-- Averages over a disk are monotone. -/
theorem setAverage_mono {x : Plane} {d : ℝ} {f g : Plane → ℝ} (hf : IntegrableOn f (ball x d))
    (hg : IntegrableOn g (ball x d)) (h : ∀ y ∈ ball x d, f y ≤ g y) :
    ⨍ y in ball x d, f y ≤ ⨍ y in ball x d, g y := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hf hg measurableSet_ball h)
    (inv_nonneg.2 measureReal_nonneg)

/-- The average of the fourth power of an indicator is at most one. -/
theorem average_indicator_le {x : Plane} {d : ℝ} (hd : 0 < d) {S : Set Plane}
    (hS : MeasurableSet S) :
    (⨍ y in ball x d, S.indicator (1 : Plane → ℝ) y ^ 4) ^ (1 / 4 : ℝ) ≤ 1 := by
  have e : ∀ y, S.indicator (1 : Plane → ℝ) y ^ 4 = S.indicator 1 y := fun y => by
    by_cases hy : y ∈ S <;> simp [hy]
  simp only [e]
  refine Real.rpow_le_one ?_ ?_ (by norm_num)
  · rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg (indicator_nonneg fun _ _ => zero_le_one))
  · have hc : IntegrableOn (fun _ : Plane => (1 : ℝ)) (ball x d) :=
      integrableOn_const measure_ball_lt_top.ne
    refine (setAverage_mono (hc.indicator hS) hc fun y _ =>
      indicator_le_self' (fun _ _ => zero_le_one) y).trans (le_of_eq ?_)
    rw [setAverage_const (measure_ball_pos _ _ hd).ne' measure_ball_lt_top.ne]

/-- §10.1: `K'` does not meet `B_{3d}(x)`. -/
theorem notMem_tubeStart {d : ℝ} (hd : 0 < d) {x y : Plane} (hy : y ∈ ball x (3 * d)) :
    y ∉ tubeStart d x := by
  intro h
  have a := (abs_apply_sub_le y _ 0).trans_lt (mem_ball.1 h)
  have b := (abs_apply_sub_le y x 0).trans_lt (mem_ball.1 hy)
  rw [(add_single_apply x _).1, abs_lt] at a
  rw [abs_lt] at b
  linarith [a.1, b.2]

/-- §10.1: the bound from below for `f(x)`, `f = 𝖦* 1_{K'}`. -/
theorem start_le (hK : Killed.Kernel.Stmt) (hA : Killed.Adjoint.Stmt) (hΘ : Density.Theta.Stmt)
    (hH : Density.SmallHarnack.Stmt) {η d γ : ℝ} {b : Plane → Plane} {x : Plane} (hη : 0 ≤ η)
    (hd : 0 < d) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hγ : 0 < γ)
    (hW : ∀ y ∈ tubeStart d x, γ ≤ tubeTime η b d x y) :
    (theta η b d x)⁻¹ * (γ * d ^ 2 / 256) ≤
      killedAdjoint (ball x (8 * d)) η b 0 ((tubeStart d x).indicator 1) x := by
  have hocc := occupation_le hK hA hd hb hb1 hγ hW
  have hS : MeasurableSet (tubeStart d x) := isOpen_ball.measurableSet
  have hSb : Bornology.IsBounded (tubeStart d x) := isBounded_ball
  obtain ⟨-, -, hfc, p, hp, he, -⟩ := hA (ball x (8 * d)) η 0 b isOpen_ball
    (Or.inr ⟨le_rfl, isBounded_ball⟩) hb hb1 _ (memLp_indicator hS hSb _)
  have hf0 : ∀ y, 0 ≤ killedAdjoint (ball x (8 * d)) η b 0 ((tubeStart d x).indicator 1) y :=
    killedAdjoint_nonneg _ (indicator_nonneg fun _ _ => zero_le_one)
  set f := killedAdjoint (ball x (8 * d)) η b 0 ((tubeStart d x).indicator 1) with hf
  have hsub : ball x (3 * d) ⊆ ball x (8 * d) := ball_subset_ball (by linarith)
  have hsol : IsAdjointSol η b (ball x (3 * d)) f p := by
    refine ⟨hfc.mono hsub, KilledB.isH1Loc_of_isH1 (hp.toIsH1.mono isOpen_ball hsub),
      fun φ hφ => ?_⟩
    have h := he φ (hφ.mono hsub)
    simp only [zero_mul, add_zero] at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [(hφ.mono hsub).gradient_eq_zero_of_notMem hy, inner_zero_right]] at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hφ.gradient_eq_zero_of_notMem hy, inner_zero_right], h]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)).trans
      (integral_zero _ _)
    by_cases hy : y ∈ ball x (3 * d)
    · simp [notMem_tubeStart hd hy]
    · simp [hφ.eq_zero_of_notMem hy]
  have hpos : 0 < γ * d ^ 2 / 256 := by positivity
  have hθ := hΘ.1 η d b x hη hd hb hb1
  rcases hH.2.2 η (ball x (3 * d)) b f p hη isOpen_ball (convex_ball _ _).isPreconnected hb hb1 hsol
    fun y _ => hf0 y with h | h
  · exfalso
    have : ⨍ y in ball x d, f y = 0 := by
      rw [setAverage_eq, setIntegral_eq_zero_of_forall_eq_zero fun y hy =>
        h y (ball_subset_ball (by linarith) hy), smul_zero]
    linarith
  · refine le_trans ?_ (hθ.2 f ⟨⟨p, hsol⟩, h⟩).2.2.1
    exact mul_le_mul_of_nonneg_left hocc (inv_nonneg.2 (zero_le_one.trans hθ.1))

/-- There are positive solutions in a disk. -/
theorem exists_posSols (hΘ : Density.Theta.Stmt) {η d : ℝ} {b : Plane → Plane} (x : Plane)
    (hη : 0 ≤ η) (hd : 0 < d) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    ∃ w, w ∈ posSols η b (ball x (3 * d)) := by
  by_contra! h
  have h1 := (hΘ.1 η d b x hη hd hb hb1).1
  have h2 : posSols η b (ball x (3 * d)) = ∅ := eq_empty_of_forall_notMem h
  have h3 : theta η b d x = 0 := by
    simp [theta, harnackRatio, h2]
  linarith

/-- §10.1: `𝖦*𝖦* 1_S(x) ≤ (C D²)² Θ_D(x)³` in the disk `B_D(x)`. -/
theorem twice_le (hM : Density.Moser.Stmt) (hA : Killed.Adjoint.Stmt) (hK : Killed.Kernel.Stmt)
    (hΘ : Density.Theta.Stmt) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (η D : ℝ) (b : Plane → Plane) (x : Plane) (S : Set Plane), 0 ≤ η → 0 < D →
      Measurable b → (∀ x, ‖b x‖ ≤ 1) → MeasurableSet S → Bornology.IsBounded S →
      killedAdjoint (ball x D) η b 0 (killedAdjoint (ball x D) η b 0 (S.indicator 1)) x ≤
        (C * D ^ 2) ^ 2 * theta η b D x ^ 3 := by
  obtain ⟨C, hC⟩ := hM
  refine ⟨max C 1, le_max_right _ _, fun η D b x S hη hD hb hb1 hS hSb => ?_⟩
  have hθ := hΘ.1 η D b x hη hD hb hb1
  have hθ0 : 0 < theta η b D x := zero_lt_one.trans_le hθ.1
  obtain ⟨w, hw⟩ := exists_posSols hΘ x hη hD hb hb1
  have hx3 : x ∈ ball x (3 * D) := mem_ball_self (by linarith)
  have hwx : 0 < w x := hw.2 x hx3
  have hf0 : ∀ y, 0 ≤ killedAdjoint (ball x D) η b 0 (S.indicator 1) y :=
    killedAdjoint_nonneg _ (indicator_nonneg fun _ _ => zero_le_one)
  obtain ⟨-, -, -, p, hp, -⟩ := hA (ball x D) η 0 b isOpen_ball
    (Or.inr ⟨le_rfl, isBounded_ball⟩) hb hb1 _ (memLp_indicator hS hSb _)
  set f := killedAdjoint (ball x D) η b 0 (S.indicator 1) with hf
  have hfin : IsFiniteMeasure (volume.restrict (ball x D)) :=
    ⟨by simpa using measure_ball_lt_top (μ := volume) (x := x) (r := D)⟩
  have hf4 : MemLp f 4 (volume.restrict (ball x D)) := by
    obtain ⟨C', hC'⟩ := hK (|η| * D)
    obtain ⟨-, -, -, h⟩ := hC' (ball x D) x D η 0 b isOpen_ball Subset.rfl hD le_rfl le_rfl hb hb1
    have h1 := (h _ (memLp_indicator hS hSb _) f (Or.inr rfl)).1
    set N := ENNReal.ofReal (C' * D) *
      eLpNorm (S.indicator (1 : Plane → ℝ)) 2 (volume.restrict (ball x D))
    have hN : N ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (memLp_indicator (q := 2) hS hSb (ball x D)).eLpNorm_ne_top
    refine MemLp.of_bound hp.memLp.aestronglyMeasurable N.toReal
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_iff_le_toReal hN).1 (h1 y)
  set A := max C 1 * D ^ 2 * theta η b D x with hAdef
  have hA0 : 0 < A := by positivity
  have hCA : C * D ^ 2 * theta η b D x ≤ A := by rw [hAdef]; gcongr; exact le_max_left _ _
  have hq : ∀ y ∈ ball x D, 0 ≤ w y / w x := fun y hy =>
    div_nonneg (hw.2 y (ball_subset_ball (by linarith) hy)).le hwx.le
  have hfw : ∀ y ∈ ball x D, f y ≤ A * (w y / w x) := fun y hy => by
    refine ((hC η D b x hη hD hb hb1).2 (S.indicator 1) (indicator_nonneg fun _ _ => zero_le_one)
      (memLp_indicator hS hSb _) w hw y hy).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (hq y hy)
    have h1 := average_indicator_le (x := x) hD hS
    have h0 : 0 ≤ (⨍ y in ball x D, S.indicator (1 : Plane → ℝ) y ^ 4) ^ (1 / 4 : ℝ) := by
      refine Real.rpow_nonneg ?_ _
      rw [setAverage_eq]
      exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (integral_nonneg fun y => pow_nonneg (indicator_nonneg (fun _ _ => zero_le_one) y) 4)
    calc _ ≤ A * (⨍ y in ball x D, S.indicator (1 : Plane → ℝ) y ^ 4) ^ (1 / 4 : ℝ) := by gcongr
      _ ≤ A * 1 := by gcongr
      _ = A := mul_one A
  have hfi : IntegrableOn (fun y => f y ^ 4) (ball x D) := by
    have h := hf4.integrable_norm_pow (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
  have h4 : ⨍ y in ball x D, f y ^ 4 ≤ (A * theta η b D x) ^ 4 := by
    calc ⨍ y in ball x D, f y ^ 4 ≤ ⨍ y in ball x D, A ^ 4 * (w y / w x) ^ 4 :=
          setAverage_mono hfi ((hθ.2 w hw).1.1.const_mul _) fun y hy => by
            rw [← mul_pow]; exact pow_le_pow_left₀ (hf0 y) (hfw y hy) 4
      _ = A ^ 4 * ⨍ y in ball x D, (w y / w x) ^ 4 := by
          rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]; ring
      _ ≤ A ^ 4 * theta η b D x ^ 4 := by gcongr; exact (hθ.2 w hw).1.2
      _ = _ := by ring
  have h40 : 0 ≤ ⨍ y in ball x D, f y ^ 4 := by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun y => by positivity)
  have h5 : (⨍ y in ball x D, f y ^ 4) ^ (1 / 4 : ℝ) ≤ A * theta η b D x := by
    calc _ ≤ ((A * theta η b D x) ^ 4) ^ (1 / 4 : ℝ) := by gcongr
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  calc _ ≤ C * D ^ 2 * theta η b D x * (⨍ y in ball x D, f y ^ 4) ^ (1 / 4 : ℝ) * (w x / w x) :=
        (hC η D b x hη hD hb hb1).2 f hf0 hf4 w hw x (mem_ball_self hD)
    _ ≤ A * (A * theta η b D x) * (w x / w x) := by gcongr
    _ = _ := by rw [div_self hwx.ne', hAdef]; ring

/-- §10.1, the arithmetic. -/
theorem point_arith {γ c C r d θ θ' Θ f g ρ : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hγ : 0 < γ) (hC : 1 ≤ C) (hc1 : c ≤ γ / 512) (hc2 : c ≤ γ / (512 * 4096 * C ^ 2))
    (hθ : 1 ≤ θ) (hθΘ : θ ≤ Θ) (hθ' : 0 ≤ θ') (hθ'Θ : θ' ≤ Θ) (hs : Θ ^ 4 ≤ c * (r / d) ^ 2)
    (h1 : θ⁻¹ * (γ * d ^ 2 / 256) ≤ f) (h2 : g ≤ (C * (8 * d) ^ 2) ^ 2 * θ' ^ 3)
    (h3 : f - (r ^ 2)⁻¹ * g ≤ r ^ 2 * ρ) : c * (d / r) ^ 2 * Θ⁻¹ ≤ ρ := by
  have hΘ : 0 < Θ := by linarith
  have h4 : Θ⁻¹ * (γ * d ^ 2 / 256) ≤ f := le_trans (by gcongr) h1
  have h5 : (r ^ 2)⁻¹ * g ≤ Θ⁻¹ * (γ * d ^ 2 / 512) := by
    have h6 : 4096 * C ^ 2 * Θ ^ 4 ≤ γ / 512 * (r / d) ^ 2 := by
      calc 4096 * C ^ 2 * Θ ^ 4 ≤ 4096 * C ^ 2 * (γ / (512 * 4096 * C ^ 2) * (r / d) ^ 2) := by
            gcongr; exact hs.trans (by gcongr)
        _ = _ := by field_simp
    calc (r ^ 2)⁻¹ * g ≤ (r ^ 2)⁻¹ * ((C * (8 * d) ^ 2) ^ 2 * Θ ^ 3) := by
          gcongr; exact h2.trans (by gcongr)
      _ = (r ^ 2)⁻¹ * d ^ 4 * Θ⁻¹ * (4096 * C ^ 2 * Θ ^ 4) := by field_simp; ring
      _ ≤ (r ^ 2)⁻¹ * d ^ 4 * Θ⁻¹ * (γ / 512 * (r / d) ^ 2) := by gcongr
      _ = _ := by field_simp
  have h7 : Θ⁻¹ * (γ * d ^ 2 / 512) ≤ r ^ 2 * ρ := by
    have : Θ⁻¹ * (γ * d ^ 2 / 256) = 2 * (Θ⁻¹ * (γ * d ^ 2 / 512)) := by ring
    linarith
  have h8 : (r ^ 2)⁻¹ * (Θ⁻¹ * (γ * d ^ 2 / 512)) ≤ ρ := by
    rw [inv_mul_le_iff₀ (by positivity)]; exact h7
  refine le_trans ?_ h8
  calc c * (d / r) ^ 2 * Θ⁻¹ ≤ γ / 512 * (d / r) ^ 2 * Θ⁻¹ := by gcongr
    _ = _ := by field_simp

end DensLower

open DensLower in
/-- Lemma 10.2 (i), §10.1, §10.1. -/
theorem Density.LowerPoint.proof : Density.LowerPoint.Stmt := by
  have hK := Killed.Kernel.proof
  have hA := Killed.Adjoint.proof
  have hΘ := Density.Theta.proof
  intro γ hγ
  obtain ⟨C, hC1, htw⟩ := twice_le Density.Moser.proof hA hK hΘ
  refine ⟨min (1 / 2) (min (γ / 512) (γ / (512 * 4096 * C ^ 2))), by positivity,
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro η r d Θ b x hη hr hd hb hb1 hW hΘd hs
  have hd8 : 0 < 8 * d := by linarith
  have hS : MeasurableSet (tubeStart d x) := isOpen_ball.measurableSet
  have hSb : Bornology.IsBounded (tubeStart d x) := isBounded_ball
  refine point_arith hr hd hγ hC1 ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (hΘ.1 η d b x hη.le hd hb hb1).1
    (hΘd ▸ le_max_left _ _)
    (zero_le_one.trans (hΘ.1 η (8 * d) b x hη.le hd8 hb hb1).1) (hΘd ▸ le_max_right _ _) hs
    (start_le hK hA hΘ Density.SmallHarnack.proof hη.le hd hb hb1 hγ hW)
    (htw η (8 * d) b x _ hη.le hd8 hb hb1 hS hSb)
    (compare Good.Comparison.proof hA Gauge.Density.proof hη hr hd8 hb hb1 hS hSb rfl rfl)

end PlanarDrift
