module

public import PlanarDrift.Proofs.Excess.FluxDefect.Basic
public import PlanarDrift.Proofs.Good.AssemblyFlatness

/-! Section 8, for Proposition 8.8 (ii), (iii), §8.3: the bound of Proposition 4.6 in `L²` and
Proposition 6.7 bound the difference to the limit at almost every point of a smaller set. The
equation
has no term of order zero, so Proposition 6.7 applies to `u - c` for a constant `c`; the right side
`mρ` is the divergence of `m((x - y₀)/2 + r²𝐞)`, since `ρ = 1 + r²∇·𝐞`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- `∇·((x - y₀)/2) = 1`, tested. -/
theorem integral_half_sub_inner {U : Set Plane} (hU : IsOpen U) {z : Plane} {l : ℝ}
    (hUl : U ⊆ openSquare z l) (y₀ : Plane) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∫ x in U, ⟪(1 / 2 : ℝ) • (x - y₀), ∇ φ x⟫ = -∫ x in U, φ x := by
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa using ((Spaces.isBounded_openSquare z l).subset hUl).measure_lt_top⟩
  have h1 : ∀ i : Fin 2, IsH1 U (fun x => x i - y₀ i) fun _ => EuclideanSpace.single i 1 := by
    intro i
    have h2 := (IsH1.mono hU hUl (FluxDefect.isH1_affine z l (EuclideanSpace.single i 1))).sub
      (IsH1.const (y₀ i))
    rw [sub_zero] at h2
    refine h2.congr_ae (ae_of_all _ fun x => ?_) Filter.EventuallyEq.rfl
    simp [EuclideanSpace.inner_single_left]
  have h2 : ∀ i : Fin 2, ∫ x in U, (x i - y₀ i) * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      -∫ x in U, φ x := fun i => by simpa using (h1 i).weakGrad φ hφ i
  have hi : ∀ i : Fin 2, Integrable
      (fun x => (x i - y₀ i) * fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict U) :=
    fun i => (h1 i).memLp.integrable_mul (hφ.memLp_fderiv_apply _ 2 _)
  have e1 : ∀ x, ⟪(1 / 2 : ℝ) • (x - y₀), ∇ φ x⟫ =
      1 / 2 * ((x 0 - y₀ 0) * fderiv ℝ φ x (EuclideanSpace.single 0 1) +
        (x 1 - y₀ 1) * fderiv ℝ φ x (EuclideanSpace.single 1 1)) := fun x => by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Spaces.gradient_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  simp only [e1]
  rw [integral_const_mul, integral_add (hi 0) (hi 1), h2, h2]
  ring

/-- The Hölder norm from bounds at the points. -/
theorem holderNorm_le_of_bounds {z : Plane} {l A B : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : Plane → Plane} (h1 : ∀ x ∈ openSquare z l, ‖f x‖ ≤ A)
    (h2 : ∀ x ∈ openSquare z l, ∀ y ∈ openSquare z l,
      ‖f x - f y‖ ≤ B * (‖x - y‖ / l) ^ (1 / 8 : ℝ)) :
    holderNorm (1 / 8) z l f ≤ ENNReal.ofReal (A + B) := by
  have hl8 : 0 < l ^ (1 / 8 : ℝ) := by positivity
  rw [holderNorm, ENNReal.ofReal_add hA hB]
  refine add_le_add (iSup₂_le fun x hx => ?_) ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h1 x hx)
  · calc _ ≤ ENNReal.ofReal (l ^ (1 / 8 : ℝ)) * ENNReal.ofReal (B / l ^ (1 / 8 : ℝ)) := by
          gcongr
          refine iSup₂_le fun x hx => iSup₂_le fun y hy => ENNReal.div_le_of_le_mul ?_
          rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
            (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((h2 x hx y hy).trans (le_of_eq ?_))
          rw [Real.div_rpow (norm_nonneg _) hl.le]
          ring
      _ = _ := by
          rw [← ENNReal.ofReal_mul hl8.le]
          congr 1
          field_simp

/-- A bound of the essential supremum holds almost everywhere. -/
theorem ae_le_of_avgNorm_top {z : Plane} {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M) {f : Plane → ℝ}
    (h : avgNorm ∞ z l f ≤ ENNReal.ofReal M) :
    ∀ᵐ x ∂volume.restrict (openSquare z l), |f x| ≤ M := by
  have hac : volume.restrict (openSquare z l) ≪ squareMeasure z l :=
    Measure.absolutelyContinuous_of_le_smul (c := volume (openSquare z l)) (by
      rw [squareMeasure, smul_smul, ENNReal.mul_inv_cancel (Spaces.volume_openSquare_ne_zero _ hl)
        (Spaces.volume_openSquare_ne_top z l), one_smul])
  refine hac.ae_le ?_
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := squareMeasure z l)] with x hx
  have := hx.trans (eLpNormEssSup_le_eLpNorm_top.trans h)
  rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM] at this

/-- `t ≤ 2 t^{1/8}` for `0 ≤ t ≤ 2`. -/
theorem le_two_mul_rpow {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : t ≤ 2 * t ^ (1 / 8 : ℝ) := by
  rcases le_total t 1 with h | h
  · have h1 := Real.rpow_le_rpow_of_exponent_ge' h0 h (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h1
    linarith [Real.rpow_nonneg h0 (1 / 8)]
  · linarith [Real.one_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 8)]

/-- The estimate in a small square with centre `y₀`, in a gauged square of side one. -/
theorem exit_point (hI : TK.Interior.Stmt) (hT : TK.Product.Stmt) (hF : TK.FunToPos.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane)
      (σ r δ : ℝ), IsGaugedSquare η b ρ k e σ r δ 0 1 → ∀ (y₀ : Plane) (κ : ℝ), 0 < κ →
      3 * κ ≤ 1 → δ ≤ 3 * κ → openSquare y₀ (3 * κ) ⊆ openSquare 0 1 →
      ∀ (m c M : ℝ) (u : Plane → ℝ) (p : Plane → Plane), |m| ≤ 1 → 0 ≤ M →
        IsH1 (openSquare y₀ (3 * κ)) u p →
        IsGaugedSol (openSquare y₀ (3 * κ)) ρ k e 0 (fun x => ρ x * m) p →
        avgNorm 2 y₀ (3 * κ) (fun x => u x - c) ≤ ENNReal.ofReal M →
        ∀ᵐ x ∂volume.restrict (openSquare y₀ κ), |u x - c| ≤ C * (M + κ + δ) := by
  obtain ⟨CT, hCT, hT⟩ := posNorm_le_of_holderNorm hT hF
  obtain ⟨CI, hCI, hI⟩ := hI 1
  refine ⟨CI * (1 + 5 * CT), by positivity, ?_⟩
  intro η b ρ k e σ r δ hg y₀ κ hκ hκ1 hδκ hsub m c M u p hm hM hu hs huM
  have hδ0 := hg.delta_pos
  have h3o := Spaces.isOpen_openSquare y₀ (3 * κ)
  have hgl := hg.gauge.mono h3o hsub
  have hfin : IsFiniteMeasure (volume.restrict (openSquare y₀ (3 * κ))) :=
    ⟨by simpa using (Spaces.isBounded_openSquare y₀ (3 * κ)).measure_lt_top⟩
  have hex : excess y₀ (3 * κ) ρ k σ ≤ ENNReal.ofReal 1 := by
    refine (hg.excess y₀ (3 * κ) (by positivity) hsub).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 1 ≤ 1 / (3 * κ) := by rwa [le_div_iff₀ (by positivity), one_mul]
    calc δ * (1 / (3 * κ)) ^ (1 / 96 : ℝ) ≤ 3 * κ * (1 / (3 * κ)) := by
          gcongr
          exact rpow_div_le h1 le_rfl
      _ = 1 := by field_simp
  -- the residual
  have hr1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have he0 : holderNorm (1 / 8) 0 1 e ≤ ENNReal.ofReal (δ / (1 + r ^ 2)) := by
    have h1 := hg.residual
    simp only [div_one, mul_one] at h1
    rw [ENNReal.ofReal_div_of_pos hr1, ENNReal.le_div_iff_mul_le
      (Or.inl (by simpa using hr1)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h1
  have hrδ : r ^ 2 * (δ / (1 + r ^ 2)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ hr1]
    nlinarith
  obtain ⟨b1, b2⟩ := Norms.holderNorm_bounds one_pos (by positivity) he0
  have he : ENNReal.ofReal κ * holderNorm (1 / 8) y₀ (3 * κ) e ≤ ENNReal.ofReal 1 := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith : κ ≤ 1))
      ((holderNorm_mono (by norm_num) (by positivity) hκ1 hsub e).trans
        hg.residual_unit.1)).trans ?_
    rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the field `g`
  set g : Plane → Plane := fun x => m • ((1 / 2 : ℝ) • (x - y₀) + r ^ 2 • e x) with hgdef
  have hgH : holderNorm (1 / 8) y₀ (3 * κ) g ≤ ENNReal.ofReal ((3 * κ / 2 + δ) + (3 * κ + δ)) := by
    refine holderNorm_le_of_bounds (by positivity) (by positivity) (by positivity)
      (fun x hx => ?_) fun x hx y hy => ?_
    · have h1 : ‖x - y₀‖ ≤ 3 * κ := by
        refine (norm_le_abs_add _).trans ?_
        have h6 := hx 0
        have h7 := hx 1
        simp only [PiLp.sub_apply]
        linarith
      have h2 : r ^ 2 * ‖e x‖ ≤ δ := (mul_le_mul_of_nonneg_left (b1 x (hsub hx))
        (sq_nonneg r)).trans hrδ
      rw [hgdef]
      simp only [norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) hm).trans ((norm_add_le _ _).trans ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.norm_of_nonneg (sq_nonneg r)]
      linarith
    · have h1 : ‖x - y‖ ≤ 6 * κ := by
        refine (norm_le_abs_add _).trans ?_
        have h6 := abs_sub_le (x 0) (y₀ 0) (y 0)
        have h7 := abs_sub_le (x 1) (y₀ 1) (y 1)
        have h8 := hx 0
        have h9 := hx 1
        have h10 := hy 0
        have h11 := hy 1
        rw [abs_sub_comm] at h10 h11
        simp only [PiLp.sub_apply]
        linarith
      set t := ‖x - y‖ / (3 * κ) with ht
      have ht0 : 0 ≤ t := by positivity
      have ht2 : t ≤ 2 := by
        rw [ht, div_le_iff₀ (by positivity)]
        linarith
      have h2 : ‖x - y‖ = 3 * κ * t := by
        rw [ht]
        field_simp
      have h3 : r ^ 2 * ‖e x - e y‖ ≤ δ * t ^ (1 / 8 : ℝ) := by
        have h4 := b2 x (hsub hx) y (hsub hy)
        have h5 : (‖x - y‖ / 1) ^ (1 / 8 : ℝ) ≤ t ^ (1 / 8 : ℝ) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          rw [div_one, ht, le_div_iff₀ (by positivity)]
          exact mul_le_of_le_one_right (norm_nonneg _) hκ1
        calc r ^ 2 * ‖e x - e y‖ ≤ r ^ 2 * (δ / (1 + r ^ 2) * t ^ (1 / 8 : ℝ)) := by
              gcongr
              exact h4.trans (by gcongr)
          _ = r ^ 2 * (δ / (1 + r ^ 2)) * t ^ (1 / 8 : ℝ) := by ring
          _ ≤ _ := by gcongr
      have h4 : g x - g y = m • ((1 / 2 : ℝ) • (x - y) + r ^ 2 • (e x - e y)) := by
        simp only [hgdef]
        module
      rw [h4, norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) hm).trans ((norm_add_le _ _).trans ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.norm_of_nonneg (sq_nonneg r), h2]
      have h5 := mul_le_mul_of_nonneg_left (le_two_mul_rpow ht0 ht2) (by positivity : 0 ≤ 3 * κ / 2)
      linarith
  have hgP := hT g _ y₀ (3 * κ) (by positivity) (by positivity) hgH
  -- the equation
  have hsol : IsPerturbedSol (openSquare y₀ (3 * κ)) ρ k e 0 (-1) 0 g (fun x => u x - c) p := by
    intro φ hφ
    have h1 := hs φ hφ
    have hem : MemLp e 2 (volume.restrict (openSquare y₀ (3 * κ))) :=
      (hg.memLp_residual.mono_measure (Measure.restrict_mono hsub le_rfl)).mono_exponent (by simp)
    have h2 := hgl.integral_density_sub_one h3o (IsH1.const 1) hφ
    simp only [mul_one, Pi.zero_apply, inner_zero_right, mul_zero, zero_add, one_mul] at h2
    have h3 := integral_half_sub_inner h3o subset_rfl y₀ hφ
    have m1 : MemLp (fun x => (1 / 2 : ℝ) • (x - y₀)) 2
        (volume.restrict (openSquare y₀ (3 * κ))) := by
      obtain ⟨R, hR⟩ := (Spaces.isBounded_openSquare y₀ (3 * κ)).exists_norm_le
      refine MemLp.of_bound (by fun_prop) (1 / 2 * (R + ‖y₀‖))
        ((ae_restrict_mem h3o.measurableSet).mono fun x hx => ?_)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      gcongr
      exact (norm_sub_le _ _).trans (by gcongr; exact hR x hx)
    have i1 := integrable_inner_test m1 hφ
    have i2 := integrable_inner_test hem hφ
    have m2 : MemLp ρ 2 (volume.restrict (openSquare y₀ (3 * κ))) := by
      simpa using hgl.isCoeff.memLp_mul (memLp_const (1 : ℝ))
    have i3 := integrable_mul_test m2 hφ
    have i4 : Integrable φ (volume.restrict (openSquare y₀ (3 * κ))) :=
      (hφ.memLp 1 _).integrable le_rfl
    have m3 : MemLp (fun x => ⟪e x, p x⟫) 2 (volume.restrict (openSquare y₀ (3 * κ))) := by
      refine hu.gradMemLp.of_le_mul (c := δ) (hem.aestronglyMeasurable.inner
        hu.gradMemLp.aestronglyMeasurable) ((ae_restrict_mem h3o.measurableSet).mono fun x hx => ?_)
      refine (norm_inner_le_norm _ _).trans ?_
      gcongr
      exact (b1 x (hsub hx)).trans (div_le_self hδ0.le (by nlinarith [sq_nonneg r]))
    have i5 := integrable_mul_test m3 hφ
    have h4 : ∫ x in openSquare y₀ (3 * κ), ρ x * φ x =
        -∫ x in openSquare y₀ (3 * κ), ⟪(1 / 2 : ℝ) • (x - y₀) + r ^ 2 • e x, ∇ φ x⟫ := by
      have h5 : ∫ x in openSquare y₀ (3 * κ), (ρ x - 1) * φ x =
          (∫ x in openSquare y₀ (3 * κ), ρ x * φ x) - ∫ x in openSquare y₀ (3 * κ), φ x := by
        rw [← integral_sub i3 i4]
        simp only [sub_mul, one_mul]
      simp only [inner_add_left, real_inner_smul_left (e _)]
      rw [integral_add i1 (i2.const_mul _), integral_const_mul, h3]
      linarith
    have i6 : Integrable (fun x => ⟪g x, ∇ φ x⟫) (volume.restrict (openSquare y₀ (3 * κ))) := by
      have h5 := (i1.add (i2.const_mul (r ^ 2))).const_mul m
      refine h5.congr (ae_of_all _ fun x => ?_)
      simp only [hgdef, Pi.add_apply, real_inner_smul_left, inner_add_left]
    rw [h1]
    have e1 : ∫ x in openSquare y₀ (3 * κ), ((ρ x * m - ⟪e x, p x⟫) * φ x -
        ⟪(0 : Plane → Plane) x, ∇ φ x⟫) = m * (∫ x in openSquare y₀ (3 * κ), ρ x * φ x) -
          ∫ x in openSquare y₀ (3 * κ), ⟪e x, p x⟫ * φ x := by
      rw [← integral_const_mul, ← integral_sub (i3.const_mul m) i5]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Pi.zero_apply, inner_zero_left]
      ring
    have e2 : ∫ x in openSquare y₀ (3 * κ), ((-1 * ⟪e x, p x⟫ + 0 * (u x - c)) * φ x -
        ⟪(0 * (u x - c)) • e x + g x, ∇ φ x⟫) =
          -(∫ x in openSquare y₀ (3 * κ), ⟪e x, p x⟫ * φ x) -
            ∫ x in openSquare y₀ (3 * κ), ⟪g x, ∇ φ x⟫ := by
      have i7 : Integrable (fun x => -(⟪e x, p x⟫ * φ x))
          (volume.restrict (openSquare y₀ (3 * κ))) := i5.neg
      rw [← integral_neg, ← integral_sub i7 i6]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [zero_mul, zero_smul, zero_add]
      ring
    have e3 : ∫ x in openSquare y₀ (3 * κ), ⟪g x, ∇ φ x⟫ =
        m * ∫ x in openSquare y₀ (3 * κ), ⟪(1 / 2 : ℝ) • (x - y₀) + r ^ 2 • e x, ∇ φ x⟫ := by
      rw [← integral_const_mul]
      simp only [hgdef, real_inner_smul_left]
    rw [e1, e2, e3, h4]
    ring
  have hMg : avgNorm 2 y₀ (3 * κ) (fun x => u x - c) +
      ENNReal.ofReal κ * posNorm (1 / 10) y₀ (3 * κ) g ≤ ENNReal.ofReal (M + 5 * CT * (κ + δ)) := by
    rw [ENNReal.ofReal_add hM (by positivity)]
    refine add_le_add huM ((mul_le_mul_right hgP _).trans ?_)
    rw [← ENNReal.ofReal_mul hκ.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc κ * (CT * (3 * κ / 2 + δ + (3 * κ + δ))) ≤ 1 * (CT * (5 * (κ + δ))) := by
          gcongr <;> linarith
      _ = _ := by ring
  have hf := (hu.sub (IsH1.const c))
  rw [sub_zero] at hf
  obtain ⟨r1, -⟩ := hI y₀ κ σ 1 ρ k e hκ hgl.isCoeff hg.sigma_mem zero_le_one le_rfl hex he
    0 (-1) 0 (by norm_num) (by norm_num) (by simp) g (fun x => u x - c) p _ (by positivity)
    (fun z l hz => IsH1.mono (Spaces.isOpen_openSquare z l) (subset_closure.trans hz) hf) hsol hMg
  have h2 := ae_le_of_avgNorm_top (by positivity) (by positivity)
    ((le_self_add.trans le_self_add).trans r1)
  filter_upwards [ae_mono (Measure.restrict_mono (openSquare_mono y₀ (by linarith : κ ≤ 2 * κ))
    le_rfl) h2] with x hx
  refine hx.trans ?_
  have : 0 ≤ CI * (5 * CT * M) := by positivity
  have : 0 ≤ CI * (κ + δ) := by positivity
  nlinarith

end PlanarDrift
