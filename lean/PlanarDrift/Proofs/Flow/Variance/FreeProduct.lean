module

public import PlanarDrift.Statements.Flow.Variance
public import PlanarDrift.Statements.Bg.YukawaSquare
public import PlanarDrift.Proofs.Flow.FreeSum.Sums
public import PlanarDrift.Proofs.Flow.Bonds.FreeConv
public import PlanarDrift.Proofs.Flow.Variance.FreeProductConv
import PlanarDrift.Proofs.Bg.Basic.L2
import PlanarDrift.Proofs.Flow.Diffusivity.Data
import PlanarDrift.Proofs.Flow.Diffusivity.Weights

/-! `Flow.FreeProduct.Stmt`, (7.38), §7.10, for the free bond `1 + γG`: the sum over
the cells is the integral over the plane of `(1+γG)u (1+γG)u'`, and the kernel of `G²` near the
origin is `K²/(4πσ)` by `Bg.YukawaSquare.Stmt`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.FreeProduct

open FreeSum FlowBonds

variable {σ K : ℝ}

/-! ### Sources and their translates -/

theorem norm_le_of_source {u : SourceSpace} {y : Plane} (h : u.fn y ≠ 0) : ‖y‖ ≤ 3 / 2 := by
  have h1 : y ∈ openSquare 0 2 := by
    by_contra h2
    exact h (source_outside u h2)
  have := norm_square_le h1
  rw [sub_zero] at this
  linarith

theorem memLp_shift (u : SourceSpace) (a : Plane) : MemLp (fun x => u.fn (x - a)) 2 volume :=
  (FreeSum.isLocalFun_source u).memLp.comp_measurePreserving (measurePreserving_sub_right volume a)

theorem eLpNorm_shift_le (u : SourceSpace) (a : Plane) :
    eLpNorm (fun x => u.fn (x - a)) 2 volume ≤ ENNReal.ofReal (3 * ‖u‖) :=
  (eLpNorm_comp_measurePreserving (FreeSum.isLocalFun_source u).memLp.aestronglyMeasurable
    (measurePreserving_sub_right volume a)).trans_le (eLpNorm_source_le u)

/-! ### The kernel -/

theorem gk_neg (z : Plane) : gk σ K (-z) = gk σ K z := by rw [gk, gk, Kernels.yukawa_neg]

theorem measurable_gk : Measurable (gk σ K) := (Res.measurable_yukawa _).const_mul _

theorem conv_shift (κ f : Plane → ℝ) (a x : Plane) :
    conv κ (fun y => f (y - a)) x = conv κ f (x - a) := by
  rw [conv, conv, ← integral_sub_right_eq_self (fun y => κ (x - a - y) * f y) a]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [sub_sub_sub_cancel_right]

/-- The term with one kernel is at most one logarithm (Young's inequality). -/
theorem exists_single : ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ K : ℝ) (a : Plane) (u u' : SourceSpace),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K →
      |∫ x, u.fn x * conv (gk σ K) (fun y => u'.fn (y - a)) x| ≤
        C * (1 + Real.log K) * (‖u‖ * ‖u'‖) := by
  obtain ⟨C₁, hC₁, hk⟩ := exists_kernel_le
  obtain ⟨c, hc, hy⟩ := exists_conv_le
  refine ⟨324 * c * C₁, by positivity, fun σ K a u u' hσ hK => ?_⟩
  have h0 := Real.log_nonneg hK
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hK0 : 0 < K := by linarith
  have hi : σ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hσ0 (by norm_num)]; linarith [hσ.1]
  set A := 2 * (C₁ * (1 + Real.log K)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hu := FreeSum.isLocalFun_source u
  have hu' := FreeSum.isLocalFun_source u'
  have hm : AEStronglyMeasurable (conv (gk σ K) fun y => u'.fn (y - a)) volume :=
    (integrable_conv (integrable_gk hσ0 hK0)
      (hu'.integrable.comp_sub_right a)).aestronglyMeasurable
  have h1 := hy ℝ (gk σ K) u'.fn (-a) 3 A A (by norm_num) hA0 hA0
    hu'.memLp.aestronglyMeasurable hu'.zero (fun z _ hz => by
      have h2 := (hk σ K z hσ hK hz).1
      have h3 : Real.exp (-(√(mass σ K) * ‖z‖ / 2)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
      have h4 : ‖yukawa (mass σ K) z‖ ≤ C₁ * (1 + Real.log K) * (1 + ‖z‖⁻¹) :=
        h2.trans (mul_le_of_le_one_right (by positivity) h3)
      rw [gk, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ σ⁻¹)]
      calc _ ≤ 2 * (C₁ * (1 + Real.log K) * (1 + ‖z‖⁻¹)) := by
            exact mul_le_mul hi h4 (norm_nonneg _) (by norm_num)
        _ = _ := by rw [hA]; ring) _ hm.restrict (.of_forall fun y => by
      rw [conv_shift, conv]
      refine integral_congr_ae (.of_forall fun y' => ?_)
      simp only [smul_eq_mul]
      rw [mul_comm, sub_eq_add_neg y a])
  have h5 := h1.trans (mul_le_mul_right (eLpNorm_source_le u') _)
  rw [← ENNReal.ofReal_mul (by positivity)] at h5
  have h6 : ∫ x, u.fn x * conv (gk σ K) (fun y => u'.fn (y - a)) x =
      ∫ x in openSquare 0 3, u.fn x * conv (gk σ K) (fun y => u'.fn (y - a)) x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hu.zero x hx, zero_mul]).symm
  rw [h6]
  refine (Basic.abs_integral_mul_le_of_le (by positivity) (by positivity)
    hu.memLp.aestronglyMeasurable.restrict hm.restrict
    ((eLpNorm_restrict_le _ _ _ _).trans (eLpNorm_source_le u)) h5).trans_eq ?_
  rw [hA]; ring

/-- The kernel of `G²` near the origin is `K²/(4πσ)`. -/
theorem exists_square (H : Bg.YukawaSquare.Stmt) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ K r : ℝ) (z : Plane),
    σ ∈ Icc (1 / 2 : ℝ) 2 → 1 ≤ K → 1 ≤ r → ‖z‖ ≤ r →
      |conv (gk σ K) (gk σ K) z - K ^ 2 / (4 * Real.pi * σ)| ≤ C * r ^ 2 * (1 + Real.log K) := by
  obtain ⟨C, hC⟩ := H
  refine ⟨12 * |C|, by positivity, fun σ K r z hσ hK hr hz => ?_⟩
  have h0 := Real.log_nonneg hK
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hK0 : 0 < K := by linarith
  have hi : σ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hσ0 (by norm_num)]; linarith [hσ.1]
  have hm := mass_pos hσ hK
  have h1 := (hC (mass σ K) z hm).2
  have e : conv (gk σ K) (gk σ K) z - K ^ 2 / (4 * Real.pi * σ) =
      σ⁻¹ ^ 2 * ((∫ y, yukawa (mass σ K) (z - y) * yukawa (mass σ K) y) -
        (4 * Real.pi * mass σ K)⁻¹) := by
    rw [mul_sub]
    congr 1
    · rw [conv, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [gk, mass]; ring
    · rw [mass]; field_simp
  have h2 : ‖z‖ ^ 2 * (1 + Real.posLog (√(mass σ K) * ‖z‖)⁻¹) ≤ 3 * r ^ 2 * (1 + Real.log K) := by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have h3 := posLog_le hσ hK hz'
    have h4 : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
    have h5 : ‖z‖ ≤ r ^ 2 := hz.trans (le_self_pow₀ hr two_ne_zero)
    calc _ ≤ ‖z‖ ^ 2 * (1 + (1 + Real.log K + ‖z‖⁻¹)) := by gcongr
      _ = ‖z‖ ^ 2 * (2 + Real.log K) + ‖z‖ := by field_simp; ring
      _ ≤ r ^ 2 * (2 + Real.log K) + r ^ 2 := by gcongr
      _ ≤ _ := by linarith only [mul_nonneg (sq_nonneg r) h0]
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ 2 ^ 2 * (|C| * (3 * r ^ 2 * (1 + Real.log K))) := by
        gcongr
        refine h1.trans ?_
        rw [mul_assoc]
        exact mul_le_mul (le_abs_self C) h2
          (mul_nonneg (sq_nonneg _) (by linarith [Real.posLog_nonneg (x := (√(mass σ K) * ‖z‖)⁻¹)]))
          (abs_nonneg C)
    _ = _ := by ring

/-- A form with a kernel which is almost constant. -/
theorem abs_form_sub_le {κ : Plane → ℝ} (hκ : Integrable κ) {a : Plane} {M B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z, ‖z‖ ≤ 3 + ‖a‖ → |κ z - M| ≤ B) (u u' : SourceSpace) :
    |(∫ x, conv κ u.fn x * u'.fn (x - a)) - M * (u.integral * u'.integral)| ≤
      B * 81 * (‖u‖ * ‖u'‖) := by
  have hu := (FreeSum.isLocalFun_source u).integrable
  have hv : Integrable fun x => u'.fn (x - a) :=
    (FreeSum.isLocalFun_source u').integrable.comp_sub_right a
  have hI : ∫ x, u'.fn (x - a) = u'.integral := integral_sub_right_eq_self _ a
  have hA : ∫ x, |u'.fn (x - a)| ≤ 9 * ‖u'‖ :=
    (integral_sub_right_eq_self (fun x => |u'.fn x|) a).trans_le (integral_abs_source_le u')
  have h1 : ∀ᵐ x, ‖(conv κ u.fn x - M * u.integral) * u'.fn (x - a)‖ ≤
      B * (9 * ‖u‖) * |u'.fn (x - a)| := by
    filter_upwards [ae_integrable_conv hκ hu] with x hx
    rw [norm_mul]
    by_cases h0 : u'.fn (x - a) = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h2 := norm_le_of_source h0
    have h3 : ‖x‖ ≤ 3 / 2 + ‖a‖ := by linarith [norm_sub_norm_le x a]
    rw [conv, SourceSpace.integral, ← integral_const_mul,
      ← integral_sub hx (hu.const_mul M)]
    refine (norm_integral_le_of_norm_le (hu.abs.const_mul B) (.of_forall fun y => ?_)).trans ?_
    · rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases h4 : u.fn y = 0
      · simp [h4]
      · refine mul_le_mul_of_nonneg_right (h _ ?_) (abs_nonneg _)
        linarith [norm_sub_le x y, norm_le_of_source h4]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_abs_source_le u) hB
  have hm : AEStronglyMeasurable (fun x => (conv κ u.fn x - M * u.integral) * u'.fn (x - a))
      volume := ((integrable_conv hκ hu).aestronglyMeasurable.sub aestronglyMeasurable_const).mul
    hv.aestronglyMeasurable
  have hi := (hv.abs.const_mul (B * (9 * ‖u‖))).mono' hm h1
  have e : ∫ x, conv κ u.fn x * u'.fn (x - a) =
      (∫ x, (conv κ u.fn x - M * u.integral) * u'.fn (x - a)) +
        M * (u.integral * u'.integral) := by
    rw [← hI, ← mul_assoc, ← integral_const_mul, ← integral_add hi (hv.const_mul _)]
    exact integral_congr_ae (.of_forall fun x => by simp only; ring)
  rw [e, add_sub_cancel_right]
  refine (norm_integral_le_of_norm_le (hv.abs.const_mul (B * (9 * ‖u‖))) h1).trans ?_
  rw [integral_const_mul]
  calc _ ≤ B * (9 * ‖u‖) * (9 * ‖u'‖) := by gcongr
    _ = _ := by ring

/-! ### The sum over the cells -/

/-- The form of the free bond as an integral over the plane. -/
theorem bondProduct_eq {ℓ : ℕ} {R : (Fin 2 → ℤ) → SourceSpace →L[ℝ] LocalSpace ℓ} (hσ : 0 < σ)
    (hK : 0 < K) (hℓ : 3 ≤ ℓ) (hR : IsFreeBond σ K ℓ R) (x : Fin 2 → ℤ) (u u' : SourceSpace) :
    bondProduct R R x u u' =
      (∫ y, u.fn y * u'.fn (y - latticePoint x)) + 2 * (1 - (K ^ 2)⁻¹) *
        (∫ y, u.fn y * conv (gk σ K) (fun y => u'.fn (y - latticePoint x)) y) +
        (1 - (K ^ 2)⁻¹) ^ 2 *
          ∫ y, conv (conv (gk σ K) (gk σ K)) u.fn y * u'.fn (y - latticePoint x) := by
  have hu := FreeSum.isLocalFun_source u
  have hv : Integrable fun y => u'.fn (y - latticePoint x) :=
    (FreeSum.isLocalFun_source u').integrable.comp_sub_right _
  obtain ⟨h1, h2⟩ := integral_product measurable_gk (integrable_gk hσ hK) gk_neg hu.integrable
    hu.memLp hv (memLp_shift u' (latticePoint x)) (1 - (K ^ 2)⁻¹)
  rw [← h2, ← (hasSum_cells h1).tsum_eq, bondProduct]
  refine tsum_congr fun k => setIntegral_congr_ae (measurableSet_square 0 1) ?_
  filter_upwards [bond_fn hR u, bond_fn hR u'] with y h3 h4 hy
  have hy' := square_one_subset hℓ hy
  rw [h3 hy' k, h4 hy' (k - x), full, full, conv_shift, FlowSeries.latticePoint_sub,
    add_sub_assoc]

end PlanarDrift.FreeProduct

namespace PlanarDrift

open FreeSum FlowBonds FreeProduct in
/-- (7.38), §7.10, for the free bond. -/
theorem Flow.FreeProduct.proof_of (H : Bg.YukawaSquare.Stmt) : Flow.FreeProduct.Stmt := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_single
  obtain ⟨C₂, hC₂, h2⟩ := exists_square H
  obtain ⟨C, -, hC⟩ := exists_nat_power (90 + 2 * C₁ + 2025 * C₂) 2
  refine ⟨C, fun σ K ℓ R hσ hK hℓ hR x u u' hx => ?_⟩
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hK0 : 0 < K := by linarith
  have h0 := Real.log_nonneg hK
  have hℓ' : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ2 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  set a := latticePoint x with ha
  have hna : ‖a‖ ≤ 2 * ℓ := (FlowDiff.norm_lattice_le x).trans (by linarith)
  set g := (K ^ 2)⁻¹ with hg
  have hg0 : 0 ≤ g := by positivity
  have hg1 : g ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
  set N := ‖u‖ * ‖u'‖ with hN
  have hN0 : 0 ≤ N := by positivity
  set Λ := 1 + Real.log K with hΛ
  have hΛ1 : 1 ≤ Λ := by linarith
  set M := K ^ 2 / (4 * Real.pi * σ) with hM
  set I := u.integral * u'.integral with hI
  have hIN : |I| ≤ 81 * N := by
    rw [hI, abs_mul]
    calc _ ≤ 9 * ‖u‖ * (9 * ‖u'‖) := by
          gcongr
          · exact FlowDiff.abs_integral_le u
          · exact FlowDiff.abs_integral_le u'
      _ = _ := by rw [hN]; ring
  have hgM : 0 ≤ g * M ∧ g * M ≤ 1 / 2 := by
    refine ⟨by positivity, ?_⟩
    have e : g * M = 1 / (4 * Real.pi * σ) := by rw [hg, hM]; field_simp
    rw [e]
    have h3 := mul_le_mul Real.two_le_pi hσ.1 (by norm_num) Real.pi_pos.le
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
  have e1 := h1 σ K a u u' hσ hK
  have e2 := abs_form_sub_le
    (integrable_conv (integrable_gk hσ0 hK0) (integrable_gk hσ0 hK0)) (a := a) (M := M)
    (B := C₂ * (5 * ℓ) ^ 2 * Λ) (by positivity)
    (fun z hz => h2 σ K (5 * ℓ) z hσ hK (by linarith) (by linarith)) u u'
  have e3 : |∫ y, u.fn y * u'.fn (y - a)| ≤ 9 * N :=
    (Basic.abs_integral_mul_le_of_le (by positivity) (by positivity)
      (FreeSum.isLocalFun_source u).memLp.aestronglyMeasurable
      (memLp_shift u' a).aestronglyMeasurable (eLpNorm_source_le u)
      (eLpNorm_shift_le u' a)).trans_eq (by rw [hN]; ring)
  rw [bondProduct_eq hσ0 hK0 hℓ hR x u u']
  set X := ∫ y, u.fn y * u'.fn (y - a)
  set Y := ∫ y, u.fn y * conv (gk σ K) (fun y => u'.fn (y - a)) y
  set Z := ∫ y, conv (conv (gk σ K) (gk σ K)) u.fn y * u'.fn (y - a)
  have f1 : X + 2 * (1 - g) * Y + (1 - g) ^ 2 * Z - M * I =
      X + 2 * (1 - g) * Y + (1 - g) ^ 2 * (Z - M * I) - (2 - g) * (g * M) * I := by ring
  have f2 : |2 * (1 - g) * Y| ≤ 2 * (C₁ * Λ * N) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (1 - g))]
    exact mul_le_mul (by linarith) e1 (abs_nonneg _) (by norm_num)
  have f3 : |(1 - g) ^ 2 * (Z - M * I)| ≤ C₂ * (5 * ℓ) ^ 2 * Λ * 81 * N := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by linarith) (by linarith))).trans e2
  have f4 : |(2 - g) * (g * M) * I| ≤ 81 * N := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) hgM.1)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hIN
    exact (mul_le_mul (by linarith only [hg0] : 2 - g ≤ 2) hgM.2 hgM.1 zero_le_two).trans_eq
      (by norm_num)
  have f5 := hC C le_rfl ℓ (by omega)
  have hP : 1 ≤ (ℓ : ℝ) ^ 2 * Λ := one_le_mul_of_one_le_of_one_le hℓ2 hΛ1
  have hP' : Λ ≤ (ℓ : ℝ) ^ 2 * Λ := le_mul_of_one_le_left (by linarith) hℓ2
  rw [f1]
  calc _ ≤ |X| + |2 * (1 - g) * Y| + |(1 - g) ^ 2 * (Z - M * I)| + |(2 - g) * (g * M) * I| :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_three _ _ _)
    _ ≤ 9 * N + 2 * (C₁ * Λ * N) + C₂ * (5 * ℓ) ^ 2 * Λ * 81 * N + 81 * N := by gcongr
    _ = (90 * 1 + 2 * C₁ * Λ + 2025 * C₂ * ((ℓ : ℝ) ^ 2 * Λ)) * N := by ring
    _ ≤ (90 * ((ℓ : ℝ) ^ 2 * Λ) + 2 * C₁ * ((ℓ : ℝ) ^ 2 * Λ) +
          2025 * C₂ * ((ℓ : ℝ) ^ 2 * Λ)) * N := by gcongr
    _ = (90 + 2 * C₁ + 2025 * C₂) * (ℓ : ℝ) ^ 2 * Λ * N := by ring
    _ ≤ _ := by gcongr

end PlanarDrift
