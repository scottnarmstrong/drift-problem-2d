module

public import PlanarDrift.Proofs.Residual.Tests.HeatSlices
public import PlanarDrift.Proofs.Residual.Tests.RowField
import PlanarDrift.Proofs.Model.Gauge.Weights

/-! `Residual.Slices`, `u.CU.slices`, §11.1. The row `l` of the kernel of `𝓑⁻¹` is
`S e_l + ∇∂_l W` with `S = ∫₀^∞ e^{-t} heat t dt` and `W = ∫₀^∞ (e^{-t/σ} - e^{-t}) heat t dt`; the
slices are the parts `4⁻ʲ < t ≤ 4¹⁻ʲ`. The field with the times `t > ε` solves the adjoint equation
with the right side `e^{-ε} heat ε e_l + σ (e^{-ε/σ} - e^{-ε}) ∇∂_l heat ε`, which is an
approximation of the identity. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.ResidualTests

open Kernels

/-! ### The approximation of the identity -/

theorem integral_pd_eq_zero {c : ℝ} (hc : 0 < c) {f : Plane → ℝ}
    (hf : UDecay c fun _ : Unit => f) (i : Fin 2) : ∫ x, pd i f x = 0 := by
  have hi {g : Plane → ℝ} (hg : UDecay c fun _ : Unit => g) : Integrable g := by
    obtain ⟨M, -, hM⟩ := hg.abs_le
    exact ((GaugeLemmas.integrable_exp hc).const_mul M).mono'
      (hg.contDiff ()).continuous.aestronglyMeasurable (.of_forall fun x => hM () x)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := fun _ => (1 : ℝ)) (g := f) (v := EuclideanSpace.single i 1) (by simp)
    (by simp only [one_mul]; exact hi (hf.pd i)) (by simpa using hi hf)
    (fun x _ => differentiableAt_const _)
    (fun x _ => (hf.contDiff ()).differentiable (by simp) x)
  simpa [pd] using this

theorem uDecay_heat_zero {ε : ℝ} (hε : 0 < ε) : UDecay (3 / 10) fun _ : Unit => heat ε := by
  simpa using uDecay_heat hε 0

theorem pd_pd_heat {s : ℝ} (hs : 0 < s) (i l : Fin 2) (z : Plane) :
    pd i (pd l (heat (s ^ 2))) (s • z) = (s ^ 2 * s ^ 2)⁻¹ * pd i (pd l (heat 1)) z := by
  have e : heat 1 = fun z => s ^ 2 * heat (s ^ 2) (s • z) := by
    funext z
    rw [heat_smul hs.ne', div_self (by positivity), mul_inv_cancel_left₀ (by positivity)]
  have c := contDiff_heat (s ^ 2)
  have c1 : ContDiff ℝ (⊤ : ℕ∞) fun z => heat (s ^ 2) (s • z) := c.comp (contDiff_const_smul s)
  have c2 : ContDiff ℝ (⊤ : ℕ∞) fun z => pd l (heat (s ^ 2)) (s • z) :=
    (contDiff_pd c l).comp (contDiff_const_smul s)
  have e2 : pd i (pd l (heat 1)) z = s ^ 2 * (s * (s * pd i (pd l (heat (s ^ 2))) (s • z))) := by
    rw [e, funext (pd_const_mul c1 _ l), pd_const_mul (contDiff_pd c1 l),
      funext (pd_smul (heat (s ^ 2)) l s), pd_const_mul c2, pd_smul]
  rw [e2]
  field_simp

/-- `ε ∇² heat ε` tends to zero in the sense of measures. -/
theorem tendsto_second {u : Plane → ℝ} (hu : Continuous u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (x : Plane) (i l : Fin 2) :
    Tendsto (fun s : ℝ => s ^ 2 * ∫ y, u y * pd i (pd l (heat (s ^ 2))) (y - x)) (𝓝[>] 0)
      (𝓝 0) := by
  have hD := ((uDecay_heat_zero one_pos).pd l).pd i
  obtain ⟨M, hM0, hM⟩ := hD.abs_le
  have h1 : Tendsto (fun s : ℝ => ∫ z, u (x + s • z) * pd i (pd l (heat 1)) z) (𝓝[>] 0)
      (𝓝 (∫ z, u x * pd i (pd l (heat 1)) z)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => B * (M * Real.exp (-(3 / 10 * ‖z‖)))) (.of_forall fun s => ?_)
      (.of_forall fun s => .of_forall fun z => ?_)
      (((GaugeLemmas.integrable_exp (by norm_num)).const_mul M).const_mul B)
          (.of_forall fun z => ?_)
    · exact ((hu.comp (by fun_prop)).mul (hD.contDiff ()).continuous).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (hB _) (hM () z) (norm_nonneg _) ((abs_nonneg _).trans (hB x))
    · have h2 : Continuous fun s : ℝ => u (x + s • z) * pd i (pd l (heat 1)) z :=
        (hu.comp (by fun_prop)).mul continuous_const
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [integral_const_mul, integral_pd_eq_zero (by norm_num) ((uDecay_heat_zero one_pos).pd l) i,
    mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (0 : ℝ) < s := hs
  rw [← integral_add_left_eq_self (fun y => u y * pd i (pd l (heat (s ^ 2))) (y - x)) x]
  have h3 := Measure.integral_comp_smul (volume : Measure Plane)
    (fun z => u (x + z) * pd i (pd l (heat (s ^ 2))) z) s
  simp only [pd_pd_heat hs0, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h3
  rw [abs_of_pos (by positivity)] at h3
  simp only [add_sub_cancel_left]
  rw [← mul_right_inj' (inv_ne_zero (pow_ne_zero 2 hs0.ne')), inv_mul_cancel_left₀ (by positivity),
    ← mul_right_inj' (inv_ne_zero (pow_ne_zero 2 hs0.ne')), ← h3, ← integral_const_mul,
    ← integral_const_mul]
  congr 1; ext z
  rw [mul_inv]; ring

/-! ### The truncated kernel -/

/-- The kernel with the times `t > ε`, and with the pole `x`. -/
theorem truncated_equation {σ ε : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hε : 0 < ε) (x : Plane)
    {S W : Plane → ℝ} (hS : S = fun y => slab (Ioi ε) (fun t => Real.exp (-(1 * t))) (y - x))
    (hW : W = fun y => slab (Ioi ε)
      (fun t => Real.exp (-(σ⁻¹ * t)) - Real.exp (-(1 * t))) (y - x)) :
    UDecay (3 / 10) (fun _ : Unit => S) ∧ UDecay (3 / 10) (fun _ : Unit => W) ∧
      (∀ y, S y - lap S y = Real.exp (-(1 * ε)) * heat ε (y - x)) ∧
      ∀ y, W y - σ * lap W y - (σ - 1) * S y =
        σ * (Real.exp (-(σ⁻¹ * ε)) - Real.exp (-(1 * ε))) * heat ε (y - x) := by
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hθ : 0 < σ⁻¹ := by positivity
  have hθ2 : 1 / 2 ≤ σ⁻¹ := by rw [one_div]; exact inv_anti₀ hσ0 hσ.2
  set f := fun y => heat ε (y - x) with hf
  have df : UDecay (3 / 10) fun _ : Unit => f := uDecay_heat hε x
  have c0 : (0 : ℝ) ≤ 3 / 10 := by norm_num
  have cr {θ : ℝ} (h : 1 / 2 ≤ θ) : (3 / 10 : ℝ) < √θ / 2 := by
    have : (3 / 5 : ℝ) < √θ := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  have ek (θ : ℝ) (y : Plane) : kconv θ (heat ε) (y - x) = kconv θ f y := by
    simp only [kconv, hf, sub_right_comm]
  have k1 := df.kconv one_pos c0 (cr (by norm_num))
  have k2 := df.kconv hθ c0 (cr hθ2)
  set a := Real.exp (-(1 * ε)) with ha
  set b := Real.exp (-(σ⁻¹ * ε)) with hb
  have eS : S = fun y => a * kconv 1 f y := by
    rw [hS]; funext y; rw [slab_exp_eq one_pos hε, ek]
  have eW : W = fun y => b * kconv σ⁻¹ f y + -a * kconv 1 f y := by
    rw [hW]; funext y
    have i1 := integrableOn_slab (isWeight_exp hθ2) hε measurableSet_Ioi Subset.rfl (y - x)
    have i2 := integrableOn_slab (isWeight_exp (θ := 1) (by norm_num)) hε measurableSet_Ioi
      Subset.rfl (y - x)
    have h1 := slab_exp_eq hθ hε (y - x)
    have h2 := slab_exp_eq one_pos hε (y - x)
    rw [ek] at h1 h2
    simp only [slab, sub_mul] at h1 h2 ⊢
    rw [integral_sub i1 i2, h1, h2]
    ring
  have l1 := lap_kconv_eq one_pos c0 df
  have l2 := lap_kconv_eq hθ c0 df
  refine ⟨eS ▸ k1.const_mul a, eW ▸ (k2.const_mul b).add (k1.const_mul (-a)), fun y => ?_,
    fun y => ?_⟩
  · rw [eS, lap_const_mul (k1.contDiff ()), l1]
    ring
  · have h3 : lap W y = b * lap (kconv σ⁻¹ f) y + -a * lap (kconv 1 f) y := by
      rw [eW, lap_add (contDiff_const.mul (k2.contDiff ())) (contDiff_const.mul (k1.contDiff ())),
        lap_const_mul (k1.contDiff ()), lap_const_mul (k2.contDiff ())]
    rw [h3, l1, l2, eS, eW]
    change _ = σ * (b - a) * f y
    field_simp
    ring

/-! ### The slices -/

/-- The slice `j` of the row `l`; the sign of `z` is changed because of the convolution. -/
noncomputable def slice (σ : ℝ) (j : ℕ) (l : Fin 2) (z : Plane) : Plane :=
  rowField l (slab (sliceTimes j) fun t => Real.exp (-(1 * t)))
    (slab (sliceTimes j) fun t => Real.exp (-(σ⁻¹ * t)) - Real.exp (-(1 * t))) (-z)

theorem inv_mem {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) : σ⁻¹ ∈ Icc (1 / 2 : ℝ) 2 := by
  have hσ0 : 0 < σ := by linarith [hσ.1]
  constructor
  · rw [one_div]; exact inv_anti₀ hσ0 hσ.2
  · have := inv_anti₀ (by norm_num) hσ.1
    norm_num at this
    exact this

theorem exists_slice_le : ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (1 / 2 : ℝ) 2, ∀ (j : ℕ) (l : Fin 2),
    ContDiff ℝ (⊤ : ℕ∞) (slice σ j l) ∧ ∀ i ≤ 11, ∀ x : Plane,
      ‖iteratedFDeriv ℝ i (slice σ j l) x‖ ≤
        C * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j * ‖x‖ / 4)) := by
  choose C0 h0 hC0 using fun n => exists_slice_bound n 0 (by omega)
  choose C1 h1 hC1 using fun n => exists_slice_bound (n + 2) 1 (by omega)
  set C := ∑ i ∈ Finset.range 12, 2 * (C0 i + C1 i) with hC
  have hCi : ∀ i ≤ 11, 2 * (C0 i + C1 i) ≤ C := fun i hi =>
    Finset.single_le_sum (f := fun i => 2 * (C0 i + C1 i))
      (fun i _ => by have := h0 i; have := h1 i; positivity) (Finset.mem_range.2 (by omega))
  refine ⟨C, ?_, fun σ hσ j l => ?_⟩
  · refine lt_of_lt_of_le ?_ (hCi 0 (by norm_num))
    have := h0 0; have := h1 0; positivity
  have w0 := isWeight_exp (θ := 1) (by norm_num)
  have w1 := isWeight_sub (inv_mem hσ)
  have cS := contDiff_slab w0 (quarter_pow_pos j) (measurableSet_sliceTimes j) (sliceTimes_subset j)
  have cW := contDiff_slab w1 (quarter_pow_pos j) (measurableSet_sliceTimes j) (sliceTimes_subset j)
  refine ⟨(contDiff_rowField cS cW l).comp contDiff_neg, fun i hi x => ?_⟩
  have e := (LinearIsometryEquiv.neg ℝ (E := Plane)).norm_iteratedFDeriv_comp_right
    (rowField l (slab (sliceTimes j) fun t => Real.exp (-(1 * t)))
      (slab (sliceTimes j) fun t => Real.exp (-(σ⁻¹ * t)) - Real.exp (-(1 * t)))) x i
  refine e.trans_le ((norm_iteratedFDeriv_rowField_le cS cW l i _).trans ?_)
  have b0 := hC0 i _ w0 j (-x)
  have b1 := hC1 i _ w1 j (-x)
  have e1 : ((2 : ℝ) ^ j) ^ (i + 2) / ((2 : ℝ) ^ j) ^ (2 * 1) = ((2 : ℝ) ^ j) ^ i := by
    rw [pow_add, mul_one, mul_div_cancel_right₀ _ (by positivity)]
  rw [norm_neg, mul_zero, pow_zero, div_one] at b0
  rw [norm_neg, e1] at b1
  calc _ ≤ 2 * (C0 i * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j * ‖x‖ / 4)) +
        C1 i * ((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j * ‖x‖ / 4))) := by
        gcongr
        · exact b0
        · exact b1
    _ = 2 * (C0 i + C1 i) * (((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j * ‖x‖ / 4))) := by ring
    _ ≤ C * (((2 : ℝ) ^ j) ^ i * Real.exp (-(2 ^ j * ‖x‖ / 4))) := by gcongr; exact hCi i hi
    _ = _ := by ring

theorem sum_slice {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (J : ℕ) (l : Fin 2) (x y : Plane) :
    ∑ j ∈ Finset.range (J + 1), slice σ j l (x - y) =
      rowField l (fun y => slab (Ioi ((1 / 4 : ℝ) ^ J)) (fun t => Real.exp (-(1 * t))) (y - x))
        (fun y => slab (Ioi ((1 / 4 : ℝ) ^ J))
          (fun t => Real.exp (-(σ⁻¹ * t)) - Real.exp (-(1 * t))) (y - x)) y := by
  have w0 := isWeight_exp (θ := 1) (by norm_num)
  have w1 := isWeight_sub (inv_mem hσ)
  rw [← rowField_sub_right]
  simp only [slice, neg_sub]
  rw [rowField_sum _ fun j _ =>
    contDiff_slab w1 (quarter_pow_pos j) (measurableSet_sliceTimes j) (sliceTimes_subset j)]
  simp only [sum_slices w0, sum_slices w1]

end PlanarDrift.ResidualTests

namespace PlanarDrift

open ResidualTests Kernels

theorem Residual.Slices.proof : Residual.Slices.Stmt := by
  obtain ⟨C, hC, hs⟩ := exists_slice_le
  refine ⟨C, hC, fun σ hσ => ⟨slice σ, hs σ hσ, fun H u q B hH hq hu hB h x l => ?_⟩⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hB' : ∀ x, ‖H x‖ ≤ B ∧ |q x| ≤ B := fun x => ⟨(hB x).1, (hB x).2.1⟩
  set K : ℕ → Plane → Plane := fun j y => slice σ j l (x - y) with hK
  have cK : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (K j) := fun j =>
    (hs σ hσ j l).1.comp (contDiff_const.sub contDiff_id)
  have cK1 : ∀ j, ContDiff ℝ 1 (K j) := fun j => (cK j).of_le (by exact_mod_cast le_top)
  have bK : ∀ j y, ‖K j y‖ + 2 * ‖fderiv ℝ (K j) y‖ ≤
      3 * C * 2 ^ j * Real.exp (-(2 ^ j / 4 * ‖y - x‖)) := by
    intro j y
    have b0 := (hs σ hσ j l).2 0 (by norm_num) (x - y)
    have b1 := (hs σ hσ j l).2 1 (by norm_num) (x - y)
    rw [norm_iteratedFDeriv_zero] at b0
    rw [norm_iteratedFDeriv_one] at b1
    have e : ‖fderiv ℝ (K j) y‖ = ‖fderiv ℝ (slice σ j l) (x - y)‖ := by
      have e3 := (LinearIsometryEquiv.neg ℝ (E := Plane)).norm_iteratedFDeriv_comp_right
        (slice σ j l) (y - x) 1
      have e4 := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun z => slice σ j l (-z)) 1 x y
      simp only [neg_sub] at e4
      rw [← norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_one, hK, e4]
      refine e3.trans ?_
      simp only [LinearIsometryEquiv.coe_neg, neg_sub]
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have e2 : 2 ^ j * ‖x - y‖ / 4 = 2 ^ j / 4 * ‖y - x‖ := by rw [norm_sub_rev]; ring
    rw [e2] at b0 b1
    rw [e]
    calc _ ≤ C * (2 ^ j) ^ 0 * Real.exp (-(2 ^ j / 4 * ‖y - x‖)) +
          2 * (C * (2 ^ j) ^ 1 * Real.exp (-(2 ^ j / 4 * ‖y - x‖))) := by
          gcongr
      _ ≤ C * 2 ^ j * Real.exp (-(2 ^ j / 4 * ‖y - x‖)) +
          2 * (C * (2 ^ j) ^ 1 * Real.exp (-(2 ^ j / 4 * ‖y - x‖))) := by
          rw [pow_zero]; gcongr
      _ = _ := by ring
  have hp := fun j => integrable_pint hH hq hB' (cK1 j)
    (by positivity : (0 : ℝ) < 2 ^ j / 4) x (bK j)
  set I := ∫ z : Plane, Real.exp (-(1 * ‖z‖)) with hI
  have hsum : Summable fun j => pairing H q (K j) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (48 * B * C * I)) fun j => (hp j).2.trans_eq ?_
    rw [one_div, inv_pow]
    field_simp
    ring
  change HasSum (fun j => pairing H q (K j)) (u x l)
  rw [hsum.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  -- the partial sums
  have hul : Continuous fun y => u y l := by fun_prop
  have hub (i : Fin 2) (y : Plane) : |u y i| ≤ B := (PiLp.norm_apply_le (u y) i).trans (hB y).2.2
  have hui (i : Fin 2) : Continuous fun y => u y i := by fun_prop
  set w : ℝ → ℝ := fun ε => Real.exp (-(σ⁻¹ * ε)) - Real.exp (-(1 * ε)) with hw
  have part : ∀ J : ℕ, ∑ j ∈ Finset.range (J + 1), pairing H q (K j) =
      Real.exp (-(1 * (1 / 4 : ℝ) ^ J)) * (∫ y, heat ((1 / 4 : ℝ) ^ J) (x - y) * u y l) +
      ∑ i, σ * w ((1 / 4 : ℝ) ^ J) *
        ∫ y, u y i * pd i (pd l (heat ((1 / 4 : ℝ) ^ J))) (y - x) := by
    intro J
    set ε := (1 / 4 : ℝ) ^ J with hε
    have hε0 : 0 < ε := quarter_pow_pos J
    set S := fun y => slab (Ioi ε) (fun t => Real.exp (-(1 * t))) (y - x) with hS
    set W := fun y => slab (Ioi ε)
      (fun t => Real.exp (-(σ⁻¹ * t)) - Real.exp (-(1 * t))) (y - x) with hW
    obtain ⟨dS, dW, eS, eW⟩ := truncated_equation hσ hε0 x hS hW
    have cS := dS.contDiff ()
    have cW := dW.contDiff ()
    have h1 : ∑ j ∈ Finset.range (J + 1), pairing H q (K j) = pairing H q (rowField l S W) := by
      simp only [pairing_eq]
      rw [← integral_finsetSum _ fun j _ => (hp j).1]
      congr 1; funext y
      rw [← pint_sum H q _ cK1]
      congr 1; funext y
      exact sum_slice hσ J l x y
    have h2 := weak_decay (by norm_num) hH hq hu.measurable hB h (uDecay_row dS dW l 0)
      (uDecay_row dS dW l 1)
    rw [h1, rowField, ← h2]
    have dh := uDecay_heat hε0 x
    have cf := dh.contDiff ()
    have h3 (i : Fin 2) (y : Plane) :
        opComp σ i (row l i S W) (row l 0 S W) (row l 1 S W) y =
        (if l = i then 1 else 0) * (Real.exp (-(1 * ε)) * heat ε (y - x)) +
          σ * w ε * pd i (pd l (heat ε)) (y - x) := by
      rw [opComp_row cS cW σ l i eS eW, funext (pd_const_mul cf _ l),
        pd_const_mul (contDiff_pd cf l), funext (pd_sub_right (heat ε) l x), pd_sub_right]
    have int (i : Fin 2) {g : Plane → ℝ} (hg : UDecay (3 / 10) fun _ : Unit => g) :
        Integrable fun y => u y i * g y := by
      obtain ⟨M, hM0, hM⟩ := hg.abs_le
      refine ((GaugeLemmas.integrable_exp (by norm_num : (0 : ℝ) < 3 / 10)).const_mul (B * M)).mono'
        ((hui i).mul (hg.contDiff ()).continuous).aestronglyMeasurable (.of_forall fun y => ?_)
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hub i y) (hM () y) (norm_nonneg _) hB0
    have i1 := int l dh
    have i2 (i : Fin 2) : Integrable fun y => u y i * pd i (pd l (heat ε)) (y - x) := by
      have h4 := int i ((dh.pd l).pd i)
      simpa only [funext (pd_sub_right (heat ε) l x), pd_sub_right] using h4
    have e4 : ∀ y, ⟪u y, resolventOp σ (fieldOf (row l 0 S W) (row l 1 S W)) y⟫ =
        Real.exp (-(1 * ε)) * (u y l * heat ε (y - x)) +
          ∑ i, σ * w ε * (u y i * pd i (pd l (heat ε)) (y - x)) := by
      intro y
      rw [inner_resolventOp (contDiff_row cS cW l 0) (contDiff_row cS cW l 1), h3, h3,
        Fin.sum_univ_two]
      fin_cases l <;> simp <;> ring
    simp only [e4]
    rw [integral_add (i1.const_mul _) (integrable_finsetSum _ fun i _ => (i2 i).const_mul _),
      integral_const_mul, integral_finsetSum _ fun i _ => (i2 i).const_mul _]
    simp only [integral_const_mul]
    congr 3
    funext y
    rw [← heat_neg ε (y - x), neg_sub, mul_comm]
  simp only [part]
  -- the limit
  have lim1 : Tendsto (fun J : ℕ => (1 / 2 : ℝ) ^ J) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      .of_forall fun J => mem_Ioi.2 (by positivity)⟩
  have lim2 : Tendsto (fun J : ℕ => (1 / 4 : ℝ) ^ J) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      .of_forall fun J => quarter_pow_pos J⟩
  have eq : ∀ J : ℕ, ((1 / 2 : ℝ) ^ J) ^ 2 = (1 / 4 : ℝ) ^ J := fun J => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have t1 : Tendsto (fun J : ℕ => Real.exp (-(1 * (1 / 4 : ℝ) ^ J)) *
      ∫ y, heat ((1 / 4 : ℝ) ^ J) (x - y) * u y l) atTop (𝓝 (1 * u x l)) := by
    refine Tendsto.mul ?_ ((tendsto_integral_heat_mul hul (hub l) x).comp lim2)
    have h5 : Continuous fun ε : ℝ => Real.exp (-(1 * ε)) := by fun_prop
    have h6 := (h5.tendsto 0).comp (lim2.mono_right nhdsWithin_le_nhds)
    rwa [mul_zero, neg_zero, Real.exp_zero] at h6
  have t2 (i : Fin 2) : Tendsto (fun J : ℕ => σ * w ((1 / 4 : ℝ) ^ J) *
      ∫ y, u y i * pd i (pd l (heat ((1 / 4 : ℝ) ^ J))) (y - x)) atTop (𝓝 0) := by
    have h6 := ((tendsto_second (hui i) (hub i) x i l).comp lim1).norm.const_mul σ
    rw [norm_zero, mul_zero] at h6
    refine squeeze_zero_norm (fun J => ?_) h6
    simp only [Function.comp_apply, eq]
    set ε := (1 / 4 : ℝ) ^ J with hε
    have hε0 : 0 < ε := quarter_pow_pos J
    have h7 : |w ε| ≤ ε := ((isWeight_sub (inv_mem hσ)).bound ε hε0).trans (by
      rw [pow_one]
      exact mul_le_of_le_one_right hε0.le (Real.exp_le_one_iff.2 (by linarith)))
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hσ0.le, Real.norm_of_nonneg hε0.le,
      mul_assoc]
    gcongr
    exact h7
  simpa using t1.add (tendsto_finsetSum Finset.univ fun i _ => t2 i)

end PlanarDrift
