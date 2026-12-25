module

public import PlanarDrift.Proofs.Model.Gauge.LocalDensity
import PlanarDrift.Proofs.Model.Resolvent.Solves
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! Proof of `Gauge.Local.Stmt` (`x.model.gauge`, §5.2), from `Resolvent.Unique`.
The means are in `LocalMean`, the density is in `LocalDensity`. The residual and the stream function
are convolutions of `η(ρb-ρ'b')`, which is at most `C η e^{-cm/r}e^{c|y-x|/r}`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GaugeLemmas

theorem conv_sub (hC : Bg.YukawaConv.Stmt) (hY : Bg.YukawaBasic.Stmt) {Λ B B' : ℝ} (hΛ : 0 < Λ)
    {F G : Plane → ℝ} (hF : AEStronglyMeasurable F volume) (hB : ∀ᵐ x, |F x| ≤ B)
    (hG : AEStronglyMeasurable G volume) (hB' : ∀ᵐ x, |G x| ≤ B') (x : Plane) :
    conv Λ F x - conv Λ G x = conv Λ (fun y => F y - G y) x ∧
      ∇ (conv Λ F) x - ∇ (conv Λ G) x = ∇ (conv Λ fun y => F y - G y) x := by
  have h1 (x : Plane) : conv Λ F x - conv Λ G x = conv Λ (fun y => F y - G y) x := by
    have i0 : Integrable fun y => yukawa Λ (x - y) := (hY Λ hΛ).2.2.1.comp_sub_left x
    rw [conv, conv, conv, ← integral_sub (i0.mul_bdd hF hB) (i0.mul_bdd hG hB')]
    simp only [mul_sub]
  refine ⟨h1 x, ?_⟩
  rw [← gradient_sub' (contDiff_conv hC hΛ hF hB) (contDiff_conv hC hΛ hG hB'), funext h1]

/-- The difference of the sources of the residuals. -/
theorem abs_cur_sub_le {η r K C₀ c m κ : ℝ} {b b' : Plane → Plane} (hη : 0 ≤ η) (hr : 0 < r)
    (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hcκ : c ≤ κ) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hb1' : ∀ x, ‖b' x‖ ≤ 1) (hρ : ∀ y, density η b r y ≤ C₀) (hρ' : ∀ y, density η b' r y ≤ C₀)
    {x : Plane} (hbb : ∀ᵐ y ∂volume.restrict (Metric.ball x m), b y = b' y)
    (h : ∀ (y : Plane) (n : ℝ), (∀ᵐ y ∂volume.restrict (Metric.ball y n), b y = b' y) →
      |density η b r y - density η b' r y| ≤ K * Real.exp (-(c * n / r))) (i : Fin 2) :
    ∀ᵐ y, |cur η b r i y - cur η b' r i y| ≤
      η * ((K + 2 * C₀) * Real.exp (-(c * m / r))) * Real.exp (κ * r⁻¹ * ‖y - x‖) := by
  filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hbb] with y hy
  have hbi : |b y i| ≤ 1 := (PiLp.norm_apply_le (b y) i).trans (hb1 y)
  have hbi' : |b' y i| ≤ 1 := (PiLp.norm_apply_le (b' y) i).trans (hb1' y)
  have key : |density η b r y * b y i - density η b' r y * b' y i| ≤
      (K + 2 * C₀) * Real.exp (-(c * (m - ‖y - x‖) / r)) := by
    by_cases hyb : y ∈ Metric.ball x m
    · rw [← hy hyb, ← sub_mul, abs_mul]
      have h1 := h y (m - ‖y - x‖) (ae_restrict_of_ae_restrict_of_subset
        (Metric.ball_subset_ball' (by rw [dist_eq_norm]; linarith)) hbb)
      calc _ ≤ K * Real.exp (-(c * (m - ‖y - x‖) / r)) * 1 := by gcongr
        _ ≤ _ := by rw [mul_one]; gcongr; linarith
    · rw [Metric.mem_ball, not_lt, dist_eq_norm] at hyb
      have h2 : 1 ≤ Real.exp (-(c * (m - ‖y - x‖) / r)) := by
        refine Real.one_le_exp ?_
        have : 0 ≤ c * (‖y - x‖ - m) / r := by
          have := sub_nonneg.2 hyb
          positivity
        refine this.trans_eq (by ring)
      have h3 : |density η b r y * b y i| ≤ C₀ * 1 := by
        rw [abs_mul, abs_of_nonneg (density_nonneg η b r y)]
        gcongr
        exact hρ y
      have h4 : |density η b' r y * b' y i| ≤ C₀ * 1 := by
        rw [abs_mul, abs_of_nonneg (density_nonneg η b' r y)]
        gcongr
        exact hρ' y
      refine (abs_sub _ _).trans ?_
      calc _ ≤ (K + 2 * C₀) * 1 := by linarith
        _ ≤ _ := by gcongr
  have e1 : cur η b r i y - cur η b' r i y =
      η * (density η b r y * b y i - density η b' r y * b' y i) := by
    simp only [cur]; ring
  rw [e1, abs_mul, abs_of_nonneg hη, mul_assoc, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (key.trans ?_) hη
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h5 : c * r⁻¹ * ‖y - x‖ ≤ κ * r⁻¹ * ‖y - x‖ := by gcongr
  have e2 : -(c * (m - ‖y - x‖) / r) = -(c * m / r) + c * r⁻¹ * ‖y - x‖ := by ring
  linarith

/-- The clauses on the residual and the stream function of `Gauge.Local`. -/
theorem local_residual (hB : Resolvent.Born.Stmt) (hK : Resolvent.Kernel.Stmt)
    (hS : Resolvent.Solves.Stmt) (hU : Resolvent.Unique.Stmt) (hY : Bg.YukawaBasic.Stmt)
    (hC : Bg.YukawaConv.Stmt) (hD : Bg.YukawaDeriv.Stmt) (A : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (η r : ℝ) (b b' : Plane → Plane), 0 ≤ η → 0 < r → η * r ≤ A →
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → Measurable b' → (∀ x, ‖b' x‖ ≤ 1) →
    ∀ (x : Plane) (m : ℝ), 0 ≤ m → (∀ᵐ y ∂volume.restrict (Metric.ball x m), b y = b' y) →
      ‖residual η b r x - residual η b' r x‖ ≤ C * η * Real.exp (-(c * m / r)) ∧
      |stream η b r x - stream η b' r x| ≤ C * (η * r) * Real.exp (-(c * m / r)) := by
  obtain ⟨C₀, hC₀, hρ⟩ := exists_density_le hK A
  obtain ⟨K, c₁, hK0, hc₁, hloc⟩ := local_density hB hK hS hU hY hC hD A
  obtain ⟨κ, hκ, hκ4, hκw⟩ := exists_grad_weight hY hD
  obtain ⟨Cy, hCy, hyw⟩ := exists_yukawa_weight hD
  set c := min c₁ κ with hcd
  have hc : 0 < c := by positivity
  refine ⟨(K + 2 * C₀) * (2 * Cy + 4), c, by positivity, hc,
    fun η r b b' hη hr hA hb hb1 hb' hb1' x m hm hbb => ?_⟩
  obtain ⟨hρm, hρC⟩ := hρ η r b hη hr hA hb hb1
  obtain ⟨hρm', hρC'⟩ := hρ η r b' hη hr hA hb' hb1'
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have hs : √(r ^ 2)⁻¹ = r⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have mw (i : Fin 2) := (measurable_cur hρm hb i).aestronglyMeasurable (μ := volume)
  have mw' (i : Fin 2) := (measurable_cur hρm' hb' i).aestronglyMeasurable (μ := volume)
  have bw (i : Fin 2) : ∀ᵐ x, |cur η b r i x| ≤ η * C₀ :=
    .of_forall fun w => abs_cur_le hη hρC hb1 i w
  have bw' (i : Fin 2) : ∀ᵐ x, |cur η b' r i x| ≤ η * C₀ :=
    .of_forall fun w => abs_cur_le hη hρC' hb1' i w
  set E := Real.exp (-(c * m / r)) with hE
  -- the convolutions of the difference
  have key (i : Fin 2) :
      |conv (r ^ 2)⁻¹ (cur η b r i) x - conv (r ^ 2)⁻¹ (cur η b' r i) x| ≤
        η * ((K + 2 * C₀) * E) * (Cy / (r ^ 2)⁻¹) ∧
      ‖∇ (conv (r ^ 2)⁻¹ (cur η b r i)) x - ∇ (conv (r ^ 2)⁻¹ (cur η b' r i)) x‖ ≤
        η * ((K + 2 * C₀) * E) * (2 / r⁻¹) := by
    obtain ⟨e1, e2⟩ := conv_sub hC hY hθ (mw i) (bw i) (mw' i) (bw' i) x
    have hsrc := abs_cur_sub_le (κ := κ) hη hr hK0 hC₀.le hc (min_le_right _ _) hb1 hb1' hρC hρC'
      hbb (fun y n hn => ?_) i
    · have h1 := conv_weight hC hκ4 hκw hCy hyw hθ ((mw i).sub (mw' i)) (B := η * C₀ + η * C₀)
        (x := x) (D := η * ((K + 2 * C₀) * E))
        (by filter_upwards [bw i, bw' i] with y h3 h4
            exact (abs_sub _ _).trans (add_le_add h3 h4)) (by positivity) (by rw [hs]; exact hsrc)
      rw [e1, e2, ← hs]
      exact h1
    · rcases le_or_gt 0 n with h0 | h0
      · exact (hloc η r b b' hη hr hA hb hb1 hb' hb1' y n hn).trans
          (mul_le_mul_of_nonneg_left (exp_mono (min_le_left _ _) h0 hr) hK0)
      · refine (hloc η r b b' hη hr hA hb hb1 hb' hb1' y 0 (by simp)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0)
        have : 0 ≤ c * (-n) / r := by
          have := neg_pos.2 h0
          positivity
        rw [mul_zero, zero_div, neg_zero]
        exact this.trans_eq (by ring)
  have hE0 : 0 < E := Real.exp_pos _
  constructor
  · refine (Basic.norm_le_two_mul (K := η * ((K + 2 * C₀) * E) * Cy) fun i => ?_).trans ?_
    · rw [PiLp.sub_apply, residual_apply hY hr hη hρm hρC hb hb1,
        residual_apply hY hr hη hρm' hρC' hb' hb1', ← mul_sub, abs_mul, abs_of_pos hθ]
      refine (mul_le_mul_of_nonneg_left (key i).1 hθ.le).trans_eq ?_
      field_simp
    · have : 0 ≤ 4 * ((K + 2 * C₀) * η * E) := by positivity
      linarith
  · rw [(residual_facts hY hC hr hη hρm hρC hb hb1).2.2 x,
      (residual_facts hY hC hr hη hρm' hρC' hb' hb1').2.2 x]
    have h1 := (PiLp.norm_apply_le _ (0 : Fin 2)).trans (key 1).2
    have h2 := (PiLp.norm_apply_le _ (1 : Fin 2)).trans (key 0).2
    rw [PiLp.sub_apply, Real.norm_eq_abs, div_inv_eq_mul] at h1 h2
    have h3 : 0 ≤ 2 * Cy * ((K + 2 * C₀) * (η * r) * E) := by positivity
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end GaugeLemmas

open GaugeLemmas in
theorem Gauge.Local.proof_of (hU : Resolvent.Unique.Stmt) : Gauge.Local.Stmt := by
  have hB := Resolvent.Born.proof
  have hK := Resolvent.Kernel.proof
  have hL := Resolvent.Law.proof
  have hS := Resolvent.Solves.proof
  have hY := Bg.YukawaBasic.proof
  have hC := Bg.YukawaConv.proof
  have hD := Bg.YukawaDeriv.proof
  intro A
  obtain ⟨C₁, c₁, h01, hc₁, h₁⟩ := local_mean hS hU A
  obtain ⟨C₂, c₂, h02, hc₂, h₂⟩ := local_drift hS hU hL A
  obtain ⟨C₃, c₃, h03, hc₃, h₃⟩ := local_density hB hK hS hU hY hC hD A
  obtain ⟨C₄, c₄, h04, hc₄, h₄⟩ := local_residual hB hK hS hU hY hC hD A
  set C := C₁ + C₂ + C₃ + C₄ with hCd
  set c := min (min c₁ c₂) (min c₃ c₄) with hcd
  have hc : 0 < c := by positivity
  refine ⟨C, c, hc, fun η r b b' hη hr hA hb hb1 hb' hb1' x m hm hbb => ?_⟩
  have l1 := exp_mono ((min_le_left _ _).trans (min_le_left _ _) : c ≤ c₁) hm hr
  have l2 := exp_mono ((min_le_left _ _).trans (min_le_right _ _) : c ≤ c₂) hm hr
  have l3 := exp_mono ((min_le_right _ _).trans (min_le_left _ _) : c ≤ c₃) hm hr
  have l4 := exp_mono ((min_le_right _ _).trans (min_le_right _ _) : c ≤ c₄) hm hr
  have k1 : C₁ ≤ C := by linarith
  have k2 : C₂ ≤ C := by linarith
  have k3 : C₃ ≤ C := by linarith
  have k4 : C₄ ≤ C := by linarith
  have hC0 : 0 ≤ C := h01.trans k1
  refine ⟨fun f B hf hfB => ?_, ?_, ?_, ?_, ?_⟩
  · have hB0 : 0 ≤ B := by
      obtain ⟨y, hy⟩ := hfB.exists
      exact (abs_nonneg _).trans hy
    obtain ⟨a1, a2⟩ := h₁ η r b b' hη hr hA hb hb1 hb' hb1' x m hbb f B hf hfB
    exact ⟨a1.trans (by gcongr), a2.trans (by gcongr)⟩
  · exact (h₂ η r b b' hη hr hA hb hb1 hb' hb1' x m hm hbb).trans (by gcongr)
  · exact (h₃ η r b b' hη hr hA hb hb1 hb' hb1' x m hbb).trans (by gcongr)
  · exact (h₄ η r b b' hη hr hA hb hb1 hb' hb1' x m hm hbb).1.trans (by gcongr)
  · exact (h₄ η r b b' hη hr hA hb hb1 hb' hb1' x m hm hbb).2.trans (by gcongr)

end PlanarDrift
