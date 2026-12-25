module

public import PlanarDrift.Proofs.Excess.Theorems.Rescale
public import PlanarDrift.Proofs.Sharp.Rate.Dyadic
public import PlanarDrift.Statements.Sharp.Rate

/-! Target `Sharp.RateDilate` (§13.3): the change of units `x = K y` in Theorem C.
`u_R(K·)/K` solves the problem in `K⁻¹U` at the length `KR`. The dilation of the Dirichlet problem
and of the norm of `L²` is that of `Proofs/Excess/Theorems/Rescale.lean` (`Drift.Rescale`). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace RateDilate

variable {K : ℝ}

/-- The Dirichlet problem is linear in the data `(f, h)` and the solution. -/
theorem solvesDirichlet_const_mul {U : Set Plane} {σ : ℝ} {β : Plane → Plane}
    {f h u : Plane → ℝ} (H : SolvesDirichlet U σ β f h u) (c : ℝ) :
    SolvesDirichlet U σ β (fun x => c * f x) (fun x => c * h x) (fun x => c * u x) := by
  obtain ⟨p, q, h1, h2, h3⟩ := H
  refine ⟨c • p, c • q, h1.const_smul c, ?_, fun φ hφ => ?_⟩
  · have e : (fun x => c * u x - c * h x) = c • fun x => u x - h x := by
      funext x
      simp [mul_sub]
    rw [e]
    exact h2.const_smul c
  · simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, mul_assoc,
      integral_const_mul]
    linear_combination c * h3 φ hφ

private theorem tendsto_log_mul (hK : 0 < K) :
    Tendsto (fun R => Real.log (K * R)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hK)

private theorem tendsto_log_ratio (hK : 0 < K) :
    Tendsto (fun R => Real.log (K * R) / Real.log R) atTop (𝓝 1) := by
  have h : Tendsto (fun R => Real.log K / Real.log R + 1) atTop (𝓝 (0 + 1)) :=
    (Real.tendsto_log_atTop.const_div_atTop (Real.log K)).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0]
    with R hR hR0
  rw [Real.log_mul hK.ne' hR0.ne', add_div, div_self hR.ne']

private theorem tendsto_loglog_ratio (hK : 0 < K) :
    Tendsto (fun R => Real.log (Real.log (K * R)) / Real.log (Real.log R)) atTop (𝓝 1) := by
  have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_log_ratio hK)
  rw [Real.log_one] at h1
  have h2 := (h1.div_atTop (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).add_const 1
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_log_mul hK).eventually_gt_atTop 0] with R hR hKR
  have h0 : 0 < Real.log R := one_pos.trans hR
  have h3 : Real.log (Real.log R) ≠ 0 := (Real.log_pos hR).ne'
  simp only [Function.comp_apply]
  rw [Real.log_div hKR.ne' h0.ne']
  field_simp
  ring

/-- The rates at `R` and `K R` are asymptotic. -/
theorem tendsto_rateSize_ratio (hK : 0 < K) :
    Tendsto (fun R => rateSize (K * R) / rateSize R) atTop (𝓝 1) := by
  have h := ((tendsto_loglog_ratio hK).div (tendsto_log_ratio hK) one_ne_zero).sqrt
  rw [div_one, Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_log_mul hK).eventually_gt_atTop 1] with R hR hKR
  have h0 : 0 < Real.log R := one_pos.trans hR
  have h1 : 0 < Real.log (K * R) := one_pos.trans hKR
  have h2 : 0 < Real.log (Real.log R) := Real.log_pos hR
  have h3 : 0 < Real.log (Real.log (K * R)) := Real.log_pos hKR
  unfold rateSize
  rw [← Real.sqrt_div (div_pos h3 h1).le]
  simp only [Pi.div_apply]
  congr 1
  field_simp

/-- A factor with a finite nonzero limit comes out of a limit superior. -/
theorem limsup_mul_of_tendsto {u v : ℝ → ℝ≥0∞} {a : ℝ≥0∞} (hu : Tendsto u atTop (𝓝 a))
    (ha : a ≠ 0) (ha' : a ≠ ∞) :
    limsup (fun R => u R * v R) atTop = a * limsup v atTop := by
  refine le_antisymm ?_ ?_
  · have h := ENNReal.limsup_mul_le' (u := u) (v := v) (f := atTop)
      (Or.inl (by rwa [hu.limsup_eq])) (Or.inl (by rwa [hu.limsup_eq]))
    rwa [hu.limsup_eq] at h
  · have h := ENNReal.le_limsup_mul (u := v) (v := u) (f := atTop)
    rwa [hu.liminf_eq, mul_comm, mul_comm v] at h

end RateDilate

open RateDilate

/-- The change of units `x = K y` in Theorem C, §13.3. -/
theorem Sharp.RateDilate.proof : Sharp.RateDilate.Stmt := by
  intro η b U K l _ hK hl h u hu
  have hK0 : 0 < K := one_pos.trans_le hK
  set w : ℝ → Plane → ℝ := fun S y => K⁻¹ * u (S / K) (K • y) with hwd
  have hw : ∀ S : ℝ, 0 < S → SolvesDirichlet ((fun y : Plane => K • y) ⁻¹' U) 1
      (fun x => (η * S) • b (S • x)) 0 (fun x => x 0) (w S) := by
    intro S hS
    have H := solvesDirichlet_const_mul
      (MainSteps.solvesDirichlet_dilation hK0 (hu (S / K) (div_pos hS hK0))) K⁻¹
    have e1 : (fun x : Plane => K • ((η * (S / K)) • b ((S / K) • K • x))) =
        fun x => (η * S) • b (S • x) := by
      funext x
      rw [smul_smul, smul_smul, div_mul_cancel₀ S hK0.ne']
      congr 1
      field_simp
    have e2 : (fun x : Plane => K⁻¹ * (K ^ 2 * (0 : Plane → ℝ) (K • x))) = 0 := by
      funext x
      simp
    have e3 : (fun x : Plane => K⁻¹ * (K • x) 0) = fun x => x 0 := by
      funext x
      simp [hK0.ne']
    rw [e1, e2, e3] at H
    exact H
  have hn : ∀ R : ℝ, eLpNorm (fun x => u R x - x 0) 2 (volume.restrict U) =
      ENNReal.ofReal (K ^ 2) * eLpNorm (fun x => w (K * R) x - x 0) 2
        (volume.restrict ((fun y : Plane => K • y) ⁻¹' U)) := by
    intro R
    have e : (fun y : Plane => u R (K • y) - (K • y) 0) =
        K • fun y => w (K * R) y - y 0 := by
      funext y
      simp only [hwd, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        mul_div_cancel_left₀ R hK0.ne']
      rw [mul_sub, mul_inv_cancel_left₀ hK0.ne']
    rw [MainSteps.eLpNorm_dilation hK0 fun x => u R x - x 0, e, eLpNorm_const_smul,
      Real.enorm_eq_ofReal hK0.le, ← mul_assoc, ← ENNReal.ofReal_mul hK0.le, sq]
  have hc : ∀ R : ℝ, √(Real.log R / Real.log (Real.log R)) = (rateSize R)⁻¹ := fun R => by
    rw [rateSize, ← Real.sqrt_inv, inv_div]
  set F : ℝ → ℝ≥0∞ := fun S => ENNReal.ofReal √(Real.log S / Real.log (Real.log S)) *
    eLpNorm (fun x => w S x - x 0) 2 (volume.restrict ((fun y : Plane => K • y) ⁻¹' U)) with hF
  have hlim : limsup F atTop = ENNReal.ofReal (√(8 * Real.pi) / (K ^ 2 * l)) := h w hw
  have he : (fun R : ℝ => ENNReal.ofReal √(Real.log R / Real.log (Real.log R)) *
      eLpNorm (fun x => u R x - x 0) 2 (volume.restrict U)) =ᶠ[atTop]
      fun R => ENNReal.ofReal (K ^ 2 * (rateSize (K * R) / rateSize R)) * F (K * R) := by
    filter_upwards [eventually_rateSize_pos,
      (tendsto_id.const_mul_atTop hK0).eventually eventually_rateSize_pos] with R hR hKR
    simp only [id_eq] at hKR
    have e : ENNReal.ofReal (rateSize R)⁻¹ * ENNReal.ofReal (K ^ 2) =
        ENNReal.ofReal (K ^ 2 * (rateSize (K * R) / rateSize R)) *
          ENNReal.ofReal (rateSize (K * R))⁻¹ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hR.le), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    simp only [hF, hc, hn R]
    rw [← mul_assoc, e, mul_assoc]
  have hr : Tendsto (fun R => ENNReal.ofReal (K ^ 2 * (rateSize (K * R) / rateSize R))) atTop
      (𝓝 (ENNReal.ofReal (K ^ 2))) := by
    have := ENNReal.tendsto_ofReal ((tendsto_rateSize_ratio hK0).const_mul (K ^ 2))
    rwa [mul_one] at this
  have hF' : limsup (fun R => F (K * R)) atTop = limsup F atTop := by
    have e : map (fun R : ℝ => K * R) atTop = atTop := (OrderIso.mulLeft₀ K hK0).map_atTop
    conv_rhs => rw [← e]
    exact limsup_comp F (fun R => K * R) atTop
  rw [limsup_congr he, limsup_mul_of_tendsto hr
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top, hF', hlim,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end PlanarDrift
