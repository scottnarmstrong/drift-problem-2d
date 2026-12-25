module

public import PlanarDrift.Proofs.Good.RatiosA.Core
public import PlanarDrift.Proofs.Closing.Dirichlet1

/-! Target `Good.AveragesGauged` (Proposition 8.12 for a gauged square, §8.5), from
`Good.HarnackGauged`, `Good.GaugeProduct` and `Good.GaugeAdjoint`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace RatiosA

theorem abs_log_le {u : ℝ} (hu : |u - 1| ≤ 1 / 2) : |Real.log u| ≤ 2 * |u - 1| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have h0 : 0 < u := by linarith
  have h3 := Real.log_le_sub_one_of_pos h0
  have h4 := Real.one_sub_inv_le_log_of_pos h0
  have h5 : -(2 * |u - 1|) ≤ 1 - u⁻¹ := by
    have h6 : 1 - u⁻¹ = (u - 1) / u := by field_simp
    rw [h6, le_div_iff₀ h0]
    nlinarith [neg_abs_le (u - 1), abs_nonneg (u - 1)]
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self (u - 1), abs_nonneg (u - 1)]

/-- Two numbers close to `I`, with a small relative error, have a quotient close to one. -/
theorem abs_log_div_le {I x y t : ℝ} (hI : 0 < I) (ht : t ≤ 1 / 2) (hx : |x - I| ≤ t * I)
    (hy : |y - I| ≤ t * I) : |Real.log (y / x)| ≤ 4 * t := by
  have key : ∀ {v : ℝ}, |v - I| ≤ t * I → |v / I - 1| ≤ t := fun {v} hv => by
    rw [div_sub_one hI.ne', abs_div, abs_of_pos hI]
    exact (div_le_iff₀ hI).2 hv
  have hp : ∀ {v : ℝ}, |v - I| ≤ t * I → 0 < v / I := fun hv => by
    have := (abs_le.1 (key hv)).1
    linarith
  have e : y / x = (y / I) / (x / I) := (div_div_div_cancel_right₀ hI.ne' y x).symm
  rw [e, Real.log_div (hp hy).ne' (hp hx).ne']
  have h1 := abs_log_le ((key hy).trans ht)
  have h2 := abs_log_le ((key hx).trans ht)
  have h3 := abs_sub (Real.log (y / I)) (Real.log (x / I))
  linarith [key hx, key hy]

end RatiosA

open RatiosA

/-- Proposition 8.12 for a gauged square, §8.5. -/
theorem Good.AveragesGauged.proof_of (hH : Good.HarnackGauged.Stmt) (hP : Good.GaugeProduct.Stmt)
    (hA : Good.GaugeAdjoint.Stmt) : Good.AveragesGauged.Stmt := by
  intro N hN
  have hN0 : 0 < N := by linarith
  obtain ⟨δ₁, C₁, hδ₁, hC₁, h1⟩ := ring_harnack hH hN
  obtain ⟨δ₂, C₂, hδ₂, hC₂, h2⟩ := exists_squareBounds hN
  obtain ⟨C₃, hC₃, h3⟩ := exists_core hC₂
  refine ⟨min (min δ₁ δ₂) (4 * C₃ * C₁)⁻¹, 8 * C₃ * C₁, by positivity, by positivity,
    fun η b ρ k e σ r δ a l s hg hδ hs hl w hw => ?_⟩
  have hl0 := hg.side_pos
  have hδ0 := hg.delta_pos
  have hd1 : δ ≤ δ₁ := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd2 : δ ≤ δ₂ := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hd3 : 2 * (C₃ * C₁ * δ) ≤ 1 / 2 := by
    have h := hδ.trans (min_le_right _ _)
    rw [← one_div, le_div_iff₀ (by positivity)] at h
    linarith
  set A := annulus a (s / N) (N * s) with hAdef
  set V := annulus a (s / 4) (3 * s) with hV
  have hAo : IsOpen A := isOpen_annulus _ _ _
  have hVo : IsOpen V := isOpen_annulus _ _ _
  have hNs : s / N ≤ s / 8 := by gcongr
  have hKA : {x : Plane | s / 4 ≤ dist x a ∧ dist x a ≤ 3 * s} ⊆ A := fun x hx =>
    ⟨by linarith [hx.1], by nlinarith [hx.2]⟩
  have hVK : V ⊆ {x : Plane | s / 4 ≤ dist x a ∧ dist x a ≤ 3 * s} := fun x hx =>
    ⟨hx.1.le, hx.2.le⟩
  have hVA := hVK.trans hKA
  have hAl : A ⊆ openSquare a l := annulus_subset_square a _ (by linarith [hl.1])
  have hgA := hg.gauge.mono hAo hAl
  have hgV := hgA.mono hVo hVA
  have hρ : ∀ x ∈ A, 0 < ρ x := fun x hx => hgA.pos hAo hx
  have hwp : w ∈ posSols η b A := ⟨⟨_, hw.1.choose_spec.1⟩, hw.2⟩
  obtain ⟨q, hq, hqs⟩ :=
    posSols.exists_quotient hP hA hAo hg.measurable hg.norm_le hg.length_pos hρ hgA hwp
  set ζ : Plane → ℝ := fun x => w x / ρ x with hζ
  have hζc : ContinuousOn ζ A :=
    hwp.1.choose_spec.continuousOn.div (hgA.continuousOn hAo) fun x hx => (hρ x hx).ne'
  have hζ0 : ∀ x ∈ A, 0 < ζ x := fun x hx => div_pos (hw.2 x hx) (hρ x hx)
  have hζV : IsH1 V ζ q := isH1_of_loc hAo hq hVo (isCompact_closedAnnulus a _ _) hVK hKA
  -- the average of `ζ`
  have hψ1 : IsTest V fun x => ringDensity 1 (s⁻¹ • (x - a)) :=
    isTest_comp isTest_density_one hs fun x => mem_ring hs
  have hψ2 : IsTest V fun x => ringDensity 2 (s⁻¹ • (x - a)) :=
    isTest_comp isTest_density_two hs fun x => mem_ring hs
  have hψs : IsTest V fun x => ringDensity s (x - a) := by
    simp only [ringDensity_scale s]
    exact ⟨contDiff_const.mul hψ1.contDiff, hψ1.compact.mul_left,
      (tsupport_mul_subset_right).trans hψ1.support⟩
  have hψ2s : IsTest V fun x => ringDensity (2 * s) (x - a) := by
    simp only [ringDensity_two_comp s]
    exact ⟨contDiff_const.mul hψ2.contDiff, hψ2.compact.mul_left,
      (tsupport_mul_subset_right).trans hψ2.support⟩
  have hint : ∀ {f g : Plane → ℝ}, MemLp f 2 (volume.restrict V) → IsTest V g →
      Integrable fun x => f x * g x := fun hf hg =>
    (integrableOn_iff_integrable_of_support_subset fun x hx => by
      by_contra hn
      exact hx (by beta_reduce; rw [hg.eq_zero_of_notMem hn, mul_zero])).1
      (hf.integrable_mul (hg.memLp 2 _))
  set I := ∫ x, ζ x * ringDensity s (x - a) with hI
  have hmass : ∫ x, ringDensity s (x - a) = 1 := by
    rw [integral_sub_right_eq_self (fun x => ringDensity s x) a, integral_ringDensity hs]
  have hpt : ∀ x ∈ V, ζ x ≤ C₁ * I := by
    intro x hx
    have hx' := hVK hx
    rw [hI, ← integral_const_mul, ← mul_one (ζ x), ← hmass, ← integral_const_mul]
    refine integral_mono ((hψs.continuous.integrable_of_hasCompactSupport hψs.compact).const_mul _)
      ((hint hζV.memLp hψs).const_mul _) fun y => ?_
    by_cases hy : y ∈ V
    · have h4 := h1 η b ρ k e σ r δ a l s hg hd1 hs hl w hwp x y hx'.1 (by linarith [hx'.2])
        (hVK hy).1 (by linarith [(hVK hy).2])
      have h5 := mul_le_mul_of_nonneg_right h4 (ringDensity_nonneg s (y - a))
      simpa only [mul_assoc] using h5
    · simp only [hψs.eq_zero_of_notMem hy, mul_zero, le_refl]
  have hI0 : 0 < I := by
    have hx : a + s • EuclideanSpace.single 0 1 ∈ V := by
      rw [hV, annulus, mem_ofPred_eq, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.le,
        PiLp.norm_single, norm_one]
      constructor <;> linarith
    have h4 := (hζ0 _ (hVA hx)).trans_le (hpt _ hx)
    exact (mul_pos_iff_of_pos_left hC₁).1 h4
  have hM : 0 ≤ C₁ * I := by positivity
  have hζM : ∀ x ∈ V, ‖ζ x‖ ≤ C₁ * I := fun x hx => by
    rw [Real.norm_of_nonneg (hζ0 x (hVA hx)).le]; exact hpt x hx
  have hB := h2 η b ρ k e σ r δ a l s hg hd2 hs hl ζ q (C₁ * I) hM
    (fun z t h => hq z t (h.trans hVA)) (hqs.mono hAo.measurableSet hVA) hζM
  have he : ∀ x ∈ V, ‖e x‖ ≤ δ / s := by
    intro x hx
    have h4 : holderNorm (1 / 8) a l e ≤ ENNReal.ofReal (δ / l) := by
      rw [ENNReal.ofReal_div_of_pos hl0, ENNReal.le_div_iff_mul_le (.inl (by simpa using hl0))
        (.inl ENNReal.ofReal_ne_top), mul_comm]
      refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) hg.residual
      nlinarith [sq_nonneg (r / l)]
    refine ((Norms.holderNorm_bounds hl0 (by positivity) h4).1 x (hAl (hVA hx))).trans ?_
    have : s ≤ l := by nlinarith [hl.1]
    gcongr
  obtain ⟨g1, g2, g3⟩ := h3 a s σ δ (C₁ * I) ρ k ζ e q hs hg.sigma_mem.1 hδ0.le hM hζV hgV.isCoeff
    hgV.contDiffOn.continuousOn hζM he hB fun φ hφ =>
      Good.QuotientFlux.proof V η b ρ k e r hVo hg.measurable hg.norm_le hg.length_pos hgV w
        (fluxSols.mono hAo hVA hw) q (fun z t h => hq z t (h.trans hVA)) φ hφ
  -- the average of `w`
  have hρm : MemLp (fun x => (ρ x - 1) * ζ x) 2 (volume.restrict V) :=
    ((DirichletAux.memLp_rho hgV.isCoeff).sub (memLp_top_const 1)).mul (r := 2) hζV.memLp
  have hsplit : ∀ {g : Plane → ℝ}, IsTest V g → ∫ x, w x * g x =
      (∫ x, (ρ x - 1) * ζ x * g x) + ∫ x, ζ x * g x := by
    intro g hg'
    rw [← integral_add (hint hρm hg') (hint hζV.memLp hg')]
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    by_cases hx : x ∈ V
    · have : w x = ρ x * ζ x := by
        rw [hζ]; exact (mul_div_cancel₀ _ (hρ x (hVA hx)).ne').symm
      rw [this]; ring
    · rw [hg'.eq_zero_of_notMem hx]; ring
  have e1 : C₃ * δ * (C₁ * I) = C₃ * C₁ * δ * I := by ring
  rw [e1] at g1 g2 g3
  have hT : 0 ≤ C₃ * C₁ * δ * I := by positivity
  have e2 : 8 * C₃ * C₁ * δ = 4 * (2 * (C₃ * C₁ * δ)) := by ring
  rw [e2]
  refine ⟨abs_log_div_le hI0 hd3 ?_ ?_, abs_log_div_le hI0 hd3 ?_ ?_⟩
  · rw [hsplit hψs, add_sub_cancel_right]
    linarith
  · rw [hsplit hψ2s, add_sub_assoc]
    refine (abs_add_le _ _).trans ?_
    linarith
  · rw [sub_self, abs_zero]
    linarith
  · linarith

theorem Good.AveragesGauged.proof : Good.AveragesGauged.Stmt :=
  Good.AveragesGauged.proof_of Good.HarnackGauged.proof Good.GaugeProduct.proof
    Good.GaugeAdjoint.proof

end PlanarDrift
