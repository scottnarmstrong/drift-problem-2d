module

public import PlanarDrift.Proofs.Elliptic.Lines.Pairing
public import PlanarDrift.Proofs.Elliptic.Lines.Equations
public import PlanarDrift.Proofs.Elliptic.CoarseBasic
public import PlanarDrift.Statements.Elliptic.Interior

/-! Target `TK.WeightedDrift`, Corollary 6.8, §6.4: averages of the weighted drift. The identity
of the proof is `integral_drift`; its terms are bounded in `abs_integral_drift_le`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace Lines

variable {U : Set Plane} {z : Plane} {r : ℝ} {ρ k f w : Plane → ℝ} {β e p ψ : Plane → Plane}

/-- The identity of §6.4: (3.4) is tested with `f ψ`, then (3.3) and the
definition of `k` are inserted. -/
theorem integral_drift (hU : IsOpen U) (hQ : closure (openSquare z (2 * r)) ⊆ U)
    (hg : IsLocalGauge U r β ρ k e) (hf : IsH1 (openSquare z (2 * r)) f p)
    (hw : ∀ᵐ x ∂volume.restrict (openSquare z (2 * r)), w x = ρ x * f x)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ openSquare z (2 * r))
    (hd : IsDeriv z r (divergence ψ)) (hcu : IsDeriv z r (curl ψ)) :
    ∫ x in openSquare z (2 * r), ⟪ψ x, β x⟫ * w x =
      (∫ x in openSquare z (2 * r), f x * ⟪ψ x, e x⟫) +
      (∫ x in openSquare z (2 * r), ⟪flux ρ (-k) p x, ψ x⟫) +
      (∫ x in openSquare z (2 * r), f x * divergence ψ x) -
      r ^ 2 * (∫ x in openSquare z (2 * r),
        ⟪e x, f x • ∇ (divergence ψ) x + divergence ψ x • p x⟫) +
      r ^ 2 * ∫ x in openSquare z (2 * r),
        ⟪rot (e x), f x • ∇ (curl ψ) x + curl ψ x • p x⟫ := by
  have hO := Spaces.isOpen_openSquare z (2 * r)
  have hQU := subset_closure.trans hQ
  have hec := hg.contDiffOn.continuousOn
  obtain ⟨pρ, q, hρ, hk, hcur⟩ := hg.current
  replace hρ := hρ.mono hO hQU
  replace hk := hk.mono hO hQU
  have hcj : ∀ j : Fin 2, ContDiff ℝ 1 fun x => ψ x j := fun j => (contDiff_piLp 2).1 hψ j
  have hsj : ∀ j : Fin 2, tsupport (fun x => ψ x j) ⊆ tsupport ψ := fun j => by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ψ)
    refine subset_tsupport ψ fun h0 => hx ?_
    simp [h0]
  have hH := fun j => Comparison.isH10_mul hO hf (hcj j)
    (hc.of_isClosed_subset (isClosed_tsupport _) (hsj j)) ((hsj j).trans hs)
  have hP := fun j i => Bg.H1Parts.proof _ hO _ _ _ _ hρ (hH j) i
  have hK := fun j i => Bg.H1Parts.proof _ hO _ _ _ _ hk (hH j) i
  have iP := fun j i => isH10_integrable (Spaces.memLp_apply hρ.gradMemLp i) (hH j).memLp
  have iK := fun j i => isH10_integrable (Spaces.memLp_apply hk.gradMemLp i) (hH j).memLp
  have jP := fun j i => isH10_integrable hρ.memLp (Spaces.memLp_apply (hH j).gradMemLp i)
  have jK := fun j i => isH10_integrable hk.memLp (Spaces.memLp_apply (hH j).gradMemLp i)
  have hψ2 : MemLp ψ 2 (volume.restrict (openSquare z (2 * r))) :=
    hψ.continuous.memLp_of_hasCompactSupport hc
  have ie : Integrable (fun x => f x * ⟪ψ x, e x⟫) (volume.restrict (openSquare z (2 * r))) := by
    have h1 := (hf.memLp).integrable_mul (q := 2) (p := 2)
      (((L2Loc.of_continuousOn hψ.continuous.continuousOn).inner_continuousOn hec).square hQ)
    exact h1.congr (.of_forall fun x => by simp [real_inner_comm])
  have ifl : Integrable (fun x => ⟪flux ρ (-k) p x, ψ x⟫)
      (volume.restrict (openSquare z (2 * r))) :=
    Norms.integrable_inner ((hg.isCoeff.mono hQU).neg.memLp_flux hf.gradMemLp) hψ2
  have hD := Comparison.isH10_mul hO hf hd.contDiff hd.compact hd.support
  have hC := Comparison.isH10_mul hO hf hcu.contDiff hcu.compact hcu.support
  obtain ⟨⟨iD, -⟩, eD, -⟩ := integral_div_curl hU hg.contDiffOn hQ hD
  obtain ⟨⟨-, iC⟩, -, eC⟩ := integral_div_curl hU hg.contDiffOn hQ hC
  -- the test of (3.4)
  have step1 : ∫ x in openSquare z (2 * r), ⟪ψ x, β x⟫ * w x =
      (∫ x in openSquare z (2 * r), f x * ⟪ψ x, e x⟫) -
        (∫ x in openSquare z (2 * r), pρ x 0 * (f x * ψ x 0)) -
        (∫ x in openSquare z (2 * r), pρ x 1 * (f x * ψ x 1)) +
        (∫ x in openSquare z (2 * r), q x 1 * (f x * ψ x 0)) -
        ∫ x in openSquare z (2 * r), q x 0 * (f x * ψ x 1) := by
    rw [← integral_sub ie (iP 0 0), ← integral_sub (isub ie (iP 0 0)) (iP 1 1),
      ← integral_add (isub (isub ie (iP 0 0)) (iP 1 1)) (iK 0 1),
      ← integral_sub (iadd (isub (isub ie (iP 0 0)) (iP 1 1)) (iK 0 1)) (iK 1 0)]
    refine integral_congr_ae ?_
    filter_upwards [hw, ae_restrict_of_ae_restrict_of_subset hQU hcur] with x h1 h2
    have h3 : ⟪ψ x, β x⟫ * w x = f x * ⟪ψ x, ρ x • β x⟫ := by
      rw [h1, inner_smul_right]; ring
    rw [h3, h2, inner_sub_right, inner_sub_right, real_inner_comm (rot (q x)), Spaces.inner_rot]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring
  have step2 : (∫ x in openSquare z (2 * r), ⟪flux ρ (-k) p x, ψ x⟫) +
      (∫ x in openSquare z (2 * r), f x * divergence ψ x) +
      r ^ 2 * (∫ x in openSquare z (2 * r), divergence e x * (f x * divergence ψ x)) +
      r ^ 2 * (∫ x in openSquare z (2 * r), curl e x * (f x * curl ψ x)) =
      (∫ x in openSquare z (2 * r), ρ x * (f x • ∇ (fun y => ψ y 0) x + ψ x 0 • p x) 0) +
      (∫ x in openSquare z (2 * r), ρ x * (f x • ∇ (fun y => ψ y 1) x + ψ x 1 • p x) 1) -
      (∫ x in openSquare z (2 * r), k x * (f x • ∇ (fun y => ψ y 0) x + ψ x 0 • p x) 1) +
      ∫ x in openSquare z (2 * r), k x * (f x • ∇ (fun y => ψ y 1) x + ψ x 1 • p x) 0 := by
    have iv : Integrable (fun x => f x * divergence ψ x)
        (volume.restrict (openSquare z (2 * r))) :=
      isH10_integrable hf.memLp (hd.contDiff.continuous.memLp_of_hasCompactSupport hd.compact)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ifl iv,
      ← integral_add (iadd ifl iv) (iD.const_mul _),
      ← integral_add (iadd (iadd ifl iv) (iD.const_mul _)) (iC.const_mul _),
      ← integral_add (jP 0 0) (jP 1 1), ← integral_sub (iadd (jP 0 0) (jP 1 1)) (jK 0 1),
      ← integral_add (isub (iadd (jP 0 0) (jP 1 1)) (jK 0 1)) (jK 1 0)]
    refine setIntegral_congr_fun hO.measurableSet fun x hx => ?_
    have h1 := hg.divergence_eq x (hQU hx)
    have h2 := hg.curl_eq x (hQU hx)
    have h3 : ∀ i j : Fin 2, ∇ (fun y => ψ y i) x j =
        fderiv ℝ ψ x (EuclideanSpace.single j 1) i := fun i j => by
      rw [Spaces.gradient_apply, fderiv_component (hψ.differentiable one_ne_zero x)]
    simp only [flux, Pi.neg_apply, neg_smul, sub_neg_eq_add, inner_add_left, inner_smul_left,
      conj_trivial, Spaces.inner_rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h3]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simp only [divergence, curl] at h1 h2 ⊢
    linear_combination (f x * (fderiv ℝ ψ x (EuclideanSpace.single 0 1) 0 +
      fderiv ℝ ψ x (EuclideanSpace.single 1 1) 1)) * h1 +
      (f x * (fderiv ℝ ψ x (EuclideanSpace.single 0 1) 1 -
        fderiv ℝ ψ x (EuclideanSpace.single 1 1) 0)) * h2
  rw [hP 0 0, hP 1 1, hK 0 1, hK 1 0, eD, eC] at step2
  rw [step1]
  linarith

/-- The two terms with the derivatives of `ψ` of the second order; `e'` is `e` or `J e`. -/
theorem exists_second_le : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (r B : ℝ) (e' p : Plane → Plane)
    (f g : Plane → ℝ), 0 < r → 0 ≤ B → HBound z (2 * r) r⁻¹ e' →
    ContinuousOn e' (openSquare z (2 * r)) → IsDeriv z r g → IsH1 (openSquare z (2 * r)) f p →
    avgNorm 2 z (2 * r) f ≤ ENNReal.ofReal B →
    ENNReal.ofReal (2 * r) * negNorm (1 / 10) z (2 * r) p ≤ ENNReal.ofReal B →
    r ^ 2 * |∫ x in openSquare z (2 * r), ⟪e' x, f x • ∇ g x + g x • p x⟫| ≤ C * r * B := by
  obtain ⟨C, hC, h⟩ := exists_pairing_le
  refine ⟨8 + 16 * C, by positivity, fun z r B e' p f g hr hB he hec hg hf hfB hpB => ?_⟩
  have hl : 0 < 2 * r := by linarith
  have hO := Spaces.isOpen_openSquare z (2 * r)
  have hgc : Continuous (∇ g) := (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hg.contDiff.continuous_fderiv one_ne_zero)
  have h1 := h z (2 * r) _ B hl (by positivity) hB p _ (HBound.smul (by positivity)
    (by positivity) hl (HBound.of_fderiv (z := z) hr (by positivity)
      (hg.contDiff.differentiable one_ne_zero) hg.le hg.fderiv_le) he) hpB
  have hc2 : ContinuousOn (fun x => ⟪e' x, ∇ g x⟫) (openSquare z (2 * r)) :=
    hec.inner hgc.continuousOn
  have h2 := abs_integral_mul_le (S := r⁻¹ * (2 / r / r)) hl (by positivity) hB hf.memLp hc2
    (fun x hx => (abs_real_inner_le_norm _ _).trans (mul_le_mul (he.1 x hx) (by
      have := hg.fderiv_le x
      rwa [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ Plane).symm] at this)
      (norm_nonneg _) (by positivity))) hfB
  have he2 : MemLp e' 2 (volume.restrict (openSquare z (2 * r))) := by
    have := Spaces.isFiniteMeasure_openSquare z (2 * r)
    exact MemLp.of_bound (hec.aestronglyMeasurable hO.measurableSet) r⁻¹
      ((ae_restrict_mem hO.measurableSet).mono he.1)
  have hH := Comparison.isH10_mul hO hf hg.contDiff hg.compact hg.support
  have e1 : ∫ x in openSquare z (2 * r), ⟪e' x, f x • ∇ g x + g x • p x⟫ =
      (∫ x in openSquare z (2 * r), f x * ⟪e' x, ∇ g x⟫) +
        ∫ x in openSquare z (2 * r), ⟪p x, g x • e' x⟫ := by
    have i0 := Norms.integrable_inner he2 hH.gradMemLp
    obtain ⟨A, hA⟩ := hgc.bounded_above_of_compact_support
      (hg.compact.of_isClosed_subset (isClosed_tsupport _) tsupport_gradient_subset)
    have m : MemLp (fun x => ⟪e' x, ∇ g x⟫) 2 (volume.restrict (openSquare z (2 * r))) := by
      have := Spaces.isFiniteMeasure_openSquare z (2 * r)
      refine MemLp.of_bound (hc2.aestronglyMeasurable hO.measurableSet) (r⁻¹ * A)
        ((ae_restrict_mem hO.measurableSet).mono fun x hx => ?_)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (he.1 x hx) (hA x) (norm_nonneg _)
        (by positivity))
    have i1 := isH10_integrable hf.memLp m
    have i2 : Integrable (fun x => ⟪p x, g x • e' x⟫)
        (volume.restrict (openSquare z (2 * r))) := by
      refine (i0.sub i1).congr (.of_forall fun x => ?_)
      simp only [Pi.sub_apply, inner_add_right, inner_smul_right, real_inner_comm (p x)]
      ring
    rw [← integral_add i1 i2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_add_right, inner_smul_right, real_inner_comm (p x)]
  rw [e1]
  calc _ ≤ r ^ 2 * ((2 * r) ^ 2 * (r⁻¹ * (2 / r / r) * B) +
        C * (2 * r) * (2 * (2 * (2 / r) * r⁻¹)) * B) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h2 h1)) (by positivity)
    _ = _ := by field_simp; ring

/-- The bound of the terms of `integral_drift`. -/
theorem abs_integral_drift_le : ∃ C : ℝ, 0 < C ∧ ∀ (U : Set Plane) (z : Plane) (r B : ℝ)
    (ρ k f w : Plane → ℝ) (β e p ψ : Plane → Plane), 0 < r → 0 ≤ B → IsOpen U →
    closure (openSquare z (2 * r)) ⊆ U → IsLocalGauge U r β ρ k e →
    IsH1 (openSquare z (2 * r)) f p →
    (∀ᵐ x ∂volume.restrict (openSquare z (2 * r)), w x = ρ x * f x) → HBound z (2 * r) r⁻¹ e →
    ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ openSquare z (2 * r) →
    (∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ (r ^ j)⁻¹) →
    avgNorm 2 z (2 * r) f ≤ ENNReal.ofReal B →
    ENNReal.ofReal (2 * r) * negNorm (1 / 10) z (2 * r) p ≤ ENNReal.ofReal B →
    ENNReal.ofReal (2 * r) * negNorm (1 / 10) z (2 * r) (flux ρ (-k) p) ≤ ENNReal.ofReal B →
    |∫ x in openSquare z (2 * r), ⟪ψ x, β x⟫ * w x| ≤ C * r * B := by
  obtain ⟨C, hC, h⟩ := exists_pairing_le
  obtain ⟨C', hC', h'⟩ := exists_second_le
  refine ⟨12 + 4 * C + 2 * C', by positivity, fun U z r B ρ k f w β e p ψ hr hB hU hQ hg hf hw he
    hψ hc hs hb hfB hpB hflB => ?_⟩
  have hl : 0 < 2 * r := by linarith
  have hQU := subset_closure.trans hQ
  have hec := hg.contDiffOn.continuousOn.mono hQU
  obtain ⟨hd, hcu⟩ := isDeriv_divergence_curl hψ hc hs hb
  have hψ0 : ∀ x, ‖ψ x‖ ≤ 1 := fun x => by simpa using hb 0 (by norm_num) x
  have hψ1 : ∀ x, ‖fderiv ℝ ψ x‖ ≤ 1 / r := fun x => by
    simpa [norm_iteratedFDeriv_one] using hb 1 (by norm_num) x
  have hψc : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have h1 := h z (2 * r) _ B hl (by positivity) hB _ ψ (HBound.of_fderiv (z := z) hr zero_le_one
    (hψc.differentiable one_ne_zero) hψ0 hψ1) hflB
  have h2 := abs_integral_mul_le (S := 1 * r⁻¹) hl (by positivity) hB hf.memLp
    (hψ.continuous.continuousOn.inner hec) (fun x hx => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hψ0 x) (he.1 x hx) (norm_nonneg _) zero_le_one)) hfB
  have h3 := abs_integral_mul_le (S := 2 / r) hl (by positivity) hB hf.memLp
    hd.contDiff.continuous.continuousOn (fun x _ => hd.le x) hfB
  have h4 := h' z r B e p f _ hr hB he hec hd hf hfB hpB
  have her : HBound z (2 * r) r⁻¹ fun x => rot (e x) := by
    refine ⟨fun x hx => by rw [Spaces.norm_rot]; exact he.1 x hx, fun x hx y hy => ?_⟩
    rw [← Spaces.rot_sub, Spaces.norm_rot]
    exact he.2 x hx y hy
  have h5 := h' z r B _ p f _ hr hB her (Spaces.continuous_rot.comp_continuousOn hec) hcu hf hfB hpB
  rw [integral_drift hU hQ hg hf hw hψc hc hs hd hcu]
  have h6 : (2 * r) ^ 2 * (1 * r⁻¹ * B) = 4 * r * B := by field_simp; ring
  have h7 : (2 * r) ^ 2 * (2 / r * B) = 8 * r * B := by field_simp; ring
  rw [h6] at h2
  rw [h7] at h3
  have h8 : ∀ a b c d g : ℝ, |a + b + c - r ^ 2 * d + r ^ 2 * g| ≤
      |a| + |b| + |c| + r ^ 2 * |d| + r ^ 2 * |g| := fun a b c d g => by
    have hr2 : 0 ≤ r ^ 2 := by positivity
    have e1 : r ^ 2 * |d| = |r ^ 2 * d| := by rw [abs_mul, abs_of_nonneg hr2]
    have e2 : r ^ 2 * |g| = |r ^ 2 * g| := by rw [abs_mul, abs_of_nonneg hr2]
    rw [e1, e2]
    refine (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left
      (abs_add_three _ _ _) _)) _)
  refine (h8 _ _ _ _ _).trans ?_
  linarith

end Lines

open Lines

theorem TK.WeightedDrift.proof_of (hG : Good.GaugeAdjoint.Stmt) (hI : TK.Interior.Stmt) :
    TK.WeightedDrift.Stmt := by
  obtain ⟨C₁, hC₁, h₁⟩ := hI 1
  obtain ⟨C₂, hC₂, h₂⟩ := abs_integral_drift_le
  obtain ⟨C₃, hC₃, h₃⟩ :=
    TK.PosOfDecay.proof (1 / 10) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C₂ * ((1 + 6 * C₁) * (1 + C₃)), by positivity, fun z η r σ θ lam b e ρ k hr hb hb1 hσ hθ
    hg hE he w f pw p hw hf hwf hsol ψ hψ hc hs hψb => ?_⟩
  have h2r : 0 < 2 * r := by linarith
  have h3r : 0 < 3 * r := by linarith
  have hO := Spaces.isOpen_openSquare z (3 * r)
  have hQ : closure (openSquare z (2 * r)) ⊆ openSquare z (3 * r) :=
    Norms.closure_square_subset z (by linarith)
  have hQU := subset_closure.trans hQ
  have hfQ := hf z (2 * r) hQ
  rcases eq_or_ne (avgNorm 2 z (3 * r) f) ∞ with htop | htop
  · rw [htop, top_add, ENNReal.mul_top (by simpa using by positivity)]
    exact le_top
  set F := (avgNorm 2 z (3 * r) f).toReal with hF
  have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
  have hFe : avgNorm 2 z (3 * r) f = ENNReal.ofReal F := (ENNReal.ofReal_toReal htop).symm
  set M := (1 + C₃) * (F + |lam|) with hM
  have hM0 : 0 ≤ M := by positivity
  have hlamM : |lam| ≤ M := by nlinarith [abs_nonneg lam]
  -- the interior estimate for `f - λ`
  have hpert := TK.Ratio.proof_of hG _ η r (θ * (r ^ 2)⁻¹) lam b e ρ k hO hr hb hb1 hg w f pw p
    hw hf hwf (by simpa only [mul_right_comm] using hsol)
  have hθr : r ^ 2 * (θ * (r ^ 2)⁻¹) = θ := by field_simp
  rw [hθr] at hpert
  have he1 : ENNReal.ofReal r * holderNorm (1 / 8) z (3 * r) e ≤ ENNReal.ofReal 1 := by
    simpa using he
  have hprob := Norms.isProbabilityMeasure_squareMeasure (z := z) h3r
  have hfm : AEStronglyMeasurable f (squareMeasure z (3 * r)) := by
    by_contra h
    exact htop (eLpNorm_of_not_aestronglyMeasurable h)
  have hdata : avgNorm 2 z (3 * r) (fun x => f x - lam) + ENNReal.ofReal r *
      posNorm (1 / 10) z (3 * r) (fun x => ((1 - θ) * lam) • e x) ≤ ENNReal.ofReal M := by
    have a1 : avgNorm 2 z (3 * r) (fun x => f x - lam) ≤ ENNReal.ofReal (F + |lam|) := by
      rw [ENNReal.ofReal_add hF0 (abs_nonneg _), ← hFe]
      refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add_right ?_ _)
      rw [eLpNorm_const _ (by norm_num) (NeZero.ne _)]
      simp [← Real.norm_eq_abs, ofReal_norm]
    have a2 : ENNReal.ofReal r * posNorm (1 / 10) z (3 * r) (fun x => ((1 - θ) * lam) • e x) ≤
        ENNReal.ofReal (C₃ * |lam|) := by
      rw [Norms.posNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_mul]
      have a3 : |1 - θ| ≤ 1 := abs_le.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      calc _ ≤ ENNReal.ofReal r * (ENNReal.ofReal |lam| *
            (ENNReal.ofReal C₃ * holderNorm (1 / 8) z (3 * r) e)) := by
            refine mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
              (h₃ Plane z (3 * r) h3r e).2) _
            nlinarith [abs_nonneg lam]
        _ = ENNReal.ofReal |lam| * ENNReal.ofReal C₃ *
            (ENNReal.ofReal r * holderNorm (1 / 8) z (3 * r) e) := by ring
        _ ≤ ENNReal.ofReal |lam| * ENNReal.ofReal C₃ * 1 := mul_le_mul_right he _
        _ = _ := by rw [mul_one, mul_comm, ENNReal.ofReal_mul hC₃.le]
    refine (add_le_add a1 a2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [abs_nonneg lam]
  have hflam : IsH1Loc (openSquare z (3 * r)) (fun x => f x - lam) p := fun y l h => by
    have := Spaces.isFiniteMeasure_openSquare y l
    exact ((hf y l h).sub (IsH1.const lam)).congr_ae (.of_forall fun _ => rfl)
      (.of_forall fun _ => sub_zero _)
  obtain ⟨b1, b2⟩ := h₁ z r σ 1 ρ (-k) e hr hg.isCoeff.neg hσ zero_le_one le_rfl
    (by rw [Coarse.excess_neg]; simpa using hE) he1 (1 - θ) θ (-(θ * (r ^ 2)⁻¹))
    (abs_le.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
    (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    (by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hθ.1 (by positivity)), mul_assoc,
        inv_mul_cancel₀ (by positivity)]
      linarith [hθ.2]) _ _ p M hM0 hflam hpert hdata
  have b3 : funNorm (1 / 10) z (2 * r) (fun x => f x - lam) p ≤ ENNReal.ofReal (C₁ * M) :=
    (le_add_self.trans le_self_add).trans b1
  have hCM : 0 ≤ C₁ * M := by positivity
  set B := (1 + 6 * C₁) * M with hB
  have hB0 : 0 ≤ B := by positivity
  have hprob2 := Norms.isProbabilityMeasure_squareMeasure (z := z) h2r
  have c1 : avgNorm 2 z (2 * r) f ≤ ENNReal.ofReal B := by
    have d1 : f = fun x => (f x - lam) + lam := by funext x; ring
    have d2 : avgNorm 2 z (2 * r) f ≤ avgNorm 2 z (2 * r) (fun x => f x - lam) +
        ENNReal.ofReal |lam| := by
      conv_lhs => rw [d1]
      refine (eLpNorm_add_le (by norm_num)).trans (add_le_add_right ?_ _)
      rw [eLpNorm_const _ (by norm_num) (NeZero.ne _)]
      simp [← Real.norm_eq_abs, ofReal_norm]
    refine (d2.trans (add_le_add_left (le_self_add.trans b3) _)).trans ?_
    rw [← ENNReal.ofReal_add hCM (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by rw [hB]; linarith)
  have c2' : ENNReal.ofReal (2 * r) * negNorm (1 / 10) z (2 * r) p ≤ ENNReal.ofReal (C₁ * M) :=
    le_add_self.trans b3
  have c2 : ENNReal.ofReal (2 * r) * negNorm (1 / 10) z (2 * r) p ≤ ENNReal.ofReal B :=
    c2'.trans (ENNReal.ofReal_le_ofReal (by rw [hB]; linarith))
  have c3 : ENNReal.ofReal (2 * r) * negNorm (1 / 10) z (2 * r) (flux ρ (-k) p) ≤
      ENNReal.ofReal B := by
    have m1 := (hg.isCoeff.mono hQU).neg.memLp_flux hfQ.gradMemLp
    have m2 : MemLp (fun x => σ • p x) 2 (volume.restrict (openSquare z (2 * r))) :=
      hfQ.gradMemLp.const_smul σ
    have d1 : flux ρ (-k) p = fun x => (flux ρ (-k) p x - σ • p x) + σ • p x := by
      funext x; rw [sub_add_cancel]
    have d2 : negNorm (1 / 10) z (2 * r) (flux ρ (-k) p) ≤
        negNorm (1 / 10) z (2 * r) (fun x => flux ρ (-k) p x - σ • p x) +
          ENNReal.ofReal 2 * negNorm (1 / 10) z (2 * r) p := by
      conv_lhs => rw [d1]
      refine (Norms.negNorm_add_le _ (m1.sub m2) m2).trans (add_le_add_right
        ((Norms.negNorm_const_smul_le h2r _ σ p).trans (mul_le_mul_left ?_ _)) _)
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by linarith [hσ.1])]
      exact ENNReal.ofReal_le_ofReal hσ.2
    calc _ ≤ ENNReal.ofReal (2 * r) * (negNorm (1 / 10) z (2 * r)
            (fun x => flux ρ (-k) p x - σ • p x) +
          ENNReal.ofReal 2 * negNorm (1 / 10) z (2 * r) p) := mul_le_mul_right d2 _
      _ = ENNReal.ofReal 2 * (ENNReal.ofReal r * negNorm (1 / 10) z (2 * r)
            (fun x => flux ρ (-k) p x - σ • p x)) +
          ENNReal.ofReal 2 * (ENNReal.ofReal (2 * r) * negNorm (1 / 10) z (2 * r) p) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (C₁ * 1 * M) +
          ENNReal.ofReal 2 * ENNReal.ofReal (C₁ * M) :=
          add_le_add (mul_le_mul_right b2 _) (mul_le_mul_right c2' _)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by rw [hB]; linarith)
  have heB : HBound z (2 * r) r⁻¹ e := by
    have d1 : holderNorm (1 / 8) z (2 * r) e ≤ ENNReal.ofReal r⁻¹ := by
      refine (Norms.holderNorm_restrict (by norm_num) h2r.le (by linarith) hQU e).trans ?_
      rw [ENNReal.ofReal_inv_of_pos hr]
      exact ENNReal.le_inv_iff_mul_le.2 (by rwa [mul_comm])
    exact Norms.holderNorm_bounds h2r (by positivity) d1
  have hfin := h₂ _ z r B ρ k f w _ e p ψ hr hB0 hO hQ hg hfQ
    (ae_restrict_of_ae_restrict_of_subset hQU hwf) heB hψ hc hs hψb c1 c2 c3
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at hfin
  · rw [hFe, ← ENNReal.ofReal_add hF0 (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hr]
    refine hfin.trans_eq ?_
    rw [hB, hM]
    ring
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]
    simp

end PlanarDrift
