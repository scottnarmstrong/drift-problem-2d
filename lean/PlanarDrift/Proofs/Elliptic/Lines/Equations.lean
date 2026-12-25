module

public import PlanarDrift.Proofs.Elliptic.Lines.Density
public import PlanarDrift.Statements.Good.Gauge
public import PlanarDrift.Statements.Elliptic.Norms

/-! Targets `TK.Primal`, `TK.Ratio`, `TK.SourceField`, §§6.1–6.2: the equations (6.3) and
(6.4) from the identities (6.1) and (6.2), first in squares, and additional
sources as the divergence of a field. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace Lines

variable {U : Set Plane}

lemma isH1Loc_mono {V : Set Plane} (h : V ⊆ U) {u : Plane → ℝ} {p : Plane → Plane}
    (hu : IsH1Loc U u p) : IsH1Loc V u p := fun z l hQ => hu z l (hQ.trans h)

/-- An integral which contains a test function of a smaller set. -/
lemma setIntegral_test {V : Set Plane} (hU : IsOpen U) (hVU : V ⊆ U) {φ : Plane → ℝ}
    (hφ : IsTest V φ) {F : Plane → ℝ} (hF : ∀ x, φ x = 0 → ∇ φ x = 0 → F x = 0) :
    ∫ x in V, F x = ∫ x in U, F x :=
  (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU fun x hx =>
    hF x (hφ.eq_zero_of_notMem hx.2) (hφ.gradient_eq_zero_of_notMem hx.2)).symm

/-- Sums of integrable functions, written pointwise. -/
lemma iadd {μ : Measure Plane} {f g : Plane → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

lemma isub {μ : Measure Plane} {f g : Plane → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

/-- Two integrals agree if the integral of the difference is zero. -/
lemma integral_eq_of_sub {μ : Measure Plane} {L R D : Plane → ℝ} (hL : Integrable L μ)
    (hR : Integrable R μ) (hD : ∀ x, L x - R x = D x) (h : ∫ x, D x ∂μ = 0) :
    ∫ x, L x ∂μ = ∫ x, R x ∂μ := by
  rw [← sub_eq_zero, ← integral_sub hL hR, ← h]
  exact integral_congr_ae (.of_forall hD)

end Lines

open Lines

theorem TK.Primal.proof_of (hG : Good.GaugePrimal.Stmt) : TK.Primal.Stmt := by
  intro U η r θ b e ρ k hU hr hb hb1 hg f q p pq hf hq hsol
  have hec := hg.contDiffOn.continuousOn
  obtain ⟨hf2, hp2⟩ := hf.l2Loc hU
  obtain ⟨hq2, hpq2⟩ := hq.l2Loc hU
  have hfl := l2Loc_flux hg.isCoeff hp2
  have hfe := hf2.smul_continuousOn hec
  have hqe := hq2.smul_continuousOn hec
  have hep := hp2.inner_continuousOn hec
  have hepq := hpq2.inner_continuousOn hec
  have hA := ((hep.const_mul (r ^ 2 * θ - 1)).add (hf2.const_mul (-θ))).add
    (hq2.sub (hepq.const_mul (r ^ 2)))
  have hS := (hfe.const_smul (-(r ^ 2 * θ))).add (hqe.const_smul (r ^ 2))
  have key : WeakEq U (fun x => -1 * ((r ^ 2 * θ - 1) * ⟪e x, p x⟫ + -θ * f x +
      (q x - r ^ 2 * ⟪e x, pq x⟫)))
      (fun x => flux ρ k p x + (-(r ^ 2 * θ) • f x • e x + r ^ 2 • q x • e x)) := by
    refine WeakEq.of_squares hU (hA.const_mul (-1)) (hfl.add hS) ?_
    intro z l _ hQ χ hχ
    have hO := Spaces.isOpen_openSquare z l
    have hQU := subset_closure.trans hQ
    have hg' := isLocalGauge_mono hO hQU hg
    have hfQ := hf z l hQ
    have hqQ := hq z l hQ
    have hF : IsH1 (openSquare z l) (fun x => q x - θ * f x) (fun x => pq x - θ • p x) :=
      hqQ.sub (hfQ.const_smul θ)
    have h1 : IsWeakDriftSol (openSquare z l) η b 0 (fun x => q x - θ * f x) f p := by
      intro φ hφ
      have h2 := hsol φ (hφ.mono hQU)
      rw [← setIntegral_test hU hQU hφ, ← setIntegral_test hU hQU hφ] at h2
      · have i1 : Integrable (fun x => θ * (f x * φ x)) (volume.restrict (openSquare z l)) :=
          (integrable_test (L2Loc.of_memLp hfQ.memLp) hφ).const_mul θ
        have i2 := integrable_test (L2Loc.of_memLp hqQ.memLp) hφ
        have i3 : Integrable (fun x => ⟪p x, ∇ φ x⟫ + (η * ⟪b x, p x⟫ + θ * f x) * φ x)
            (volume.restrict (openSquare z l)) := by
          have hbp : L2Loc (openSquare z l) fun x => ⟪b x, p x⟫ := by
            refine L2Loc.of_memLp (hfQ.gradMemLp.of_le_mul (c := 1)
              (hb.aestronglyMeasurable.inner hfQ.gradMemLp.aestronglyMeasurable)
              (.of_forall fun x => (norm_inner_le_norm _ _).trans ?_))
            exact mul_le_mul_of_nonneg_right (hb1 x) (norm_nonneg _)
          exact (integrable_grad_test (L2Loc.of_memLp hfQ.gradMemLp) hφ).add
            (integrable_test ((hbp.const_mul η).add ((L2Loc.of_memLp hfQ.memLp).const_mul θ)) hφ)
        have e1 : ∀ x, ⟪p x, ∇ φ x⟫ + (η * ⟪b x, p x⟫ + 0 * f x) * φ x =
            ⟪p x, ∇ φ x⟫ + (η * ⟪b x, p x⟫ + θ * f x) * φ x - θ * (f x * φ x) := fun x => by ring
        have e2 : ∀ x, (q x - θ * f x) * φ x = q x * φ x - θ * (f x * φ x) := fun x => by ring
        simp only [e1, e2]
        rw [integral_sub i3 i1, integral_sub i2 i1, h2]
      · intro x h3 _; simp [h3]
      · intro x h3 h4; simp [h3, h4]
    have h2 := (hG _ η b ρ k e r hO hb hb1 hr hg' f _ p
      (isH1Loc_mono hQU hf) hF.memLp).1 h1 χ hχ
    have h3 := TK.Density.proof _ r _ e ρ k hO hg' _ _ (isH1Loc_mono (U := U) hQU
      fun z l h => (hq z l h).sub ((hf z l h).const_smul θ)) χ hχ
    have hlQ : ∀ {A : Plane → ℝ}, L2Loc U A → L2Loc (openSquare z l) A := fun h =>
      .of_memLp (h.square hQ)
    have hvQ : ∀ {A : Plane → Plane}, L2Loc U A → L2Loc (openSquare z l) A := fun h =>
      .of_memLp (h.square hQ)
    have i1 := integrable_grad_test (hvQ hfl) hχ
    have i2 := integrable_test (hlQ (l2Loc_rho_mul hg.isCoeff (hq2.sub (hf2.const_mul θ)))) hχ
    have i3 := integrable_test (hlQ hep) hχ
    have i4 := integrable_test (hlQ hA) hχ
    have i5 := integrable_grad_test (hvQ hS) hχ
    have h2' : ∫ x in openSquare z l, ⟪flux ρ k p x, ∇ χ x⟫ =
        (∫ x in openSquare z l, ρ x * (q x - θ * f x) * χ x) -
          ∫ x in openSquare z l, ⟪e x, p x⟫ * χ x := by
      rw [h2, ← integral_sub i2 i3]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Pi.zero_apply, inner_zero_left]
      ring
    have h3' : (∫ x in openSquare z l, ρ x * (q x - θ * f x) * χ x) =
        (∫ x in openSquare z l, ((r ^ 2 * θ - 1) * ⟪e x, p x⟫ + -θ * f x +
          (q x - r ^ 2 * ⟪e x, pq x⟫)) * χ x) + (∫ x in openSquare z l, ⟪e x, p x⟫ * χ x) -
        ∫ x in openSquare z l, ⟪-(r ^ 2 * θ) • f x • e x + r ^ 2 • q x • e x, ∇ χ x⟫ := by
      rw [← integral_add i4 i3, ← integral_sub (iadd i4 i3) i5]
      refine h3.trans (integral_congr_ae (.of_forall fun x => ?_))
      simp only [Pi.sub_apply, Pi.smul_apply, inner_add_left, inner_smul_left, inner_sub_right,
        inner_smul_right, conj_trivial]
      ring
    have e1 : ∀ x, -1 * ((r ^ 2 * θ - 1) * ⟪e x, p x⟫ + -θ * f x +
        (q x - r ^ 2 * ⟪e x, pq x⟫)) * χ x + ⟪flux ρ k p x +
          (-(r ^ 2 * θ) • f x • e x + r ^ 2 • q x • e x), ∇ χ x⟫ =
        ⟪flux ρ k p x, ∇ χ x⟫ + ⟪-(r ^ 2 * θ) • f x • e x + r ^ 2 • q x • e x, ∇ χ x⟫ -
          ((r ^ 2 * θ - 1) * ⟪e x, p x⟫ + -θ * f x + (q x - r ^ 2 * ⟪e x, pq x⟫)) * χ x :=
      fun x => by rw [inner_add_left]; ring
    simp only [e1]
    rw [integral_sub (iadd i1 i5) i4, integral_add i1 i5, h2', h3']
    ring
  intro φ hφ
  refine integral_eq_of_sub (integrable_grad_test hfl hφ)
    (((integrable_test hA hφ).sub (integrable_grad_test hS hφ)).congr
      (.of_forall fun x => ?_)) (fun x => ?_) (key φ hφ)
  · simp only [Pi.sub_apply, mul_smul]
  · simp only [mul_smul, inner_add_left]
    ring

theorem TK.Ratio.proof_of (hG : Good.GaugeAdjoint.Stmt) : TK.Ratio.Stmt := by
  intro U η r θ lam b e ρ k hU hr hb hb1 hg w f pw p hw hf hwf hsol
  have hec := hg.contDiffOn.continuousOn
  obtain ⟨hf2, hp2⟩ := hf.l2Loc hU
  have hfl := l2Loc_flux hg.isCoeff.neg hp2
  have hfe := hf2.smul_continuousOn hec
  have hep := hp2.inner_continuousOn hec
  have hone : L2Loc U fun _ => (1 : ℝ) := .of_continuousOn continuousOn_const
  have hA : L2Loc U fun x => r ^ 2 * θ * ⟪e x, p x⟫ + (-θ * f x + θ * lam * 1) :=
    (hep.const_mul (r ^ 2 * θ)).add ((hf2.const_mul (-θ)).add (hone.const_mul (θ * lam)))
  have hS := hfe.const_smul (1 - r ^ 2 * θ)
  have key : WeakEq U (fun x => -1 * (r ^ 2 * θ * ⟪e x, p x⟫ + (-θ * f x + θ * lam * 1)))
      (fun x => flux ρ (-k) p x + (1 - r ^ 2 * θ) • f x • e x) := by
    refine WeakEq.of_squares hU (hA.const_mul (-1)) (hfl.add hS) ?_
    intro z l _ hQ χ hχ
    have hO := Spaces.isOpen_openSquare z l
    have hQU := subset_closure.trans hQ
    have hg' := isLocalGauge_mono hO hQU hg
    have h1 : IsWeakAdjointSol (openSquare z l) η b θ (fun _ => θ * lam) w pw := by
      intro φ hφ
      have h2 := hsol φ (hφ.mono hQU)
      rwa [← setIntegral_test hU hQU hφ, ← setIntegral_test hU hQU hφ] at h2
      · intro x h3 _; simp [h3]
      · intro x h3 h4; simp [h3, h4]
    have h2 := (hG _ η b ρ k e r hO hb hb1 hr hg' θ w f _ pw p (isH1Loc_mono hQU hw)
      (isH1Loc_mono hQU hf) (ae_restrict_of_ae_restrict_of_subset hQU hwf)
      (by simpa only [mul_one] using (hone.const_mul (θ * lam)).square hQ)).1 h1 χ hχ
    have h3 := TK.Density.proof _ r _ e ρ k hO hg' _ _ (isH1Loc_mono (U := U) hQU hf) χ hχ
    have hlQ : ∀ {A : Plane → ℝ}, L2Loc U A → L2Loc (openSquare z l) A := fun h =>
      .of_memLp (h.square hQ)
    have hvQ : ∀ {A : Plane → Plane}, L2Loc U A → L2Loc (openSquare z l) A := fun h =>
      .of_memLp (h.square hQ)
    have i1 := integrable_grad_test (hvQ hfl) hχ
    have i2 := (integrable_test (hlQ (l2Loc_rho_mul hg.isCoeff hf2)) hχ).const_mul θ
    have i3 := integrable_grad_test (hvQ hfe) hχ
    have i4 := integrable_test (hlQ hA) hχ
    have i6 := (integrable_test (hlQ hone) hχ).const_mul (θ * lam)
    have h2' : ∫ x in openSquare z l, ⟪flux ρ (-k) p x, ∇ χ x⟫ =
        (∫ x in openSquare z l, θ * lam * (1 * χ x)) -
          θ * (∫ x in openSquare z l, ρ x * f x * χ x) -
          ∫ x in openSquare z l, ⟪f x • e x, ∇ χ x⟫ := by
      rw [h2, ← integral_const_mul, ← integral_sub i6 i2, ← integral_sub (isub i6 i2) i3]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Pi.zero_apply, add_zero]
      ring
    have h3' : θ * (∫ x in openSquare z l, ρ x * f x * χ x) =
        (∫ x in openSquare z l, θ * lam * (1 * χ x)) -
        (∫ x in openSquare z l, (r ^ 2 * θ * ⟪e x, p x⟫ + (-θ * f x + θ * lam * 1)) * χ x) -
        r ^ 2 * θ * ∫ x in openSquare z l, ⟪f x • e x, ∇ χ x⟫ := by
      rw [h3, ← integral_const_mul, ← integral_const_mul (r ^ 2 * θ), ← integral_sub i6 i4,
        ← integral_sub (isub i6 i4) (i3.const_mul _)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [inner_smul_left, conj_trivial]
      ring
    have e1 : ∀ x, -1 * (r ^ 2 * θ * ⟪e x, p x⟫ + (-θ * f x + θ * lam * 1)) * χ x +
        ⟪flux ρ (-k) p x + (1 - r ^ 2 * θ) • f x • e x, ∇ χ x⟫ =
        ⟪flux ρ (-k) p x, ∇ χ x⟫ + (1 - r ^ 2 * θ) * ⟪f x • e x, ∇ χ x⟫ -
          (r ^ 2 * θ * ⟪e x, p x⟫ + (-θ * f x + θ * lam * 1)) * χ x :=
      fun x => by rw [inner_add_left, inner_smul_left, conj_trivial]; ring
    simp only [e1]
    rw [integral_sub (iadd i1 (i3.const_mul _)) i4, integral_add i1 (i3.const_mul _),
      integral_const_mul, h2', h3']
    ring
  intro φ hφ
  refine integral_eq_of_sub (integrable_grad_test hfl hφ)
    (((integrable_test hA hφ).sub (integrable_grad_test hS hφ)).congr
      (.of_forall fun x => ?_)) (fun x => ?_) (key φ hφ)
  · simp only [Pi.sub_apply, inner_add_left, inner_smul_left, conj_trivial]
    ring
  · simp only [inner_add_left, inner_smul_left, conj_trivial]
    ring

theorem TK.SourceField.proof_of (hN : TK.NormsSource.Stmt) : TK.SourceField.Stmt := by
  obtain ⟨C, hC, h⟩ := hN (1 / 10) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun z l Y ρ k e c₁ c₂ c₃ F p h' f hl hY hF hh he hf hsol hs => ?_⟩
  have hO := Spaces.isOpen_openSquare z l
  have hec : ContinuousOn e (openSquare z l) := by
    obtain ⟨-, h2⟩ := Norms.holderNorm_bounds hl ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal he).ge
    intro x hx
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun y hy => h2 y hy x hx) ?_)
    have h3 : Continuous fun y : Plane => (holderNorm (1 / 8) z l e).toReal *
        (‖y - x‖ / l) ^ (1 / 8 : ℝ) :=
      continuous_const.mul ((((continuous_id.sub continuous_const).norm).div_const l).rpow_const
        fun _ => .inr (by norm_num))
    have h4 := (h3.tendsto x).mono_left (nhdsWithin_le_nhds (s := openSquare z l))
    simpa [Real.zero_rpow] using h4
  obtain ⟨hf2, hp2⟩ := hf.l2Loc hO
  obtain ⟨g, hg, hgY, hgE⟩ := h z l Y hl hY (fun x => -F x) h' hF.neg hh (by
    refine le_of_eq_of_le ?_ hs
    congr 1
    funext φ r
    exact integral_congr_ae (.of_forall fun x => by simp only [inner_neg_left]; ring))
  refine ⟨fun x => -g x, ?_, fun φ hφ => ?_⟩
  · have := Norms.posNorm_const_smul (z := z) (l := l) (1 / 10) (-1) g
    simp only [neg_smul, one_smul, enorm_neg, enorm_one, one_mul] at this
    rwa [this]
  · rw [hsol φ hφ]
    have h1 := hgE φ (∇ φ) hφ.isH10
    have i1 := integrable_grad_test (L2Loc.of_memLp hF) hφ
    have i2 := integrable_test (L2Loc.of_memLp hh) hφ
    have i3 := integrable_grad_test (L2Loc.of_memLp hg) hφ
    have i4 := integrable_test (((hp2.inner_continuousOn hec).const_mul c₂).add
      (hf2.const_mul c₃)) hφ
    have i5 := integrable_grad_test ((hf2.const_mul c₁).smul_continuousOn hec) hφ
    have e1 : ∀ x, (c₂ * ⟪e x, p x⟫ + c₃ * f x + h' x) * φ x -
        ⟪(c₁ * f x) • e x + F x, ∇ φ x⟫ = ((c₂ * ⟪e x, p x⟫ + c₃ * f x) * φ x -
          ⟪(c₁ * f x) • e x, ∇ φ x⟫) + (⟪-F x, ∇ φ x⟫ + h' x * φ x) := fun x => by
      rw [inner_add_left, inner_neg_left]; ring
    have e2 : ∀ x, (c₂ * ⟪e x, p x⟫ + c₃ * f x) * φ x -
        ⟪(c₁ * f x) • e x + -g x, ∇ φ x⟫ = ((c₂ * ⟪e x, p x⟫ + c₃ * f x) * φ x -
          ⟪(c₁ * f x) • e x, ∇ φ x⟫) + ⟪g x, ∇ φ x⟫ := fun x => by
      rw [inner_add_left, inner_neg_left]; ring
    simp only [e1, e2]
    rw [integral_add (isub i4 i5) i3, integral_add (isub i4 i5), h1]
    refine (i1.neg.add i2).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.neg_apply, inner_neg_left]

end PlanarDrift
