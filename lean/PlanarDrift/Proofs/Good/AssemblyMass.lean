module

public import PlanarDrift.Proofs.Bg.SpacesNew.Sandwich
public import PlanarDrift.Proofs.Elliptic.SourceApi
public import PlanarDrift.Proofs.Good.AssemblyHarnack
public import PlanarDrift.Statements.Good.Comparison
public import PlanarDrift.Statements.Good.Potentials

/-! Section 8, assembly of Step 2 of the proof of Theorem 8.9, §8.4: Harnack's inequality for
the quotient with a small mass, from the level sets, the potentials and the comparison principle.
The supremum of the paper is replaced by one point: `M = ζ(x)`. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### The form of the quotient -/

/-- The residual of a gauged square is bounded. -/
theorem IsGaugedSquare.memLp_residual {η : ℝ} {b e : Plane → Plane} {ρ k : Plane → ℝ} {σ r δ : ℝ}
    {z : Plane} {l : ℝ} (h : IsGaugedSquare η b ρ k e σ r δ z l) :
    MemLp e ∞ (volume.restrict (openSquare z l)) := by
  have hl := h.side_pos
  have hc : 0 < (1 + (r / l) ^ 2) * l := by positivity
  have hfin : holderNorm (1 / 8) z l e ≠ ∞ := by
    intro htop
    have h1 := h.residual
    rw [htop, ENNReal.mul_top (by simpa using hc)] at h1
    exact absurd h1 (by simp)
  have hm := (Spaces.isOpen_openSquare z l).measurableSet
  refine memLp_top_of_bound (C := (holderNorm (1 / 8) z l e).toReal)
    (h.gauge.contDiffOn.continuousOn.aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [← ENNReal.toReal_ofReal (norm_nonneg (e x)), ofReal_norm]
  refine ENNReal.toReal_mono hfin ?_
  exact (le_biSup (fun x => ‖e x‖ₑ) hx).trans le_self_add

section Form

variable {U : Set Plane} {ρ k ζ ζ' q : Plane → ℝ} {e p p' : Plane → Plane} {θ : ℝ}

theorem memLp_smul_residual (he : MemLp e ∞ (volume.restrict U))
    (hζ : MemLp ζ 2 (volume.restrict U)) :
    MemLp (fun x => ζ x • e x) 2 (volume.restrict U) := hζ.smul (r := 2) he

theorem integrable_inner_test (hp : MemLp p 2 (volume.restrict U)) {φ : Plane → ℝ}
    (hφ : IsTest U φ) : Integrable (fun x => ⟪p x, ∇ φ x⟫) (volume.restrict U) :=
  (hp.norm.integrable_mul (hφ.memLp_gradient 2 _).norm).mono'
    (hp.aestronglyMeasurable.inner (hφ.memLp_gradient 2 _).aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

theorem integrable_mul_test (hq : MemLp q 2 (volume.restrict U)) {φ : Plane → ℝ}
    (hφ : IsTest U φ) : Integrable (fun x => q x * φ x) (volume.restrict U) :=
  hq.integrable_mul (hφ.memLp 2 _)

theorem IsCoeff.memLp_mul (hc : IsCoeff U ρ k) (hζ : MemLp ζ 2 (volume.restrict U)) :
    MemLp (fun x => ρ x * ζ x) 2 (volume.restrict U) := by
  obtain ⟨M, hM, hb⟩ := hc.bounds
  refine hζ.of_le_mul (c := M) (hc.aestronglyMeasurable_rho.mul hζ.aestronglyMeasurable)
    (hb.mono fun x hx => ?_)
  have h0 : 0 < ρ x := (inv_pos.2 hM).trans_le hx.1
  rw [norm_mul, Real.norm_of_nonneg h0.le]
  exact mul_le_mul_of_nonneg_right hx.2.1 (norm_nonneg _)

/-- The integrand of the weak form of the equation of the quotient is integrable. -/
theorem integrable_quotient (hc : IsCoeff U ρ k) (he : MemLp e ∞ (volume.restrict U))
    (hζ : IsH1 U ζ p) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    Integrable (fun x => ⟪flux ρ (-k) p x + ζ x • e x, ∇ φ x⟫ + θ * (ρ x * ζ x) * φ x)
      (volume.restrict U) :=
  (integrable_inner_test ((hc.neg.memLp_flux hζ.gradMemLp).add (memLp_smul_residual he hζ.memLp))
    hφ).add (integrable_mul_test ((hc.memLp_mul hζ.memLp).const_mul θ) hφ)

/-- The equation of the quotient with all terms on one side. -/
theorem isQuotientSol_iff (hc : IsCoeff U ρ k) (he : MemLp e ∞ (volume.restrict U))
    (hζ : IsH1 U ζ p) (hq : MemLp q 2 (volume.restrict U)) :
    IsQuotientSol U ρ k e θ 0 q ζ p ↔ ∀ φ, IsTest U φ →
      ∫ x in U, (⟪flux ρ (-k) p x + ζ x • e x, ∇ φ x⟫ + θ * (ρ x * ζ x) * φ x) =
        ∫ x in U, q x * φ x := by
  refine forall₂_congr fun φ hφ => ?_
  have i1 := integrable_inner_test (hc.neg.memLp_flux hζ.gradMemLp) hφ
  have i2 := integrable_inner_test (memLp_smul_residual he hζ.memLp) hφ
  have i3 := integrable_mul_test ((hc.memLp_mul hζ.memLp).const_mul θ) hφ
  have i4 := integrable_mul_test hq hφ
  have e1 : ∫ x in U, ((q x - θ * (ρ x * ζ x)) * φ x - ⟪ζ x • e x + (0 : Plane → Plane) x, ∇ φ x⟫) =
      (∫ x in U, q x * φ x) - (∫ x in U, θ * (ρ x * ζ x) * φ x) -
        ∫ x in U, ⟪ζ x • e x, ∇ φ x⟫ := by
    have i5 : Integrable (fun x => q x * φ x - θ * (ρ x * ζ x) * φ x) (volume.restrict U) :=
      i4.sub i3
    rw [← integral_sub i4 i3, ← integral_sub i5 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.zero_apply, add_zero]
    ring
  have e2 : ∫ x in U, (⟪flux ρ (-k) p x + ζ x • e x, ∇ φ x⟫ + θ * (ρ x * ζ x) * φ x) =
      (∫ x in U, ⟪flux ρ (-k) p x, ∇ φ x⟫) + (∫ x in U, ⟪ζ x • e x, ∇ φ x⟫) +
        ∫ x in U, θ * (ρ x * ζ x) * φ x := by
    have i5 : Integrable (fun x => ⟪flux ρ (-k) p x, ∇ φ x⟫ + ⟪ζ x • e x, ∇ φ x⟫)
        (volume.restrict U) := i1.add i2
    rw [← integral_add i1 i2, ← integral_add i5 i3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [inner_add_left]
  rw [e1, e2]
  constructor <;> intro h <;> linarith

theorem IsQuotientSol.integral_eq (h : IsQuotientSol U ρ k e θ 0 q ζ p) (hc : IsCoeff U ρ k)
    (he : MemLp e ∞ (volume.restrict U)) (hζ : IsH1 U ζ p) (hq : MemLp q 2 (volume.restrict U))
    {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∫ x in U, (⟪flux ρ (-k) p x + ζ x • e x, ∇ φ x⟫ + θ * (ρ x * ζ x) * φ x) =
      ∫ x in U, q x * φ x := (isQuotientSol_iff hc he hζ hq).1 h φ hφ

theorem flux_sub_const_smul (m : ℝ) (x : Plane) :
    flux ρ k (p - m • p') x = flux ρ k p x - m • flux ρ k p' x := by
  simp only [flux, Pi.sub_apply, Pi.smul_apply, Spaces.rot_sub, Spaces.rot_smul, smul_sub,
    smul_smul, mul_comm m]
  abel

/-- The weak form is linear. -/
theorem integral_quotient_sub (hc : IsCoeff U ρ k) (he : MemLp e ∞ (volume.restrict U))
    (hζ : IsH1 U ζ p) (hζ' : IsH1 U ζ' p') (m : ℝ) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∫ x in U, (⟪flux ρ (-k) (p - m • p') x + (ζ x - m * ζ' x) • e x, ∇ φ x⟫ +
        θ * (ρ x * (ζ x - m * ζ' x)) * φ x) =
      (∫ x in U, (⟪flux ρ (-k) p x + ζ x • e x, ∇ φ x⟫ + θ * (ρ x * ζ x) * φ x)) -
        m * ∫ x in U, (⟪flux ρ (-k) p' x + ζ' x • e x, ∇ φ x⟫ + θ * (ρ x * ζ' x) * φ x) := by
  rw [← integral_const_mul, ← integral_sub (integrable_quotient hc he hζ hφ)
    ((integrable_quotient hc he hζ' hφ).const_mul m)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [flux_sub_const_smul, inner_add_left, inner_sub_left, inner_smul_left, sub_smul,
    mul_smul, RCLike.conj_to_real]
  ring

end Form

/-! ### Continuity and compact sets -/

/-- An inequality almost everywhere between continuous functions holds everywhere. -/
theorem nonneg_of_ae_nonneg {U : Set Plane} (hU : IsOpen U) {g : Plane → ℝ} (hg : ContinuousOn g U)
    (h : ∀ᵐ x ∂volume.restrict U, 0 ≤ g x) : ∀ x ∈ U, 0 ≤ g x := by
  intro x hx
  by_contra hneg
  have ho : IsOpen (U ∩ g ⁻¹' Iio 0) := hg.isOpen_inter_preimage hU isOpen_Iio
  rw [ae_restrict_iff' hU.measurableSet] at h
  refine (ho.measure_pos volume ⟨x, hx, not_le.1 hneg⟩).ne' (measure_mono_null (fun y hy => ?_)
    (ae_iff.1 h))
  simpa using ⟨hy.1, hy.2⟩

/-- A function in `H¹₀(U)` which vanishes near a compact set `T` is in `H¹₀(U \ T)`. -/
theorem IsH10.sdiff_of_eq_zero {U T N : Set Plane} (hUb : Bornology.IsBounded U)
    (hU : IsOpen U) (hT : IsCompact T) (hN : IsOpen N) (hTN : T ⊆ N) {w : Plane → ℝ}
    {q : Plane → Plane} (h : IsH10 U w q) (hw : ∀ x ∈ U ∩ N, w x = 0) :
    ∃ q', IsH10 (U \ T) w q' := by
  have hK : IsCompact (closure U \ N) := hUb.isCompact_closure.diff hN
  obtain ⟨χ, hχ, h1⟩ := Spaces.exists_isTest_one_nhds hK hT.isClosed.isOpen_compl
    fun x hx hxT => hx.2 (hTN hxT)
  have h2 := h.mul_test hχ
  rw [← sdiff_eq] at h2
  refine ⟨_, h2.congr_ae ?_ Filter.EventuallyEq.rfl⟩
  filter_upwards [ae_restrict_mem (hU.sdiff hT.isClosed).measurableSet] with x hx
  by_cases hxN : x ∈ N
  · simp [hw x ⟨hx.1, hxN⟩]
  · simp [(h1 x ⟨subset_closure hx.1, hxN⟩).self_of_nhds]

/-! ### Harnack's inequality with a small mass -/

/-- `u.s8.harnack.mass`, §8.4. -/
theorem Good.HarnackMass.proof_of (hU : Good.UnitSolution.Stmt) (hL : Good.LevelSet.Stmt)
    (hP : Good.PotentialMass.Stmt) (hE : Good.PotentialExists.Stmt)
    (hC : Good.QuotientComparison.Stmt) : Good.HarnackMass.Stmt := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hU⟩ := hU
  obtain ⟨CL, hCL, hL⟩ := hL
  obtain ⟨δ₂, θ₀, c, C₂, hδ₂, hθ₀, hc, hC₂, hP⟩ := hP CL hCL
  refine ⟨min (min δ₁ (1 / (2 * C₁))) δ₂, θ₀, 8 * C₂ / c, by positivity, hθ₀, by positivity,
    fun η b ρ k e σ r δ z l hg hδ θ hθ hθ' ζ p hζ hζc hζ0 hζs x hx y hy => ?_⟩
  have hl := hg.side_pos
  have hδ1 : δ ≤ δ₁ := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδC : C₁ * δ ≤ 1 / 2 := by
    have := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hδ2 : δ ≤ δ₂ := hδ.trans (min_le_right _ _)
  set Q := openSquare z l with hQ
  set V := openSquare z (1 / 2 * l) with hV
  have hQm : MeasurableSet Q := (Spaces.isOpen_openSquare _ _).measurableSet
  have hVo : IsOpen V := Spaces.isOpen_openSquare _ _
  have hVb : Bornology.IsBounded V := Spaces.isBounded_openSquare _ _
  have hVQ : V ⊆ Q := openSquare_mono z (by linarith)
  have h3V : openSquare z (3 / 8 * l) ⊆ V := openSquare_mono z (by linarith)
  have h4V : openSquare z (1 / 4 * l) ⊆ V := openSquare_mono z (by linarith)
  have hgV := hg.gauge.mono hVo hVQ
  have hcV := hgV.isCoeff
  have heV : MemLp e ∞ (volume.restrict V) :=
    hg.memLp_residual.mono_measure (Measure.restrict_mono hVQ le_rfl)
  have hρV : ∀ u ∈ V, 0 < ρ u := fun u hu => hgV.pos hVo hu
  -- the case `ζ x = 0`
  rcases (hζ0 x (h4V hx)).eq_or_lt with h0 | hx0
  · rw [← h0]
    exact mul_nonneg (by positivity) (hζ0 y (h4V hy))
  -- the solution which is one on the boundary
  obtain ⟨ζ₀, p₀, hζ₀c, hζ₀, -, hζ₀s, hζ₀1⟩ := hU η b ρ k e σ r δ z l hg hδ1
  have h1b : ∀ u ∈ V, 1 / 2 ≤ ζ₀ u ∧ ζ₀ u ≤ 3 / 2 := fun u hu => by
    have := abs_le.1 ((hζ₀1 u hu).trans hδC)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hζ₀V : IsH1 V ζ₀ p₀ := IsH1.mono hVo hVQ hζ₀
  have hζ₀sV : IsQuotientSol V ρ k e 0 0 0 ζ₀ p₀ := hζ₀s.mono hQm hVQ
  -- the level set
  set m := ζ x / 2 with hm
  have hm0 : 0 < m := by positivity
  have hF : IsH1 V (fun u => ζ u - m * ζ₀ u) (p - m • p₀) := hζ.sub (hζ₀V.const_smul m)
  obtain ⟨T, f, hT, hTsub, hfb, hf0, hfT, hf1, hfn⟩ := hL η b ρ k e σ r δ z l θ hg hθ
    (fun u => ζ u - m * ζ₀ u) (p - m • p₀) hF
    (hζc.sub ((hζ₀c.mono hVQ).const_mul m)) (by
      intro φ hφ hφ0
      rw [integral_quotient_sub hcV heV hζ hζ₀V m hφ, hζs.integral_eq hcV heV hζ MemLp.zero hφ]
      have h2 := hζ₀sV.integral_eq hcV heV hζ₀V MemLp.zero hφ
      have h3 : 0 ≤ ∫ u in V, (⟪flux ρ (-k) p₀ u + ζ₀ u • e u, ∇ φ u⟫ +
          θ * (ρ u * ζ₀ u) * φ u) := by
        have h4 : ∫ u in V, (⟪flux ρ (-k) p₀ u + ζ₀ u • e u, ∇ φ u⟫ + θ * (ρ u * ζ₀ u) * φ u) =
            (∫ u in V, (⟪flux ρ (-k) p₀ u + ζ₀ u • e u, ∇ φ u⟫ + 0 * (ρ u * ζ₀ u) * φ u)) +
              ∫ u in V, θ * (ρ u * ζ₀ u) * φ u := by
          rw [← integral_add (integrable_quotient hcV heV hζ₀V hφ)
            (integrable_mul_test ((hcV.memLp_mul hζ₀V.memLp).const_mul θ) hφ)]
          simp
        rw [h4, h2]
        simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add]
        refine setIntegral_nonneg hVo.measurableSet fun u hu => ?_
        have := (h1b u hu).1
        have := hρV u hu
        have := hφ0 u
        positivity
      simp only [Pi.zero_apply, zero_mul, integral_zero]
      nlinarith)
    x (subset_closure hx) (by
      have := (h1b x (h4V hx)).2
      simp only [hm]
      nlinarith)
  -- the potential of `f`
  have hTV : T ⊆ V := fun u hu => h3V (hTsub hu).1
  have hfV : MemLp f ∞ (volume.restrict V) := hfb.restrict V
  have := Spaces.isFiniteMeasure_openSquare z (1 / 2 * l)
  have hfV2 : MemLp f 2 (volume.restrict V) := hfV.mono_exponent le_top
  obtain ⟨w, pw, hwc, hw, hws, -⟩ := hE V η b ρ k e r θ hVo hVb hg.eta_pos hg.measurable hg.norm_le
    hg.length_pos hgV heV hθ f hfV
  have hint : CL⁻¹ ≤ ∫ u in openSquare z (3 / 8 * l), f u := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu =>
      hfT u fun h => hu (hTsub h).1, hf1]
    exact inv_le_one_of_one_le₀ hCL
  obtain ⟨hwb, hwc4⟩ := hP η b ρ k e σ r δ z l hg hδ2 θ hθ hθ' f (hfb.restrict _) hf0 hfn hint w pw
    hw hws
  have hw0 := nonneg_of_ae_nonneg hVo hwc (hwb.mono fun u hu => hu.1)
  have hwC : ∀ u ∈ V, w u ≤ C₂ := fun u hu => sub_nonneg.1
    (nonneg_of_ae_nonneg hVo (continuousOn_const.sub hwc)
      (hwb.mono fun u hu => sub_nonneg.2 hu.2) u hu)
  have hwc' : c ≤ w y := sub_nonneg.1
    (nonneg_of_ae_nonneg (Spaces.isOpen_openSquare _ _) ((hwc.mono h4V).sub continuousOn_const)
      (hwc4.mono fun u hu => sub_nonneg.2 hu) y hy)
  -- the comparison outside of `T`
  set κ := ζ x / (8 * C₂) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκC : κ * C₂ = ζ x / 8 := by
    rw [hκ]
    field_simp
  have hTlt : ∀ u ∈ T, κ * w u < ζ u := fun u hu => by
    have h1 : 0 < ζ u - m * ζ₀ u := (hTsub hu).2
    have h2 := (h1b u (hTV hu)).1
    have h3 := mul_le_mul_of_nonneg_left (hwC u (hTV hu)) hκ0.le
    nlinarith
  have hvH : IsH1 V (fun u => ζ u - κ * w u) (p - κ • pw) := hζ.sub (hw.toIsH1.const_smul κ)
  have hvc : ContinuousOn (fun u => ζ u - κ * w u) V := hζc.sub (hwc.const_mul κ)
  set V' := V \ T with hV'
  have hV'o : IsOpen V' := hVo.sdiff hT.isClosed
  have hV'V : V' ⊆ V := sdiff_subset
  have hneg : ∃ q, IsH10 V' (fun u => max (-(ζ u - κ * w u)) 0) q := by
    have h1 : IsH10 V (fun u => max (-(ζ u - κ * w u)) 0) _ :=
      Bg.H10Sandwich.proof V hVo _ (fun u => κ * w u) _ _ (hvH.neg.posPart hVo)
        (hw.const_smul κ) (by
        filter_upwards [ae_restrict_mem hVo.measurableSet] with u hu
        refine ⟨le_max_right _ _, max_le ?_ (mul_nonneg hκ0.le (hw0 u hu))⟩
        have := hζ0 u hu
        linarith)
    refine h1.sdiff_of_eq_zero hVb hVo hT (hvc.isOpen_inter_preimage hVo isOpen_Ioi)
      (fun u hu => ⟨hTV hu, sub_pos.2 (hTlt u hu)⟩) fun u hu => ?_
    have : 0 < ζ u - κ * w u := hu.2.2
    exact max_eq_right (by linarith)
  have hcomp := hC V' η b ρ k e r θ hV'o (hVb.subset hV'V) hg.eta_pos hg.measurable hg.norm_le
    hg.length_pos (hgV.mono hV'o hV'V) (heV.mono_measure (Measure.restrict_mono hV'V le_rfl)) hθ
    (fun u => ζ u - κ * w u) (p - κ • pw) (IsH1.mono hV'o hV'V hvH) (by
      intro φ hφ _
      rw [setIntegral_test_mono hVo.measurableSet hV'V hφ fun u h0 h1 => by simp [h0, h1]]
      have hφV := IsTest.mono hφ hV'V
      rw [integral_quotient_sub hcV heV hζ hw.toIsH1 κ hφV,
        hζs.integral_eq hcV heV hζ MemLp.zero hφV, hws.integral_eq hcV heV hw.toIsH1 hfV2 hφV]
      have h5 : ∫ u in V, f u * φ u = 0 := by
        refine integral_eq_zero_of_ae (ae_of_all _ fun u => ?_)
        by_cases hu : u ∈ T
        · simp [IsTest.eq_zero_of_notMem hφ fun h : u ∈ V' => h.2 hu]
        · simp [hfT u hu]
      simp [h5]) hneg
  have hfin := nonneg_of_ae_nonneg hV'o (hvc.mono hV'V) hcomp
  have hyb : κ * w y ≤ ζ y := by
    by_cases hyT : y ∈ T
    · exact (hTlt y hyT).le
    · exact sub_nonneg.1 (hfin y ⟨h4V hy, hyT⟩)
  have h6 : κ * c ≤ ζ y := (mul_le_mul_of_nonneg_left hwc' hκ0.le).trans hyb
  calc ζ x = 8 * C₂ / c * (κ * c) := by rw [hκ]; field_simp
    _ ≤ 8 * C₂ / c * ζ y := mul_le_mul_of_nonneg_left h6 (by positivity)

end PlanarDrift
