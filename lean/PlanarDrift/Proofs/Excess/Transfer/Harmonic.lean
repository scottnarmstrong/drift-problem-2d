module

public import PlanarDrift.Proofs.Excess.Transfer.Quot
public import PlanarDrift.Proofs.Excess.Transfer.Ratio
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Excess.HarmonicTransfer`: Step 2 of Lemma 12.3, first half, (12.17), (12.18) and the
first bound of (12.21), §12.3. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace TransferPf

open Norms

variable {ε σ s r : ℝ} {x : Plane} {β e e' : Plane → Plane} {ρ k ρ' k' : Plane → ℝ}

lemma unit_subset (hs : 0 < s) : openSquare x s ⊆ openSquare x (3 * s) :=
  Hoelder.openSquare_mono x (by linarith only [hs])

/-- `χ = ρ/ρ'` is between `1/2` and `2` in `I`. -/
lemma ratio_mem (hs : 0 < s) (hε : ε ≤ 1 / 2) (h : IsGaugeClose ε s x ρ k ρ' k') :
    ∀ y ∈ openSquare x s, 1 / 2 ≤ ρ y / ρ' y ∧ ρ y / ρ' y ≤ 2 := fun y hy => by
  have h1 := abs_le.1
    ((h.sup_le y (Hoelder.openSquare_mono x (by linarith only [hs]) hy)).trans hε)
  constructor <;> linarith only [h1.1, h1.2]

/-- The equations of the quotient in `I`, with the bounds of Step 1. -/
lemma close_data (hs : 0 < s) (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e')
    (hc : IsGaugeClose ε s x ρ k ρ' k') :
    ∃ Dχ Dκ : Plane → Plane, IsH1 (openSquare x s) (fun y => ρ y / ρ' y - 1) Dχ ∧
      IsH1 (openSquare x s) (fun y => k y - ρ y / ρ' y * k' y) Dκ ∧
      funNorm (1 / 10) x s (fun y => ρ y / ρ' y - 1) Dχ ≤ ENNReal.ofReal ε ∧
      funNorm (1 / 10) x s (fun y => k y - ρ y / ρ' y * k' y) Dκ ≤ ENNReal.ofReal ε ∧
      ∀ᵐ y ∂volume.restrict (openSquare x s),
        e y = flux ρ' (-k') Dχ y + (ρ y / ρ' y) • e' y + rot (Dκ y) := by
  have hO := isOpen_openSquare x s
  obtain ⟨Dχ, Dκ, q1, q2, q3, -⟩ := quotient_data hs h
  obtain ⟨p, p1, p2⟩ := hc.ratio
  obtain ⟨q, p3, p4⟩ := hc.stream
  have c1 := q1.mono hO (unit_subset hs)
  have c2 := q2.mono hO (unit_subset hs)
  refine ⟨Dχ, Dκ, c1, c2, ?_, ?_, ae_restrict_of_ae_restrict_of_subset (unit_subset hs) q3⟩
  · rwa [funNorm_congr _ (.refl _ _) (Bg.WeakGradUnique.proof _ hO _ _ _ c1 p1)]
  · rwa [funNorm_congr _ (.refl _ _) (Bg.WeakGradUnique.proof _ hO _ _ _ c2 p3)]

/-- (12.12), the first identity, applied to a vector. -/
lemma flux_split {y : Plane} (h : ρ' y ≠ 0) (p : Plane → Plane) :
    flux ρ k p y = (ρ y / ρ' y) • flux ρ' k' p y - (k y - ρ y / ρ' y * k' y) • rot (p y) := by
  have e : ρ y / ρ' y * ρ' y = ρ y := div_mul_cancel₀ _ h
  simp only [flux, smul_sub, smul_smul, sub_smul, e]
  abel

private lemma test_identity {c : ℝ} (hc : c ≠ 0) (a b K φ : ℝ) (p g X Y f : Plane) :
    ⟪a • p - b • rot p, g⟫ =
      (⟪c • (a • p - b • rot p) - K • rot p, c⁻¹ • g - (φ / c ^ 2) • X⟫ +
        ⟪rot p, (φ / c) • Y + K • (c⁻¹ • g - (φ / c ^ 2) • X)⟫) +
      ⟪p, c⁻¹ • ((a • X - (-b) • rot X) + c • f + rot Y) - f⟫ * φ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Spaces.rot_apply_zero, Spaces.rot_apply_one]
  field_simp
  ring

/-- §12.3: an `𝐚`-harmonic function solves an equation for `𝐚'` with a small source. -/
theorem weakSol_short (hs : 0 < s) (hε : ε ≤ 1 / 2) (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e')
    (hc : IsGaugeClose ε s x ρ k ρ' k') {v : Plane → ℝ} {Dv : Plane → Plane}
    (hv : IsH1 (openSquare x s) v Dv) (hsol : IsWeakSol (openSquare x s) ρ k 0 0 Dv) :
    IsWeakSol (openSquare x s) ρ' k' 0
      (fun y => ⟪Dv y, (ρ y / ρ' y)⁻¹ • e y - e' y⟫) Dv := by
  intro φ hφ
  have hO := isOpen_openSquare x s
  have hfin := Spaces.isFiniteMeasure_openSquare x s
  have hO3 := isOpen_openSquare x (3 * s)
  have hsub := unit_subset (x := x) hs
  have hcl : closure (openSquare x s) ⊆ openSquare x (3 * s) :=
    closure_square_subset x (by linarith only [hs])
  obtain ⟨Dχ, Dκ, c1, c2, -, -, c3⟩ := close_data hs h hc
  have hb := ratio_mem hs hε hc
  have cχ : IsH1 (openSquare x s) (fun y => ρ y / ρ' y) Dχ := by
    have h5 := c1.add (IsH1.const (1 : ℝ))
    rw [add_zero] at h5
    exact h5.congr_ae (.of_forall fun y => by simp) (.refl _ _)
  have m1 : ∀ᵐ y ∂volume.restrict (openSquare x s), 1 / 2 ≤ ρ y / ρ' y :=
    (ae_restrict_mem hO.measurableSet).mono fun y hy => (hb y hy).1
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφ.compact
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have h1 := (Bg.H1Div.proof _ hO φ _ (∇ φ) Dχ (1 / 2) (by norm_num) cχ m1
    (memLp_mul_of_bound hφ.continuous.aestronglyMeasurable (.of_forall hM) cχ.gradMemLp)).2
    hφ.isH10
  -- `κ` is bounded
  have hκ : ContinuousOn (fun y => k y - ρ y / ρ' y * k' y) (openSquare x (3 * s)) :=
    (continuousOn_k hO3 h.long).sub ((continuousOn_quot h).mul (continuousOn_k hO3 h.short))
  obtain ⟨N, hN⟩ :=
      ((Spaces.isBounded_openSquare x s).isCompact_closure).exists_bound_of_continuousOn
    (hκ.mono hcl)
  have hψ : ∀ᵐ y ∂volume.restrict (openSquare x s), |φ y / (ρ y / ρ' y)| ≤ M * 2 := by
    filter_upwards [m1] with y hy
    rw [abs_div, abs_of_pos (by linarith only [hy] : 0 < ρ y / ρ' y), div_eq_mul_inv]
    exact mul_le_mul (hM y) (inv_le_of_inv_le₀ two_pos (by linarith only [hy]))
      (inv_nonneg.2 (by linarith only [hy])) hM0
  have h2 := Bg.H10Mul.proof _ hO _ _ _ Dκ N h1 c2
    ((ae_restrict_mem hO.measurableSet).mono fun y hy => hN y (subset_closure hy))
    (memLp_mul_of_bound h1.memLp.aestronglyMeasurable hψ c2.gradMemLp)
  have hcf := h.long.isCoeff.mono hsub
  have hcf' := h.short.isCoeff.mono hsub
  have a1 := Bg.WeakSolH10.proof _ ρ k 0 Dv 0 hO hcf MemLp.zero MemLp.zero hv.gradMemLp hsol _ _ h1
  have a2 := h2.integral_inner_rot hv
  simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero, integral_zero] at a1 ⊢
  have i1 := DirichletAux.integrable_inner (hcf.memLp_flux hv.gradMemLp) h1.gradMemLp
  have i2 := DirichletAux.integrable_inner (memLp_rot hv.gradMemLp) h2.gradMemLp
  have i3 := DirichletAux.integrable_inner (hcf'.memLp_flux hv.gradMemLp) hφ.isH10.gradMemLp
  have key : (fun y => ⟪flux ρ' k' Dv y, ∇ φ y⟫) =ᵐ[volume.restrict (openSquare x s)] fun y =>
      (⟪flux ρ k Dv y, (ρ y / ρ' y)⁻¹ • ∇ φ y - (φ y / (ρ y / ρ' y) ^ 2) • Dχ y⟫ +
        ⟪rot (Dv y), (φ y / (ρ y / ρ' y)) • Dκ y + (k y - ρ y / ρ' y * k' y) •
          ((ρ y / ρ' y)⁻¹ • ∇ φ y - (φ y / (ρ y / ρ' y) ^ 2) • Dχ y)⟫) +
      ⟪Dv y, (ρ y / ρ' y)⁻¹ • e y - e' y⟫ * φ y := by
    filter_upwards [c3, m1, ae_restrict_mem hO.measurableSet] with y hy hy1 hyI
    rw [flux_split (k := k) (k' := k') (rho_pos hO3 h.short (hsub hyI)).ne', hy]
    have hne : ρ y / ρ' y ≠ 0 := by
      intro h0
      rw [h0] at hy1
      norm_num at hy1
    exact test_identity hne _ _ _ _ _ _ _ _ _
  have i4 : Integrable (fun y => ⟪Dv y, (ρ y / ρ' y)⁻¹ • e y - e' y⟫ * φ y)
      (volume.restrict (openSquare x s)) := by
    refine (i3.sub (i1.add i2)).congr (key.mono fun y hy => ?_)
    simp only [Pi.sub_apply, Pi.add_apply] at hy ⊢
    rw [hy]; ring
  rw [integral_congr_ae key, integral_add (i1.fun_add i2) i4, integral_add i1 i2, a1, a2, add_zero,
    zero_add]

/-- The Hölder norms of the residuals in `I`. -/
lemma residual_holder (hs : 0 < s) (hsr : s ≤ r) (hε : 0 ≤ ε)
    (h : IsGaugePair ε σ s r x β ρ k e ρ' k' e') :
    holderNorm (9 / 10) x s (fun y => s • e y) ≤ ENNReal.ofReal (4 * ε) ∧
      holderNorm (9 / 10) x s (fun y => s • e' y) ≤ ENNReal.ofReal (4 * ε) := by
  have hsub := unit_subset (x := x) hs
  constructor
  · obtain ⟨b1, b2⟩ := long_unit_bounds h hε hs hsr
    have e : 4 * ε = 2 * (2 * ε) := by ring
    rw [e]
    refine holder_of_bounds (by norm_num) hs (by positivity) (fun y hy => b1 y (hsub hy))
      fun y hy y' hy' => (b2 y (hsub hy) y' (hsub hy')).trans ?_
    exact mul_le_mul (by linarith only [hε]) (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (norm_nonneg _) hs (by linarith only [hs])) (by norm_num))
      (by positivity) (by linarith only [hε])
  · refine ((holderNorm_restrict (by norm_num) hs.le (by linarith) hsub _).trans
      h.residual_short).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- §12.3: `∇·(𝐚'∇v)` is at most `C ε` times the weak norm of `∇v`. -/
lemma exists_source_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (ε σ s r X : ℝ) (x : Plane) (β e e' : Plane → Plane) (ρ k ρ' k' : Plane → ℝ)
      (v : Plane → ℝ) (Dv : Plane → Plane), 0 < ε → ε ≤ 1 / 2 → 0 < s → s ≤ r → 0 ≤ X →
      IsGaugePair ε σ s r x β ρ k e ρ' k' e' → IsGaugeClose ε s x ρ k ρ' k' →
      IsH1 (openSquare x s) v Dv → IsWeakSol (openSquare x s) ρ k 0 0 Dv →
      ENNReal.ofReal s * negNorm (1 / 10) x s Dv ≤ ENNReal.ofReal X →
      divNorm (1 / 10) x s (flux ρ' k' Dv) ≤ ENNReal.ofReal (C * ε * X) := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_product (s := 1 / 10) (α := 9 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨C₂, h₂, H₂⟩ := exists_quot_bound
  obtain ⟨C₃, h₃, H₃⟩ := TK.FunToPos.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C₁ * 4 * (C₂ + C₃), by positivity, ?_⟩
  intro ε σ s r X x β e e' ρ k ρ' k' v Dv hε hε2 hs hsr hX h hc hv hsol hXv
  have hO := isOpen_openSquare x s
  have hfin := Spaces.isFiniteMeasure_openSquare x s
  have hcl : closure (openSquare x s) ⊆ openSquare x (3 * s) :=
    closure_square_subset x (by linarith only [hs])
  have hsub := unit_subset (x := x) hs
  have hcf' := h.short.isCoeff.mono hsub
  obtain ⟨Dχ, Dκ, c1, -, c4, -, -⟩ := close_data hs h hc
  have hb := ratio_mem hs hε2 hc
  have cχ : IsH1 (openSquare x s) (fun y => ρ y / ρ' y) Dχ := by
    have h5 := c1.add (IsH1.const (1 : ℝ))
    rw [add_zero] at h5
    exact h5.congr_ae (.of_forall fun y => by simp) (.refl _ _)
  have hχ3 : funNorm (1 / 10) x s (fun y => ρ y / ρ' y) Dχ ≤ ENNReal.ofReal 3 := by
    have a1 : avgNorm 2 x s (fun y => ρ y / ρ' y) ≤ ENNReal.ofReal 2 :=
      avgNorm_le_sup hs 2 cχ.memLp.aestronglyMeasurable fun y hy => by
        rw [Real.norm_of_nonneg (by linarith only [(hb y hy).1])]; exact (hb y hy).2
    refine (add_le_add a1 (le_add_self.trans c4)).trans ?_
    rw [← ENNReal.ofReal_add zero_le_two hε.le]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hε2])
  obtain ⟨r1, r2⟩ := residual_holder hs hsr hε.le h
  have hsol' := weakSol_short hs hε2 h hc hv hsol
  have me : MemLp e 2 (volume.restrict (openSquare x s)) :=
    memLp_of_continuousOn hcl h.long.contDiffOn.continuousOn 2
  have me' : MemLp e' 2 (volume.restrict (openSquare x s)) :=
    memLp_of_continuousOn hcl h.short.contDiffOn.continuousOn 2
  have hN : negNorm (1 / 10) x s Dv ≤ ENNReal.ofReal (X / s) := by
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.le_div_iff_mul_le (.inl (by simpa using hs))
      (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hXv
  -- the source is square integrable
  have hq0 : ContinuousOn (fun y => (ρ y / ρ' y)⁻¹ • e y - e' y) (closure (openSquare x s)) := by
    have hq := (continuousOn_quot h).mono hcl
    refine ((hq.inv₀ fun y hy => ?_).smul (h.long.contDiffOn.continuousOn.mono hcl)).sub
      (h.short.contDiffOn.continuousOn.mono hcl)
    exact (div_pos (rho_pos (isOpen_openSquare _ _) h.long (hcl hy))
      (rho_pos (isOpen_openSquare _ _) h.short (hcl hy))).ne'
  obtain ⟨B, hB⟩ :=
      ((Spaces.isBounded_openSquare x s).isCompact_closure).exists_bound_of_continuousOn hq0
  have hq2 : MemLp (fun y => ⟪Dv y, (ρ y / ρ' y)⁻¹ • e y - e' y⟫) 2
      (volume.restrict (openSquare x s)) := by
    refine hv.gradMemLp.of_le_mul (c := B) (hv.gradMemLp.aestronglyMeasurable.inner
      ((hq0.mono subset_closure).aestronglyMeasurable hO.measurableSet)) ?_
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hB y (subset_closure hy)) (norm_nonneg _)
  refine iSup₂_le fun φ w => iSup₂_le fun hφ hφ1 => ENNReal.ofReal_le_ofReal ?_
  have a1 := Bg.WeakSolH10.proof _ ρ' k' 0 Dv _ hO hcf' MemLp.zero hq2 hv.gradMemLp hsol' φ w hφ
  simp only [Pi.zero_apply, inner_zero_left, sub_zero] at a1
  -- the two products
  have p1 : posNorm (1 / 10) x s (fun y => (φ y / (ρ y / ρ' y)) • (s • e y)) ≤
      ENNReal.ofReal (C₁ * (4 * ε) * C₂) := by
    refine ((H₁ x s (4 * ε) hs).2 _ r1 _).trans ?_
    rw [ENNReal.ofReal_mul (p := C₁ * (4 * ε)) (by positivity)]
    gcongr
    exact (H₂ x s φ _ w Dχ hs hφ.toIsH1 cχ (fun y hy => (hb y hy).1) hχ3).trans
      (mul_le_of_le_one_right' hφ1)
  have p2 : posNorm (1 / 10) x s (fun y => φ y • (s • e' y)) ≤
      ENNReal.ofReal (C₁ * (4 * ε) * C₃) := by
    refine ((H₁ x s (4 * ε) hs).2 _ r2 _).trans ?_
    rw [ENNReal.ofReal_mul (p := C₁ * (4 * ε)) (by positivity)]
    gcongr
    exact (H₃ x s hs φ w hφ.toIsH1).1.trans (mul_le_of_le_one_right' hφ1)
  have mp : ∀ {G : Plane → Plane} {b : ℝ}, posNorm (1 / 10) x s G ≤ ENNReal.ofReal b →
      MemLp G 2 (volume.restrict (openSquare x s)) := fun hG => (memLp_squareMeasure_iff hs).1
    (((avgNorm_le_posNorm _ _).trans hG).trans_lt ENNReal.ofReal_lt_top)
  have b1 := pairing_abs hs (by positivity) (by positivity) hN p1
  have b2 := pairing_abs hs (by positivity) (by positivity) hN p2
  have j1 := DirichletAux.integrable_inner hv.gradMemLp (mp p1)
  have j2 := DirichletAux.integrable_inner hv.gradMemLp (mp p2)
  have a2 : ∫ y in openSquare x s, ⟪Dv y, (ρ y / ρ' y)⁻¹ • e y - e' y⟫ * φ y =
      s * ((⨍ y in openSquare x s, ⟪Dv y, (φ y / (ρ y / ρ' y)) • (s • e y)⟫) -
        ⨍ y in openSquare x s, ⟪Dv y, φ y • (s • e' y)⟫) := by
    rw [← FluxDefect.avg_sub j1 j2, setAverage_eq, FracNorms.volume_real_square hs, smul_eq_mul]
    have e1 : ∀ y, ⟪Dv y, (φ y / (ρ y / ρ' y)) • (s • e y)⟫ - ⟪Dv y, φ y • (s • e' y)⟫ =
        s * (⟪Dv y, (ρ y / ρ' y)⁻¹ • e y - e' y⟫ * φ y) := fun y => by
      simp only [inner_sub_right, real_inner_smul_right, div_eq_mul_inv]; ring
    simp only [e1]
    rw [integral_const_mul]
    field_simp
  change (∫ y in openSquare x s, ⟪flux ρ' k' Dv y, w y⟫) ≤ _
  rw [a1, a2]
  have b3 := (le_abs_self _).trans (abs_sub (⨍ y in openSquare x s,
    ⟪Dv y, (φ y / (ρ y / ρ' y)) • (s • e y)⟫) (⨍ y in openSquare x s, ⟪Dv y, φ y • (s • e' y)⟫))
  calc _ ≤ s * (X / s * (C₁ * (4 * ε) * C₂) + X / s * (C₁ * (4 * ε) * C₃)) :=
        mul_le_mul_of_nonneg_left (by linarith only [b1, b2, b3]) hs.le
    _ = _ := by field_simp

lemma avg_add_sub {V : Set Plane} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : Plane → E} (hf : Integrable f (volume.restrict V))
    (hg : Integrable g (volume.restrict V)) (hh : Integrable h (volume.restrict V)) :
    ⨍ y in V, (f y + g y - h y) = (⨍ y in V, f y) + (⨍ y in V, g y) - ⨍ y in V, h y := by
  rw [← FluxDefect.avg_add hf hg]
  exact FluxDefect.avg_sub (hf.add hg) hh

/-- The excess of `𝐚'` in `I`. -/
lemma exists_unit_excess : ∃ D : ℝ, 0 < D ∧
    ∀ (ε σ s r : ℝ) (x : Plane) (β e e' : Plane → Plane) (ρ k ρ' k' : Plane → ℝ), 0 < ε →
      σ ∈ Icc (1 / 2 : ℝ) 2 → 0 < s → s ≤ r → IsGaugePair ε σ s r x β ρ k e ρ' k' e' →
      excess x s ρ' k' σ ≤ ENNReal.ofReal (D * ε) := by
  obtain ⟨D, hD, H⟩ := exists_small_data (ℓ := 1 / 3) (by norm_num)
  refine ⟨D, hD, fun ε σ s r x β e e' ρ k ρ' k' hε hσ hs hsr h => ?_⟩
  have h3 : 3 * (1 / 3 * s) = s := by ring
  have := (H ε σ s r x β e e' ρ k ρ' k' hε hσ hs hsr h x
    (by rw [h3]; exact unit_subset hs)).1
  rwa [h3, Coarse.excess_neg] at this

end TransferPf

open Norms TransferPf in
/-- (12.17), (12.18) and (12.21), §12.3. -/
theorem Excess.HarmonicTransfer.proof : Excess.HarmonicTransfer.Stmt := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_source_bound
  obtain ⟨D, hD, HD⟩ := exists_unit_excess
  obtain ⟨C₂, h₂, H₂⟩ := TK.Dual.proof
  obtain ⟨C₃, h₃, H₃⟩ := TK.DualZero.proof
  obtain ⟨C₄, h₄, H₄⟩ := exists_average_mul
  obtain ⟨C₅, h₅, H₅⟩ := exists_rot_bound
  obtain ⟨C₆, h₆, H₆⟩ := TK.FunToPos.proof (1 / 10) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  set A := 8 * C₂
  set B := C₂ * D * (2 + 2 * (C₁ * A))
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  refine ⟨A + C₁ * A + B + (C₄ * A * C₆ + C₄ * (C₅ * A) * C₆) + 4 * C₃ * (C₁ * A),
    min (min (1 / 2) D⁻¹) (1 / (4 * C₂ * C₁)), by positivity, by positivity, ?_⟩
  intro ε σ s r x β e e' ρ k ρ' k' hε hσ hs hsr h hc v Dv hv hsol
  have hε0 := hε.1
  obtain ⟨⟨hε2, eD⟩, eA⟩ := by simpa only [mem_Ioc, le_min_iff] using hε.2
  have hε1 : ε ≤ 1 := by linarith only [hε2]
  have hE : D * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left eD hD.le
    rwa [mul_inv_cancel₀ hD.ne'] at this
  rw [le_div_iff₀ (by positivity)] at eA
  have hO := isOpen_openSquare x s
  have hsub := unit_subset (x := x) hs
  have hcf := h.long.isCoeff.mono hsub
  have hcf' := h.short.isCoeff.mono hsub
  have hO3 := isOpen_openSquare x (3 * s)
  have hb := ratio_mem hs hε2 hc
  have hb' : ∀ y ∈ openSquare x s, ρ' y ≤ 4 * ρ y ∧ ρ y ≤ 4 * ρ' y := fun y hy => by
    have p := rho_pos hO3 h.short (hsub hy)
    obtain ⟨b1, b2⟩ := hb y hy
    rw [le_div_iff₀ p] at b1
    rw [div_le_iff₀ p] at b2
    constructor <;> linarith only [b1, b2, p]
  have hex := HD ε σ s r x β e e' ρ k ρ' k' hε0 hσ hs hsr h
  set Z := energyNorm (openSquare x s) ρ Dv with hZ
  have hZ0 : 0 ≤ Z := energyNorm_nonneg _ _ _
  have hZ' : energyNorm (openSquare x s) ρ' Dv ≤ 2 * Z := energyNorm_le_two hcf' hcf
    ((ae_restrict_mem hO.measurableSet).mono fun y hy => (hb' y hy).1) hv.gradMemLp
  clear_value Z
  have hNt : ENNReal.ofReal s * negNorm (1 / 10) x s Dv ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (negNorm_ne_top hs _ hv.gradMemLp)
  set X := (ENNReal.ofReal s * negNorm (1 / 10) x s Dv).toReal
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  have hXe : ENNReal.ofReal s * negNorm (1 / 10) x s Dv = ENNReal.ofReal X :=
    (ENNReal.ofReal_toReal hNt).symm
  clear_value X
  have hDε0 : 0 ≤ D * ε := mul_nonneg hD.le hε0.le
  have hC₁ε : 0 ≤ C₁ * ε := mul_nonneg h₁.le hε0.le
  have hY0 : 0 ≤ C₁ * ε * X := mul_nonneg hC₁ε hX0
  have hY := H₁ ε σ s r X x β e e' ρ k ρ' k' v Dv hε0 hε2 hs hsr hX0 h hc hv hsol hXe.le
  obtain ⟨d1, d2⟩ := H₂ x s σ (D * ε) (C₁ * ε * X) ρ' k' hs hcf' hσ hDε0 hY0 hex v Dv hv hY
  set Z' := energyNorm (openSquare x s) ρ' Dv
  have hZ'0 : 0 ≤ Z' := energyNorm_nonneg _ _ _
  clear_value Z'
  set W := C₂ * (1 + D * ε) * (Z' + D * ε * (C₁ * ε * X)) with hW
  have hW1 : W ≤ 4 * C₂ * Z + X / 2 := by
    have a1 : D * ε * (C₁ * ε * X) ≤ C₁ * ε * X := mul_le_of_le_one_left hY0 hE
    have a2 : W ≤ C₂ * 2 * (2 * Z + C₁ * ε * X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hE]) h₂.le) (add_le_add hZ' a1)
        (add_nonneg hZ'0 (mul_nonneg hDε0 hY0)) (mul_nonneg h₂.le zero_le_two)
    have a3 : ε * (4 * C₂ * C₁) * X ≤ X := mul_le_of_le_one_left hX0 eA
    linarith only [a2, a3]
  have hXW : X ≤ W := by
    have hW0 : 0 ≤ W := mul_nonneg (mul_nonneg h₂.le (by linarith only [hDε0]))
      (add_nonneg hZ'0 (mul_nonneg hDε0 hY0))
    rw [← ENNReal.ofReal_le_ofReal_iff hW0, ← hXe]
    exact (le_add_self.trans le_self_add).trans d2
  have hXA : X ≤ A * Z := by simp only [A]; linarith only [hXW, hW1]
  have hWA : W ≤ A * Z := by simp only [A]; linarith only [hXW, hW1]
  have hflux : ENNReal.ofReal s * negNorm (1 / 10) x s (flux ρ' k' Dv) ≤
      ENNReal.ofReal (A * Z) := (le_add_self.trans d2).trans (ENNReal.ofReal_le_ofReal hWA)
  have hYA : C₁ * ε * X ≤ C₁ * A * ε * Z := by
    calc _ ≤ C₁ * ε * (A * Z) := mul_le_mul_of_nonneg_left hXA hC₁ε
      _ = _ := by ring
  have r3 : C₂ * (D * ε) * (Z' + (1 + D * ε) * (C₁ * ε * X)) ≤ B * ε * Z := by
    have a1 : (1 + D * ε) * (C₁ * ε * X) ≤ 2 * (C₁ * A * Z) := by
      have : C₁ * ε * X ≤ C₁ * A * Z := by
        calc _ ≤ C₁ * 1 * (A * Z) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hε1 h₁.le) hXA hX0
                (mul_nonneg h₁.le zero_le_one)
          _ = _ := by ring
      exact mul_le_mul (by linarith only [hE]) this hY0 zero_le_two
    calc _ ≤ C₂ * (D * ε) * (2 * Z + 2 * (C₁ * A * Z)) :=
          mul_le_mul_of_nonneg_left (add_le_add hZ' a1) (mul_nonneg h₂.le hDε0)
      _ = _ := by simp only [B]; ring
  have hBεZ : 0 ≤ B * ε * Z := mul_nonneg (mul_nonneg hB.le hε0.le) hZ0
  have hAZ : 0 ≤ A * Z := mul_nonneg hA.le hZ0
  have d3 := d1.trans (ENNReal.ofReal_le_ofReal r3)
  have cancel : ∀ {G : Plane → Plane} {b : ℝ},
      ENNReal.ofReal s * negNorm (1 / 10) x s G ≤ ENNReal.ofReal b →
      negNorm (1 / 10) x s G ≤ ENNReal.ofReal (b / s) := fun hG => by
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.le_div_iff_mul_le (.inl (by simpa using hs))
      (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hG
  have weaken : ∀ {c : ℝ}, 0 ≤ c → c ≤ A + C₁ * A + B + (C₄ * A * C₆ + C₄ * (C₅ * A) * C₆) +
      4 * C₃ * (C₁ * A) → c * ε * Z ≤ (A + C₁ * A + B + (C₄ * A * C₆ + C₄ * (C₅ * A) * C₆) +
      4 * C₃ * (C₁ * A)) * ε * Z := fun _ hle =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hε0.le) hZ0
  have t1 : 0 < C₁ * A := by positivity
  have t2 : 0 < C₄ * A * C₆ + C₄ * (C₅ * A) * C₆ := by positivity
  have t3 : 0 < 4 * C₃ * (C₁ * A) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hXe]
    exact ENNReal.ofReal_le_ofReal (hXA.trans
      (mul_le_mul_of_nonneg_right (by linarith only [t1, t2, t3, hB]) hZ0))
  · exact hY.trans (ENNReal.ofReal_le_ofReal
      (hYA.trans (weaken t1.le (by linarith only [hA, hB, t2, t3]))))
  · exact d3.trans (ENNReal.ofReal_le_ofReal (weaken hB.le (by linarith only [hA, t1, t2, t3])))
  · -- the average of the flux
    obtain ⟨Dχ, Dκ, c1, c2, c3, c4, -⟩ := close_data hs h hc
    have mfl := hcf'.memLp_flux hv.gradMemLp
    have mr := memLp_rot hv.gradMemLp
    have ma : MemLp (fun y => (ρ y / ρ' y - 1) • flux ρ' k' Dv y) 2
        (volume.restrict (openSquare x s)) := memLp_mul_of_bound c1.memLp.aestronglyMeasurable
      ((ae_restrict_mem hO.measurableSet).mono fun y hy =>
        hc.sup_le y (Hoelder.openSquare_mono x (by linarith only [hs]) hy)) mfl
    have m0 : MemLp (fun y => flux ρ' k' Dv y - σ • Dv y) 2 (volume.restrict (openSquare x s)) :=
      mfl.sub (hv.gradMemLp.const_smul σ)
    have m3 : MemLp (fun y => flux ρ k Dv y - σ • Dv y) 2 (volume.restrict (openSquare x s)) :=
      (hcf.memLp_flux hv.gradMemLp).sub (hv.gradMemLp.const_smul σ)
    have e0 : ∀ᵐ y ∂volume.restrict (openSquare x s), flux ρ k Dv y - σ • Dv y =
        ((flux ρ' k' Dv y - σ • Dv y) + (ρ y / ρ' y - 1) • flux ρ' k' Dv y) -
          (k y - ρ y / ρ' y * k' y) • rot (Dv y) := by
      filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
      rw [flux_split (k := k) (k' := k') (rho_pos hO3 h.short (hsub hy)).ne']
      simp only [sub_smul, one_smul]
      abel
    have mk : MemLp (fun y => (k y - ρ y / ρ' y * k' y) • rot (Dv y)) 2
        (volume.restrict (openSquare x s)) := by
      refine ((m0.add ma).sub m3).ae_eq (e0.mono fun y hy => ?_)
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [hy]; abel
    have hfin := Spaces.isFiniteMeasure_openSquare x s
    have e1 : ⨍ y in openSquare x s, (flux ρ k Dv y - σ • Dv y) =
        ((⨍ y in openSquare x s, (flux ρ' k' Dv y - σ • Dv y)) +
          ⨍ y in openSquare x s, (ρ y / ρ' y - 1) • flux ρ' k' Dv y) -
          ⨍ y in openSquare x s, (k y - ρ y / ρ' y * k' y) • rot (Dv y) := by
      rw [FluxDefect.avg_congr e0, avg_add_sub (m0.integrable one_le_two)
        (ma.integrable one_le_two) (mk.integrable one_le_two)]
    have pos : ∀ {f : Plane → ℝ} {p : Plane → Plane}, IsH1 (openSquare x s) f p →
        funNorm (1 / 10) x s f p ≤ ENNReal.ofReal ε →
        posNorm (1 / 10) x s f ≤ ENNReal.ofReal (C₆ * ε) := fun hf hn => by
      rw [ENNReal.ofReal_mul h₆.le]
      exact (H₆ x s hs _ _ hf).1.trans (mul_le_mul_right hn _)
    have hC₆ε : 0 ≤ C₆ * ε := mul_nonneg h₆.le hε0.le
    have u1 := norm_average_le hs (div_nonneg hBεZ hs.le) m0 (cancel d3)
    have u2 := H₄ x s (A * Z / s) (C₆ * ε) _ _ hs (div_nonneg hAZ hs.le) hC₆ε ma (pos c1 c3)
      (cancel hflux)
    have hrot : ENNReal.ofReal s * negNorm (1 / 10) x s (fun y => rot (Dv y)) ≤
        ENNReal.ofReal (C₅ * (A * Z)) := by
      refine (mul_le_mul_right (H₅ x s hs Dv) _).trans ?_
      rw [mul_left_comm, hXe, ← ENNReal.ofReal_mul h₅.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hXA h₅.le)
    have u3 := H₄ x s (C₅ * (A * Z) / s) (C₆ * ε) _ _ hs
      (div_nonneg (mul_nonneg h₅.le hAZ) hs.le) hC₆ε mk (pos c2 c4) (cancel hrot)
    rw [e1]
    have u4 := (norm_sub_le ((⨍ y in openSquare x s, (flux ρ' k' Dv y - σ • Dv y)) +
          ⨍ y in openSquare x s, (ρ y / ρ' y - 1) • flux ρ' k' Dv y)
          (⨍ y in openSquare x s, (k y - ρ y / ρ' y * k' y) • rot (Dv y))).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    refine le_trans ?_ (weaken (c := B + (C₄ * A * C₆ + C₄ * (C₅ * A) * C₆)) (by positivity)
      (by linarith only [hA, t1, t3]))
    calc _ ≤ s * (B * ε * Z / s + C₄ * (A * Z / s * (C₆ * ε)) +
          C₄ * (C₅ * (A * Z) / s * (C₆ * ε))) :=
          mul_le_mul_of_nonneg_left (by linarith only [u1, u2, u3, u4]) hs.le
      _ = _ := by field_simp; ring
  · -- the comparison with the harmonic function of the short gauge
    intro v' Dv' hv' hsol' hw
    have e1 : divNorm (1 / 10) x s (flux ρ' k' fun y => Dv y - Dv' y) =
        divNorm (1 / 10) x s (flux ρ' k' Dv) := by
      refine iSup_congr fun φ => iSup_congr fun w => iSup_congr fun hφ => iSup_congr fun _ => ?_
      have a1 := Bg.WeakSolH10.proof _ ρ' k' 0 Dv' 0 hO hcf' MemLp.zero MemLp.zero hv'.gradMemLp
        hsol' φ w hφ
      simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero, integral_zero] at a1
      simp only [Contraction.flux_sub, inner_sub_left]
      rw [integral_sub (DirichletAux.integrable_inner (hcf'.memLp_flux hv.gradMemLp) hφ.gradMemLp)
        (DirichletAux.integrable_inner (hcf'.memLp_flux hv'.gradMemLp) hφ.gradMemLp), a1, sub_zero]
    have a2 := (H₃ x s σ (D * ε) (C₁ * ε * X) ρ' k' hs hcf' hσ hDε0 hY0 hex
      _ _ hw (e1.trans_le hY)).1
    have a3 := energyNorm_le_two hcf hcf'
      ((ae_restrict_mem hO.measurableSet).mono fun y hy => (hb' y hy).2) hw.gradMemLp
    refine a3.trans (le_trans ?_ (weaken t3.le (by linarith only [hA, t1, hB, t2])))
    calc _ ≤ 2 * (C₃ * 2 * (C₁ * A * ε * Z)) := by
          refine mul_le_mul_of_nonneg_left (a2.trans ?_) zero_le_two
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hE]) h₃.le) hYA hY0
            (mul_nonneg h₃.le zero_le_two)
      _ = _ := by ring

end PlanarDrift
