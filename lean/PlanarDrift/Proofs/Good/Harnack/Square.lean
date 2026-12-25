module

public import PlanarDrift.Proofs.Bg.Mean.Cells
public import PlanarDrift.Proofs.Good.AssemblyMass
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! For the target `Good.Densities.Stmt`, Step 4 of the proof of Corollary 8.10, §8.4, in one
square: a nonnegative solution `ζ` of the equation of the quotient with the mass `θ` and the right
side `θ` satisfies `ζ ≥ c θ l²` and Harnack's inequality. The paper subtracts `θz`, where `z` is the
potential of the constant one in units of the side; here `z` is the potential of `l⁻²`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.GoodHarnack

variable {U : Set Plane} {ρ k ζ q : Plane → ℝ} {e p : Plane → Plane} {θ : ℝ}

/-- The converse of `IsQuotientSol.integral_eq`. -/
theorem isQuotientSol_of_integral_eq (hc : IsCoeff U ρ k) (he : MemLp e ∞ (volume.restrict U))
    (hζ : IsH1 U ζ p) (hq : MemLp q 2 (volume.restrict U))
    (h : ∀ φ, IsTest U φ →
      ∫ x in U, (⟪flux ρ (-k) p x + ζ x • e x, ∇ φ x⟫ + θ * (ρ x * ζ x) * φ x) =
        ∫ x in U, q x * φ x) : IsQuotientSol U ρ k e θ 0 q ζ p := by
  intro φ hφ
  have i1 := integrable_inner_test (hc.neg.memLp_flux hζ.gradMemLp) hφ
  have i2 := integrable_inner_test (memLp_smul_residual he hζ.memLp) hφ
  have i3 := integrable_mul_test ((hc.memLp_mul hζ.memLp).const_mul θ) hφ
  have i4 := integrable_mul_test hq hφ
  have h1 := h φ hφ
  have i5 : Integrable (fun x => q x * φ x - θ * (ρ x * ζ x) * φ x) (volume.restrict U) :=
    i4.sub i3
  have i6 : Integrable (fun x => ⟪flux ρ (-k) p x, ∇ φ x⟫ + ⟪ζ x • e x, ∇ φ x⟫)
      (volume.restrict U) := i1.add i2
  have e1 : ∫ x in U, ((q x - θ * (ρ x * ζ x)) * φ x - ⟪ζ x • e x + (0 : Plane → Plane) x, ∇ φ x⟫) =
      (∫ x in U, q x * φ x) - (∫ x in U, θ * (ρ x * ζ x) * φ x) -
        ∫ x in U, ⟪ζ x • e x, ∇ φ x⟫ := by
    rw [← integral_sub i4 i3, ← integral_sub i5 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.zero_apply, add_zero]
    ring
  have e2 : ∫ x in U, (⟪flux ρ (-k) p x + ζ x • e x, ∇ φ x⟫ + θ * (ρ x * ζ x) * φ x) =
      (∫ x in U, ⟪flux ρ (-k) p x, ∇ φ x⟫) + (∫ x in U, ⟪ζ x • e x, ∇ φ x⟫) +
        ∫ x in U, θ * (ρ x * ζ x) * φ x := by
    rw [← integral_add i1 i2, ← integral_add i6 i3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [inner_add_left]
  rw [e1, ← h1, e2]
  ring

/-- The constant one, in units of the side, has a norm at most one in `H^{-(1-s)}(□)`. -/
theorem sourceNorm_const_le (s : ℝ) (z : Plane) {l : ℝ} (hl : 0 < l) :
    sourceNorm s z l (source z l 0 fun _ => (l ^ 2)⁻¹) ≤ 1 := by
  refine iSup₂_le fun φ r => iSup₂_le fun hφ h1 => ?_
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have e : source z l 0 (fun _ => (l ^ 2)⁻¹) φ r = ∫ x, φ x ∂squareMeasure z l := by
    rw [← Norms.setAverage_eq_integral, setAverage_eq, Hoelder.volume_real_openSquare z hl.le,
      source]
    simp [integral_const_mul]
  have hm := ((Norms.memLp_squareMeasure_iff hl).2 hφ.memLp).aestronglyMeasurable
  rw [e]
  calc ENNReal.ofReal (∫ x, φ x ∂squareMeasure z l) ≤ ‖∫ x, φ x ∂squareMeasure z l‖ₑ :=
        Real.ofReal_le_enorm _
    _ ≤ eLpNorm φ 1 (squareMeasure z l) := by
        rw [eLpNorm_one_eq_lintegral_enorm hm]
        exact enorm_integral_le_lintegral_enorm _
    _ ≤ eLpNorm φ 2 (squareMeasure z l) := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    _ ≤ funNorm s z l φ r := le_self_add
    _ ≤ 1 := h1

/-- Step 4 in one square, §8.4. -/
theorem exists_square_bounds (hM : Good.HarnackMass.Stmt) (hP : Good.PotentialMass.Stmt)
    (hE : Good.PotentialExists.Stmt) (hC : Good.QuotientComparison.Stmt) :
    ∃ δ₀ θ₀ c C : ℝ, 0 < δ₀ ∧ 0 < θ₀ ∧ 0 < c ∧ 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane)
      (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ) (z : Plane) (l : ℝ),
      IsGaugedSquare η b ρ k e σ r δ z l → δ ≤ δ₀ → ∀ θ : ℝ, 0 ≤ θ → θ * l ^ 2 ≤ θ₀ →
      ∀ (ζ : Plane → ℝ) (p : Plane → Plane), IsH1 (openSquare z (1 / 2 * l)) ζ p →
        ContinuousOn ζ (openSquare z (1 / 2 * l)) → (∀ x ∈ openSquare z (1 / 2 * l), 0 ≤ ζ x) →
        IsQuotientSol (openSquare z (1 / 2 * l)) ρ k e θ 0 (fun _ => θ) ζ p →
        ∀ x ∈ openSquare z (1 / 4 * l), c * (θ * l ^ 2) ≤ ζ x ∧
          ∀ y ∈ openSquare z (1 / 4 * l), ζ x ≤ C * ζ y := by
  obtain ⟨δ₁, θ₁, C₁, hδ₁, hθ₁, hC₁, hM⟩ := hM
  obtain ⟨δ₂, θ₂, c, C₂, hδ₂, hθ₂, hc, hC₂, hP⟩ := hP 8 (by norm_num)
  refine ⟨min δ₁ δ₂, min θ₁ θ₂, c, C₁ + C₂ / c, by positivity, by positivity, hc, by positivity,
    fun η b ρ k e σ r δ z l hg hδ θ hθ hθ' ζ p hζ hζc hζ0 hζs => ?_⟩
  have hl := hg.side_pos
  set V := openSquare z (1 / 2 * l) with hV
  have hVo : IsOpen V := Spaces.isOpen_openSquare _ _
  have hVb : Bornology.IsBounded V := Spaces.isBounded_openSquare _ _
  have hVQ : V ⊆ openSquare z l := openSquare_mono z (by linarith)
  have h4V : openSquare z (1 / 4 * l) ⊆ V := openSquare_mono z (by linarith)
  have hgV := hg.gauge.mono hVo hVQ
  have hcV := hgV.isCoeff
  have heV : MemLp e ∞ (volume.restrict V) :=
    hg.memLp_residual.mono_measure (Measure.restrict_mono hVQ le_rfl)
  have := Spaces.isFiniteMeasure_openSquare z (1 / 2 * l)
  have := Spaces.isFiniteMeasure_openSquare z l
  -- the potential of the constant
  have hl2 : 0 < (l ^ 2)⁻¹ := by positivity
  obtain ⟨w, pw, hwc, hw, hws, -⟩ := hE V η b ρ k e r θ hVo hVb hg.eta_pos hg.measurable hg.norm_le
    hg.length_pos hgV heV hθ (fun _ => (l ^ 2)⁻¹) (memLp_const _)
  obtain ⟨hwb, hwc4⟩ := hP η b ρ k e σ r δ z l hg (hδ.trans (min_le_right _ _)) θ hθ
    (hθ'.trans (min_le_right _ _)) (fun _ => (l ^ 2)⁻¹) (memLp_const _) (fun _ => hl2.le)
    ((sourceNorm_const_le _ z hl).trans (by simp))
    (by
      rw [setIntegral_const, Hoelder.volume_real_openSquare z (by positivity), smul_eq_mul]
      rw [show (3 / 8 * l) ^ 2 * (l ^ 2)⁻¹ = 9 / 64 by field_simp; norm_num]
      norm_num) w pw hw hws
  have hw0 := nonneg_of_ae_nonneg hVo hwc (hwb.mono fun u hu => hu.1)
  have hwC : ∀ u ∈ V, w u ≤ C₂ := fun u hu => sub_nonneg.1
    (nonneg_of_ae_nonneg hVo (continuousOn_const.sub hwc)
      (hwb.mono fun u hu => sub_nonneg.2 hu.2) u hu)
  have hwc' : ∀ y ∈ openSquare z (1 / 4 * l), c ≤ w y := fun y hy => sub_nonneg.1
    (nonneg_of_ae_nonneg (Spaces.isOpen_openSquare _ _) ((hwc.mono h4V).sub continuousOn_const)
      (hwc4.mono fun u hu => sub_nonneg.2 hu) y hy)
  -- the difference solves the homogeneous equation
  set κ := θ * l ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hvH : IsH1 V (fun u => ζ u - κ * w u) (p - κ • pw) := hζ.sub (hw.toIsH1.const_smul κ)
  have hvc : ContinuousOn (fun u => ζ u - κ * w u) V := hζc.sub (hwc.const_mul κ)
  have hint : ∀ φ, IsTest V φ → ∫ u in V, (⟪flux ρ (-k) (p - κ • pw) u +
      (ζ u - κ * w u) • e u, ∇ φ u⟫ + θ * (ρ u * (ζ u - κ * w u)) * φ u) = 0 := by
    intro φ hφ
    rw [integral_quotient_sub hcV heV hζ hw.toIsH1 κ hφ,
      hζs.integral_eq hcV heV hζ (memLp_const _) hφ,
      hws.integral_eq hcV heV hw.toIsH1 (memLp_const _) hφ, integral_const_mul, integral_const_mul,
      hκ]
    field_simp
    ring
  have hvs : IsQuotientSol V ρ k e θ 0 0 (fun u => ζ u - κ * w u) (p - κ • pw) :=
    isQuotientSol_of_integral_eq hcV heV hvH MemLp.zero fun φ hφ => by simpa using hint φ hφ
  have hneg : IsH10 V (fun u => max (-(ζ u - κ * w u)) 0) _ :=
    Bg.H10Sandwich.proof V hVo _ (fun u => κ * w u) _ _ (hvH.neg.posPart hVo) (hw.const_smul κ) (by
      filter_upwards [ae_restrict_mem hVo.measurableSet] with u hu
      refine ⟨le_max_right _ _, max_le ?_ (mul_nonneg hκ0 (hw0 u hu))⟩
      have := hζ0 u hu
      linarith)
  have hv0 := nonneg_of_ae_nonneg hVo hvc (hC V η b ρ k e r θ hVo hVb hg.eta_pos hg.measurable
    hg.norm_le hg.length_pos hgV heV hθ _ _ hvH (fun φ hφ _ => (hint φ hφ).ge) ⟨_, hneg⟩)
  have hlow : ∀ y ∈ openSquare z (1 / 4 * l), κ * c ≤ ζ y := fun y hy =>
    (mul_le_mul_of_nonneg_left (hwc' y hy) hκ0).trans (sub_nonneg.1 (hv0 y (h4V hy)))
  refine fun x hx => ⟨by rw [mul_comm]; exact hlow x hx, fun y hy => ?_⟩
  have h1 := hM η b ρ k e σ r δ z l hg (hδ.trans (min_le_left _ _)) θ hθ
    (hθ'.trans (min_le_left _ _)) _ _ hvH hvc hv0 hvs x hx y hy
  have h2 : κ * w x ≤ C₂ / c * ζ y := by
    calc κ * w x ≤ κ * C₂ := mul_le_mul_of_nonneg_left (hwC x (h4V hx)) hκ0
      _ = C₂ / c * (κ * c) := by field_simp
      _ ≤ C₂ / c * ζ y := mul_le_mul_of_nonneg_left (hlow y hy) (by positivity)
  have h3 : 0 ≤ C₁ * (κ * w y) := mul_nonneg hC₁.le (mul_nonneg hκ0 (hw0 y (h4V hy)))
  linarith

end PlanarDrift.GoodHarnack
