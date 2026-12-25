module

public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Proofs.Good.AssemblyMass
public import PlanarDrift.Proofs.Model.SetupSpace
public import PlanarDrift.Statements.Good.Exit

/-! Section 8, assembly of Proposition 8.8 (i), §8.3, from potentials in one square. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-! ### The norms of the constant function and of the density -/

/-- The function one, in units of the square, has a norm of at most one in `H^{-9/10}(□)`. -/
theorem sourceNorm_const_le (z : Plane) {l : ℝ} (hl : 0 < l) (s : ℝ) :
    sourceNorm s z l (source z l 0 fun _ => (l ^ 2)⁻¹) ≤ 1 := by
  refine iSup_le fun φ => iSup_le fun r => iSup_le fun hφ => iSup_le fun h1 => ?_
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have e : source z l 0 (fun _ => (l ^ 2)⁻¹) φ r = ∫ x, φ x ∂squareMeasure z l := by
    rw [← Norms.setAverage_eq_integral, setAverage_eq, measureReal_def,
      Norms.volume_openSquare z hl.le, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      ← integral_const_mul]
    simp [source]
  rw [e]
  have hm : MemLp φ 2 (squareMeasure z l) := (Norms.memLp_squareMeasure_iff hl).2 hφ.memLp
  calc ENNReal.ofReal (∫ x, φ x ∂squareMeasure z l) ≤ ‖∫ x, φ x ∂squareMeasure z l‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ eLpNorm φ 1 (squareMeasure z l) := by
        rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
        exact enorm_integral_le_lintegral_enorm _
    _ ≤ avgNorm 2 z l φ := 
        eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    _ ≤ 1 := le_self_add.trans h1

/-- The density, in units of the square, is close to one in `H^{-9/10}(□)`, §8.3. -/
theorem sourceNorm_density_le (hN : Good.DensityNorm.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ) (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane)
      (σ r δ : ℝ) (z : Plane) (l : ℝ), IsGaugedSquare η b ρ k e σ r δ z l →
      sourceNorm (1 / 10) z l (source z l 0 fun x => (l ^ 2)⁻¹ * ρ x) ≤
        ENNReal.ofReal (1 + C * δ) := by
  obtain ⟨C, hC, hN⟩ := hN
  refine ⟨C, hC, fun η b ρ k e σ r δ z l hg => ?_⟩
  have hl := hg.side_pos
  have hδ := hg.delta_pos
  have := Norms.isProbabilityMeasure_squareMeasure (z := z) hl
  have h1 := sourceNorm_const_le z hl (1 / 10)
  have h2 := hN η b ρ k e σ r δ z l hg (fun _ => (l ^ 2)⁻¹) 0 (IsH1.const _)
  have h3 : funNorm (1 / 10) z l (fun _ => (l ^ 2)⁻¹) (0 : Plane → Plane) =
      ENNReal.ofReal (l ^ 2)⁻¹ := by
    have h4 : negNorm (1 / 10) z l (0 : Plane → Plane) = 0 := Norms.negNorm_zero _
    rw [funNorm, h4, mul_zero, add_zero, avgNorm,
      eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _)]
    simp [Real.enorm_eq_ofReal (show 0 ≤ (l ^ 2)⁻¹ by positivity)]
  rw [h3, ← ENNReal.ofReal_mul (by positivity),
    show C * δ * l ^ 2 * (l ^ 2)⁻¹ = C * δ by field_simp] at h2
  refine iSup_le fun φ => iSup_le fun q => iSup_le fun hφ => iSup_le fun hφ1 => ?_
  have k1 : source z l 0 (fun _ => (l ^ 2)⁻¹) φ q ≤ 1 := by
    have := (le_iSup₂_of_le φ q (le_iSup₂_of_le hφ hφ1 le_rfl)).trans h1
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at this
  have k2 : source z l 0 (fun x => (ρ x - 1) * (l ^ 2)⁻¹) φ q ≤ C * δ := by
    have := (le_iSup₂_of_le φ q (le_iSup₂_of_le hφ hφ1 le_rfl)).trans h2
    rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  refine ENNReal.ofReal_le_ofReal ?_
  have i1 : Integrable φ (volume.restrict (openSquare z l)) := hφ.memLp.integrable one_le_two
  have i2 : Integrable (fun x => ρ x * φ x) (volume.restrict (openSquare z l)) :=
    (hg.gauge.isCoeff.memLp_mul hφ.memLp).integrable one_le_two
  have k3 : source z l 0 (fun x => (l ^ 2)⁻¹ * ρ x) φ q =
      source z l 0 (fun _ => (l ^ 2)⁻¹) φ q +
        source z l 0 (fun x => (ρ x - 1) * (l ^ 2)⁻¹) φ q := by
    simp only [source, Pi.zero_apply, inner_zero_left, sub_zero]
    have i3 : Integrable (fun x => (ρ x - 1) * (l ^ 2)⁻¹ * φ x)
        (volume.restrict (openSquare z l)) := by
      refine ((i2.sub i1).const_mul (l ^ 2)⁻¹).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply]
      ring
    rw [← integral_add (i1.const_mul _) i3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    ring
  linarith

/-! ### Zero boundary values -/

/-- Proposition 8.8 (i), §8.3, §8.3. -/
theorem Good.ExitDensity.proof_of (hG : Good.OfGood.Stmt) (hN : Good.DensityNorm.Stmt)
    (hP : Good.PotentialBound.Stmt) (hO : Good.PotentialOrder.Stmt)
    (hE : Good.PotentialExists.Stmt) (hM : Good.GaugeProduct.Stmt) (hA : Good.GaugeAdjoint.Stmt) :
    Good.ExitDensity.Stmt := by
  obtain ⟨CG, hCG, hG⟩ := hG
  obtain ⟨CN, hCN, hN⟩ := sourceNorm_density_le hN
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hP⟩ := hP
  have hCG0 : 0 < CG := by linarith
  refine ⟨δ₁ / CG, C₁ * (1 + CN * δ₁), by positivity, by positivity,
    fun η σ r δ b x S hgs hδ U hU hUS w p hw hws => ?_⟩
  have hg := hG η σ r δ b x S hgs
  have hS := hg.side_pos
  have hδ' : CG * δ ≤ δ₁ := by
    rw [le_div_iff₀ hCG0] at hδ
    linarith
  set ρ := density η b r with hρ
  set Q := openSquare x S with hQ
  have hQo : IsOpen Q := Spaces.isOpen_openSquare _ _
  have hQb : Bornology.IsBounded Q := Spaces.isBounded_openSquare _ _
  have hUQ : U ⊆ Q := hUS.trans (openSquare_mono x (by linarith))
  have hbm := Drift.measurable_coe b
  have hb1 := Drift.norm_value_le b
  have hgU := hg.gauge.mono hU hUQ
  have hρQ : ∀ y ∈ Q, 0 < ρ y := fun y hy => hg.gauge.pos hQo hy
  -- the statement for one right side
  suffices H : ∀ f : Plane → ℝ, (∀ y, 0 ≤ f y) → MemLp f ∞ (volume.restrict Q) →
      sourceNorm (1 / 10) x S (source x S 0 f) ≤ ENNReal.ofReal (1 + CN * δ₁) →
      IsWeakAdjointSol U η b 0 f w p →
      ∀ᵐ y ∂volume.restrict U, 0 ≤ w y ∧ w y ≤ C₁ * (1 + CN * δ₁) * ρ y by
    have hS2 : 0 < (S ^ 2)⁻¹ := by positivity
    rcases hws with hws | hws
    · refine H _ (fun _ => hS2.le) (memLp_top_const _) ((sourceNorm_const_le x hS _).trans ?_) hws
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by have : 0 < CN * δ₁ := by positivity
                                         linarith)
    · obtain ⟨M, hM0, hMb⟩ := hg.gauge.isCoeff.bounds
      have hρ0 : ∀ y, 0 ≤ ρ y := fun y => ENNReal.toReal_nonneg
      refine H _ (fun y => mul_nonneg hS2.le (hρ0 y)) ?_ ((hN η b _ _ _ σ r _ x S hg).trans
        (ENNReal.ofReal_le_ofReal (by gcongr))) hws
      refine memLp_top_of_bound (C := (S ^ 2)⁻¹ * M)
        (hg.gauge.isCoeff.aestronglyMeasurable_rho.const_mul _) (hMb.mono fun y hy => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hS2.le (hρ0 y))]
      exact mul_le_mul_of_nonneg_left hy.2.1 hS2.le
  intro f hf0 hfb hfn hwf
  have := Spaces.isFiniteMeasure_openSquare x S
  have hf2 : MemLp f 2 (volume.restrict Q) := hfb.mono_exponent le_top
  -- the quotient
  obtain ⟨q, hq⟩ := ((hM U η b ρ _ _ r hU hbm hb1 hg.length_pos hgU w p).1 hw).2
  have loc : ∀ {u : Plane → ℝ} {g : Plane → Plane}, IsH1 U u g → IsH1Loc U u g :=
    fun h z l hz => IsH1.mono (Spaces.isOpen_openSquare z l) (subset_closure.trans hz) h
  have hqs : IsQuotientSol U ρ (stream η b r) (residual η b r) 0 0 f (fun y => w y / ρ y) q := by
    refine (hA U η b ρ _ _ r hU hbm hb1 hg.length_pos hgU 0 w _ f p q (loc hw.toIsH1)
      (loc hq.toIsH1) ?_ (hf2.mono_measure (Measure.restrict_mono hUQ le_rfl))).1 hwf
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    rw [mul_div_cancel₀ _ (hρQ y (hUQ hy)).ne']
  -- the potential in the square
  obtain ⟨ζ, pz, -, hζ, hζs, -⟩ := hE Q η b ρ _ _ r 0 hQo hQb hg.eta_pos hbm hb1 hg.length_pos
    hg.gauge hg.memLp_residual le_rfl f hfb
  have h1 := hO U Q η b ρ _ _ r 0 0 hU hQo hUQ hQb hg.eta_pos hbm hb1 hg.length_pos hg.gauge
    hg.memLp_residual le_rfl le_rfl f _ ζ q pz hf2 hf0 hq hqs hζ hζs
  have h2 := hP η b ρ _ _ σ r _ x S hg hδ' 0 f (1 + CN * δ₁) MemLp.zero hf2 (by positivity) hfn ζ pz
    hζ hζs
  filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset hUS h2, ae_restrict_mem hU.measurableSet]
    with y hy1 hy2 hy
  have h3 := hρQ y (hUQ hy)
  have h4 : w y / ρ y ≤ C₁ * (1 + CN * δ₁) := hy1.2.trans ((le_abs_self _).trans hy2)
  exact ⟨by simpa [div_mul_cancel₀ _ h3.ne'] using mul_nonneg hy1.1 h3.le, (div_le_iff₀ h3).1 h4⟩

end PlanarDrift
