module

public import PlanarDrift.Proofs.Good.Potentials.Bound
public import PlanarDrift.Proofs.Good.Potentials.Lower
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `Good.PotentialMass` (`u.s8.potential.bounds`, (8.5), §8.4). The upper
bound is the one of the potential in `□` with the mass zero, by the order of the potentials. The
lower bound for the mass zero is `GoodPot.exists_lower_zero`. For a mass `θ > 0` the potential
changes by at most the potential of `Cθρ`, §8.4, which is small in `½□`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GoodPot

open Norms
open Spaces hiding isOpen_openSquare isBounded_openSquare

/-- The integral of a function over a square is at most `l²` times its norm. -/
theorem integral_le_funNorm {z : Plane} {l : ℝ} (hl : 0 < l) (s : ℝ) {φ : Plane → ℝ}
    {r : Plane → Plane} (hφ : IsH1 (openSquare z l) φ r) :
    ∫ x in openSquare z l, φ x ≤ l ^ 2 * (funNorm s z l φ r).toReal := by
  have := isProbabilityMeasure_squareMeasure (z := z) hl
  have hm : AEStronglyMeasurable φ (squareMeasure z l) :=
    hφ.memLp.aestronglyMeasurable.smul_measure _
  have hv : (volume (openSquare z l)).toReal = l ^ 2 := by
    rw [Hoelder.volume_openSquare, ENNReal.toReal_pow, ENNReal.toReal_ofReal hl.le]
  have h1 : ∫ x, φ x ∂squareMeasure z l = (l ^ 2)⁻¹ * ∫ x in openSquare z l, φ x := by
    rw [squareMeasure, integral_smul_measure, ENNReal.toReal_inv, hv, smul_eq_mul]
  have h2 : ∫ x, φ x ∂squareMeasure z l ≤ (funNorm s z l φ r).toReal := by
    calc _ ≤ ∫ x, ‖φ x‖ ∂squareMeasure z l :=
          (Real.le_norm_self _).trans (norm_integral_le_integral_norm _)
      _ = (eLpNorm φ 1 (squareMeasure z l)).toReal := by
          rw [eLpNorm_one_eq_lintegral_enorm hm, integral_norm_eq_lintegral_enorm hm]
      _ ≤ _ := ENNReal.toReal_mono (funNorm_ne_top hl _ hφ)
          ((eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)).trans le_self_add)
  rw [h1] at h2
  have hl2 : (0 : ℝ) < l ^ 2 := by positivity
  calc _ = l ^ 2 * ((l ^ 2)⁻¹ * ∫ x in openSquare z l, φ x) := by
        rw [mul_inv_cancel_left₀ hl2.ne']
    _ ≤ _ := by gcongr

/-- The density as a right side, §8.3, §8.4: its norm is at most `C l²`. -/
theorem exists_density_source (hN : Good.DensityNorm.Stmt) : ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ)
    (b : Plane → Plane) (ρ k : Plane → ℝ) (e : Plane → Plane) (σ r δ : ℝ) (z : Plane) (l c : ℝ),
    IsGaugedSquare η b ρ k e σ r δ z l → δ ≤ 1 → 0 ≤ c →
    sourceNorm (1 / 10) z l (source z l 0 fun x => c * ρ x) ≤ ENNReal.ofReal (C * (c * l ^ 2)) := by
  obtain ⟨C, hC, H⟩ := hN
  refine ⟨C + 1, by positivity, fun η b ρ k e σ r δ z l c h hδ hc => ?_⟩
  have hl := h.side_pos
  have hδ0 := h.delta_pos
  have := isProbabilityMeasure_squareMeasure (z := z) hl
  have hfin := Spaces.isFiniteMeasure_openSquare z l
  have h1 : IsH1 (openSquare z l) (fun _ => (1 : ℝ)) 0 := IsH1.const 1
  have hn : funNorm (1 / 10) z l (fun _ => (1 : ℝ)) 0 ≤ 1 := by
    have e1 : avgNorm 2 z l (fun _ => (1 : ℝ)) = 1 := by
      simp [avgNorm, eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _)]
    simp [funNorm, e1, negNorm]
  have hs := (H η b ρ k e σ r δ z l h _ _ h1).trans (mul_le_of_le_one_right' hn)
  refine sourceNorm_le (by positivity) fun φ s hφ => ?_
  have h2 := source_le hl (by positivity) hs hφ
  have h3 := integral_le_funNorm hl (1 / 10) hφ.toIsH1
  have hρ : MemLp ρ 2 (volume.restrict (openSquare z l)) :=
    (DirichletAux.memLp_rho h.gauge.isCoeff).mono_exponent le_top
  have i1 : Integrable (fun x => (ρ x - 1) * φ x) (volume.restrict (openSquare z l)) :=
    (hρ.sub (memLp_const 1)).integrable_mul hφ.memLp
  have i2 : Integrable φ (volume.restrict (openSquare z l)) := hφ.memLp.integrable (by norm_num)
  have e1 : source z l 0 (fun x => c * ρ x) φ s =
      c * ((∫ x in openSquare z l, (ρ x - 1) * φ x) + ∫ x in openSquare z l, φ x) := by
    rw [← integral_add i1 i2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.zero_apply, inner_zero_left]
    ring
  simp only [mul_one, Pi.zero_apply, inner_zero_left, sub_zero] at h2
  set N := (funNorm (1 / 10) z l φ s).toReal
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  rw [e1]
  calc c * ((∫ x in openSquare z l, (ρ x - 1) * φ x) + ∫ x in openSquare z l, φ x) ≤
        c * (C * 1 * l ^ 2 * N + l ^ 2 * N) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = _ := by ring

/-- The sum of two solutions with the mass zero. -/
theorem isQuotientSol_add {U : Set Plane} {ρ k : Plane → ℝ} {e : Plane → Plane}
    (hc : IsCoeff U ρ k) (he : MemLp e ∞ (volume.restrict U)) {q q' ζ ζ' : Plane → ℝ}
    {p p' : Plane → Plane} (hq : MemLp q 2 (volume.restrict U))
    (hq' : MemLp q' 2 (volume.restrict U)) (hζ : IsH1 U ζ p) (hζ' : IsH1 U ζ' p')
    (h : IsQuotientSol U ρ k e 0 0 q ζ p) (h' : IsQuotientSol U ρ k e 0 0 q' ζ' p') :
    IsQuotientSol U ρ k e 0 0 (fun x => q x + q' x) (fun x => ζ x + ζ' x) (p + p') := by
  intro φ hφ
  have e1 := h.integral_eq hc he hζ hq hφ
  have e2 := h'.integral_eq hc he hζ' hq' hφ
  have e3 := integral_quotient_sub (θ := 0) hc he hζ hζ' (-1) hφ
  have hs : IsH1 U (fun x => ζ x + ζ' x) (p + p') := by
    simpa [Pi.add_def] using IsH1.add hζ hζ'
  have i1 := integrable_inner_test (hc.neg.memLp_flux hs.gradMemLp) hφ
  have i2 := integrable_inner_test (memLp_smul_residual he hs.memLp) hφ
  have i3 := integrable_mul_test hq hφ
  have i4 := integrable_mul_test hq' hφ
  have i5 : Integrable (fun x => (q x + q' x) * φ x) (volume.restrict U) :=
    integrable_mul_test (hq.add hq') hφ
  have e4 : ∫ x in U, (q x + q' x) * φ x = (∫ x in U, q x * φ x) + ∫ x in U, q' x * φ x := by
    rw [← integral_add i3 i4]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [e1, e2] at e3
  have e5 : ∫ x in U, (⟪flux ρ (-k) (p - (-1 : ℝ) • p') x + (ζ x - -1 * ζ' x) • e x, ∇ φ x⟫ +
      0 * (ρ x * (ζ x - -1 * ζ' x)) * φ x) = (∫ x in U, ⟪flux ρ (-k) (p + p') x, ∇ φ x⟫) +
      ∫ x in U, ⟪(ζ x + ζ' x) • e x, ∇ φ x⟫ := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [neg_smul, one_smul, sub_neg_eq_add, neg_mul, one_mul, zero_mul, add_zero,
      inner_add_left]
  rw [e5] at e3
  simp only [Pi.zero_apply, add_zero, zero_mul, sub_zero]
  rw [integral_sub i5 i2, e4]
  linarith

end GoodPot

open GoodPot Norms

/-- `u.s8.potential.bounds`, (8.5), §8.4. -/
theorem Good.PotentialMass.proof_of (hE : Good.PotentialExists.Stmt) (hB : Good.PotentialBound.Stmt)
    (hO : Good.PotentialOrder.Stmt) (hU : Good.UnitSolution.Stmt) (hD : Good.DirichletSquare.Stmt)
    (hC : Good.QuotientComparison.Stmt) (hN : Good.DensityNorm.Stmt) :
    Good.PotentialMass.Stmt := by
  intro A hA
  obtain ⟨δ₁, c, hδ₁, hc, hlow⟩ := exists_lower_zero hE hD hU hC hA
  obtain ⟨δ₂, CB, hδ₂, hCB, hB⟩ := hB
  obtain ⟨CN, hCN, hN⟩ := exists_density_source hN
  have hA0 : 0 < A := by linarith
  set K := CB * (CN * (CB * A)) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min δ₁ (min δ₂ 1), c / (2 * K), c / 2, CB * A, by positivity, by positivity,
    by positivity, by positivity, ?_⟩
  intro η b ρ k e σ r δ z l h hδ θ hθ hθl f hf hf0 hfA hfm ζ p hζ heq
  simp only [le_min_iff] at hδ
  obtain ⟨d1, d2, d3⟩ := hδ
  have hl := h.side_pos
  have hS := Setting.of_square h
  have hc' := hS.gauge.isCoeff
  have hfin := Spaces.isFiniteMeasure_openSquare z l
  have hsub : openSquare z (1 / 2 * l) ⊆ openSquare z l := openSquare_mono z (by linarith)
  have hUo := isOpen_openSquare z (1 / 2 * l)
  have hVo := isOpen_openSquare z l
  have hS' := hS.mono hUo hsub
  have hf2 : MemLp f 2 (volume.restrict (openSquare z l)) := hf.mono_exponent le_top
  have hmono : volume.restrict (openSquare z (1 / 2 * l)) ≤ volume.restrict (openSquare z l) :=
    Measure.restrict_mono hsub le_rfl
  -- the potential in the large square and the upper bound
  obtain ⟨Z, P, -, hZ, hZeq, -⟩ := hE (openSquare z l) η b ρ k e r 0 hVo hS.bounded
    hS.eta_pos hS.measurable hS.norm_le hS.length_pos hS.gauge hS.residual le_rfl f hf
  have hZb := hB η b ρ k e σ r δ z l h d2 0 f A MemLp.zero hf2 hA0.le hfA Z P hZ hZeq
  have hup : ∀ (t : ℝ) (y : Plane → ℝ) (q : Plane → Plane), 0 ≤ t →
      IsH10 (openSquare z (1 / 2 * l)) y q →
      IsQuotientSol (openSquare z (1 / 2 * l)) ρ k e t 0 f y q →
      ∀ᵐ x ∂volume.restrict (openSquare z (1 / 2 * l)), 0 ≤ y x ∧ y x ≤ CB * A := by
    intro t y q ht hy hyeq
    filter_upwards [hZb, hO _ _ η b ρ k e r t 0 hUo hVo hsub hS.bounded hS.eta_pos hS.measurable
      hS.norm_le hS.length_pos hS.gauge hS.residual le_rfl ht f y Z q P hf2 hf0 hy hyeq hZ hZeq]
      with x h1 h2
    exact ⟨h2.1, h2.2.trans ((le_abs_self _).trans h1)⟩
  have hζb := hup θ ζ p hθ hζ heq
  refine ⟨hζb, ?_⟩
  -- the potential with the mass zero in the half square
  obtain ⟨ζ₀, p₀, -, hζ₀, hζ₀eq, -⟩ := hE (openSquare z (1 / 2 * l)) η b ρ k e r 0 hUo hS'.bounded
    hS.eta_pos hS.measurable hS.norm_le hS.length_pos hS'.gauge hS'.residual le_rfl f
    (hf.mono_measure hmono)
  have hζ₀b := hup 0 ζ₀ p₀ le_rfl hζ₀ hζ₀eq
  have hl0 := hlow η b ρ k e σ r δ z l h d1 f hf hf0 hfA hfm ζ₀ p₀ hζ₀ hζ₀eq
  -- the potential of a multiple of the density
  set m := θ * (CB * A) with hm
  have hm0 : 0 ≤ m := by positivity
  have hρ : MemLp (fun x => m * ρ x) ∞ (volume.restrict (openSquare z l)) :=
    (DirichletAux.memLp_rho hc').const_mul _
  have hρ2 : MemLp (fun x => m * ρ x) 2 (volume.restrict (openSquare z l)) :=
    hρ.mono_exponent le_top
  obtain ⟨X, R, -, hX, hXeq, -⟩ := hE (openSquare z l) η b ρ k e r 0 hVo hS.bounded
    hS.eta_pos hS.measurable hS.norm_le hS.length_pos hS.gauge hS.residual le_rfl _ hρ
  have hXb := hB η b ρ k e σ r δ z l h d2 0 _ _ MemLp.zero hρ2 (by positivity)
    (hN η b ρ k e σ r δ z l m h d3 hm0) X R hX hXeq
  have hpos : ∀ᵐ x ∂volume.restrict (openSquare z l), 0 ≤ m * ρ x := by
    filter_upwards [ae_restrict_mem hVo.measurableSet] with x hx
    exact mul_nonneg hm0 (hS.gauge.pos hVo hx).le
  have hX0 := ae_restrict_of_ae_restrict_of_subset hsub
    (hS.potential_nonneg hC le_rfl hρ2 hpos hX hXeq)
  have hsmall : CB * (CN * (m * l ^ 2)) ≤ c / 2 := by
    have h1 : CB * (CN * (m * l ^ 2)) = K * (θ * l ^ 2) := by rw [hK, hm]; ring
    rw [h1]
    calc K * (θ * l ^ 2) ≤ K * (c / (2 * K)) := by gcongr
      _ = c / 2 := by field_simp
  -- the comparison `ζ₀ ≤ ζ + X`
  have hf2' := hf2.mono_measure hmono
  have hq1 : MemLp (fun x => f x - θ * (ρ x * ζ x)) 2
      (volume.restrict (openSquare z (1 / 2 * l))) :=
    hf2'.sub ((hS'.gauge.isCoeff.memLp_mul hζ.memLp).const_mul θ)
  have heq1 : IsQuotientSol (openSquare z (1 / 2 * l)) ρ k e 0 0 (fun x => f x - θ * (ρ x * ζ x))
      ζ p := by
    intro φ hφ
    simpa using heq φ hφ
  have hX' := hX.toIsH1.mono hUo hsub
  have hsum := isQuotientSol_add hS'.gauge.isCoeff hS'.residual hq1 (hρ2.mono_measure hmono)
    hζ.toIsH1 hX' heq1 (hXeq.mono hVo.measurableSet hsub)
  have hsumH : IsH1 (openSquare z (1 / 2 * l)) (fun x => ζ x + X x) (p + R) := by
    simpa [Pi.add_def] using IsH1.add hζ.toIsH1 hX'
  have key := hS'.le_of_source_le hC le_rfl le_rfl hf2' (hq1.add (hρ2.mono_measure hmono)) ?_
    hζ₀ hζ₀eq hsumH hsum (hζ₀b.mono fun x hx => hx.1) ?_
  · have h4 : openSquare z (1 / 4 * l) ⊆ openSquare z (1 / 2 * l) :=
      openSquare_mono z (by linarith)
    filter_upwards [hl0, ae_restrict_of_ae_restrict_of_subset h4 key,
      ae_restrict_of_ae_restrict_of_subset h4 hXb] with x h1 h2 h3
    have := (le_abs_self _).trans h3
    linarith
  · filter_upwards [hζb, ae_restrict_mem hUo.measurableSet] with x hx hxU
    have h1 : 0 < ρ x := hS'.gauge.pos hUo hxU
    have h2 : θ * (ρ x * ζ x) ≤ θ * (ρ x * (CB * A)) := by gcongr; exact hx.2
    simp only [Pi.add_apply]
    rw [hm]
    linarith
  · filter_upwards [hζb, hX0] with x h1 h2
    exact add_nonneg h1.1 h2

end PlanarDrift
