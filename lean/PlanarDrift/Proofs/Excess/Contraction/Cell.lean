module

public import PlanarDrift.Proofs.Excess.Contraction.Tools
public import PlanarDrift.Statements.Excess.FluxDefect
public import PlanarDrift.Statements.Elliptic.Coarse

/-! The comparison of an `𝐚`-harmonic function in one square with the first function of the pair of
the square and the average of its gradient: the inequalities in Steps 2 and 3 of the proof of
Lemma 12.2 for a single cell, §12.2 and §12.2. Used for `Excess.CellPairs` and
`Excess.Block`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.Contraction

variable {ρ k : Plane → ℝ} {z : Plane} {l σ E : ℝ}

/-- (3.11) for a bound of the defect. -/
lemma norm_flux_sub_le (hFG : TK.FluxGradient.Stmt) (hl : 0 < l)
    (hc : IsCoeff (openSquare z l) ρ k) (hσ : 0 < σ) (hE : 0 ≤ E)
    (hd : defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E) {v : Plane → ℝ} {p : Plane → Plane}
    (hv : IsH1 (openSquare z l) v p) (hs : IsWeakSol (openSquare z l) ρ k 0 0 p) :
    ‖⨍ x in openSquare z l, (flux ρ k p x - σ • p x)‖ ≤
      √σ * E * avgEnergy (openSquare z l) ρ p := by
  have h := hFG z l σ ρ k hl hσ hc v p hv hs
  have h2 : ‖⨍ x in openSquare z l, (flux ρ k p x - σ • p x)‖ₑ ≤
      ENNReal.ofReal (√σ * E * avgEnergy (openSquare z l) ρ p) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    refine h.trans ?_
    gcongr
  rw [← ofReal_norm] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (avgEnergy_nonneg _ _ _))).1 h2

/-- The three estimates in one square, for a bound `E ≤ 1` of the defect: the average of the
gradient, the distance to the pair in energy, and the average of the flux. In the last one `E'` is
any bound of the defect. -/
theorem cell_estimates (hFG : TK.FluxGradient.Stmt) (hPE : Excess.PairEnergy.Stmt)
    (hFP : Excess.FluxDefectPair.Stmt) (hW : Bg.WeakSolH10.Stmt) (hl : 0 < l)
    (hc : IsCoeff (openSquare z l) ρ k) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hE : E ∈ Icc (0 : ℝ) 1)
    (hd : defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E) {v : Plane → ℝ} {Dv : Plane → Plane}
    (hv : IsH1 (openSquare z l) v Dv) (hs : IsWeakSol (openSquare z l) ρ k 0 0 Dv)
    {u w φ : Plane → ℝ} {Du Dw Dφ : Plane → Plane}
    (hP : IsPair (openSquare z l) ρ k σ (⨍ x in openSquare z l, Dv x) u w φ Du Dw Dφ) :
    ‖⨍ x in openSquare z l, Dv x‖ ^ 2 ≤ 8 * avgEnergy (openSquare z l) ρ Dv ^ 2 ∧
    avgEnergy (openSquare z l) ρ (fun x => Dv x - Du x) ^ 2 ≤
      avgEnergy (openSquare z l) ρ Dv ^ 2 - σ * ‖⨍ x in openSquare z l, Dv x‖ ^ 2 +
        3 * E * avgEnergy (openSquare z l) ρ Dv ^ 2 ∧
    ∀ E' : ℝ, 0 ≤ E' → defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal E' →
      ‖⨍ x in openSquare z l, (flux ρ k Dv x - σ • Dv x)‖ ≤
        ‖matVec (fluxDefect (openSquare z l) ρ k σ) (⨍ x in openSquare z l, Dv x)‖ +
          √σ * E' * avgEnergy (openSquare z l) ρ (fun x => Dv x - Du x) := by
  have hσ0 : 0 < σ := by linarith [hσ.1]
  set U := openSquare z l with hU
  set p := ⨍ x in U, Dv x with hp
  have fin : ∀ {f : Plane → Plane}, MemLp f 2 (volume.restrict U) → IntegrableOn f U :=
    fun hf => hf.integrable one_le_two
  have iv := fin hv.gradMemLp
  have ivs : IntegrableOn (fun x => σ • Dv x) U := iv.smul σ
  have ifv := fin (memLp_flux hc hv.gradMemLp)
  have hDu := hP.isH1_left.gradMemLp
  have iu := fin hDu
  have ius : IntegrableOn (fun x => σ • Du x) U := iu.smul σ
  have ifu := fin (memLp_flux hc hDu)
  have hsub : IsH1 U (v - u) (fun x => Dv x - Du x) := hv.sub hP.isH1_left
  have hssub := weakSol_sub hc hv.gradMemLp hDu hs hP.harmonic_left
  obtain ⟨-, hpair⟩ := hFP z l hl ρ k σ E hc hσ hE.1 hd
  obtain ⟨hF, hw, -⟩ := hpair p u w φ Du Dw Dφ hP
  have hen := hPE z l hl ρ k σ hc p u w φ Du Dw Dφ hP v Dv hv
  rw [← hU] at hen
  have h0 : ⨍ x in U, ⟪flux ρ k Dv x, Dφ x⟫ = 0 := by
    rw [setAverage_eq, integral_test hW (Norms.isOpen_openSquare z l) hc hv.gradMemLp hs hP.isH10,
      smul_zero]
  set g := ⨍ x in U, (flux ρ k Dv x - σ • Dv x) with hg
  have hplus : ⨍ x in U, (flux ρ k Dv x + σ • Dv x) = g + (2 * σ) • p := by
    rw [average_add ifv ivs, hg, average_sub ifv ivs, average_smul, ← hp, two_mul, add_smul]
    abel
  rw [h0, hplus, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ← avgEnergy_sq hc, ← avgEnergy_sq hc, ← avgEnergy_sq hc] at hen
  have hgle : ‖g‖ ≤ √σ * E * avgEnergy U ρ Dv := norm_flux_sub_le hFG hl hc hσ0 hE.1 hd hv hs
  have hpg : |⟪p, g⟫| ≤ ‖p‖ * (√σ * E * avgEnergy U ρ Dv) :=
    (abs_real_inner_le_norm p g).trans (mul_le_mul_of_nonneg_left hgle (norm_nonneg _))
  have hX : 0 ≤ avgEnergy U ρ (fun x => Dv x - Du x) ^ 2 := sq_nonneg _
  have hZ : 0 ≤ avgEnergy U ρ Dv := avgEnergy_nonneg _ _ _
  have hW2 : avgEnergy U ρ Dw ^ 2 ≤ (√σ / 2 * E * ‖p‖) ^ 2 :=
    pow_le_pow_left₀ (avgEnergy_nonneg _ _ _) hw 2
  -- the arithmetic, with `y = √σ |p|`
  set Z := avgEnergy U ρ Dv
  set y := √σ * ‖p‖ with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y ^ 2 = σ * ‖p‖ ^ 2 := by rw [hy, mul_pow, Real.sq_sqrt hσ0.le]
  have e1 : ‖p‖ * (√σ * E * Z) = E * (Z * y) := by rw [hy]; ring
  have e2 : (√σ / 2 * E * ‖p‖) ^ 2 = E ^ 2 * (y ^ 2 / 4) := by rw [hy]; ring
  rw [e1] at hpg
  rw [e2] at hW2
  have a1 := (abs_le.1 hpg).1
  have hZy : 0 ≤ Z * y := mul_nonneg hZ hy0
  have b1 : E * (Z * y) ≤ Z * y := mul_le_of_le_one_left hZy hE.2
  have b2 : E ^ 2 * (y ^ 2 / 4) ≤ E * (y ^ 2 / 4) :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one hE.1 hE.2 two_ne_zero) (by positivity)
  have b3 : E * (y ^ 2 / 4) ≤ y ^ 2 / 4 := mul_le_of_le_one_left (by positivity) hE.2
  have hyZ : y ^ 2 ≤ 4 * Z ^ 2 := by
    have := two_mul_le_add_sq Z (y / 2)
    linarith only [this, hen, hX, hy2, a1, b1, b2, b3, hW2]
  have hyZ' : y ≤ 2 * Z := by
    refine le_of_sq_le_sq ?_ (by linarith only [hZ])
    calc y ^ 2 ≤ 4 * Z ^ 2 := hyZ
      _ = (2 * Z) ^ 2 := by ring
  refine ⟨?_, ?_, fun E' hE' hd' => ?_⟩
  · have : 1 / 2 * ‖p‖ ^ 2 ≤ σ * ‖p‖ ^ 2 := mul_le_mul_of_nonneg_right hσ.1 (sq_nonneg _)
    linarith only [this, hyZ, hy2]
  · have c1 : Z * y ≤ Z * (2 * Z) := mul_le_mul_of_nonneg_left hyZ' hZ
    have c2 : E * (Z * y) ≤ E * (Z * (2 * Z)) := mul_le_mul_of_nonneg_left c1 hE.1
    have c3 : E * (y ^ 2 / 4) ≤ E * Z ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hyZ]) hE.1
    linarith only [hen, hy2, a1, b2, c2, c3, hW2]
  · have h1 := norm_flux_sub_le hFG hl hc hσ0 hE' hd' hsub hssub
    have h2 : g = matVec (fluxDefect U ρ k σ) p +
        ⨍ x in U, (flux ρ k (fun y => Dv y - Du y) x - σ • (Dv x - Du x)) := by
      have i1 : IntegrableOn (fun x => flux ρ k Du x - σ • Du x) U := ifu.sub ius
      rw [hF, ← hU, ← average_add i1]
      · refine congrArg _ (funext fun x => ?_)
        simp only [flux_sub, smul_sub]; abel
      · exact (fin (memLp_flux hc hsub.gradMemLp)).sub ((fin hsub.gradMemLp).smul σ)
    rw [h2]
    exact (norm_add_le _ _).trans (by gcongr)

end PlanarDrift.Contraction
