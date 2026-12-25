module

public import PlanarDrift.Statements.Sharp.TestSplit
public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
public import PlanarDrift.Proofs.Bg.Hoelder.Square
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Elliptic.Coarse.Flux
public import PlanarDrift.Proofs.Elliptic.Coarse.Weak
public import PlanarDrift.Proofs.Elliptic.Dual.OneScale
public import PlanarDrift.Proofs.Elliptic.Norms.Dual

/-! `Sharp.Test.AffineSolution` ((13.4) and §13.1): the solution with the boundary
values `x₁` in a square of small excess. The identities come from the equation tested with
`w - x₁`, the bound of the energy from `TK.FluxGradient`, the weak norms from `TK.WeakNorm` and
`TK.NormsDual` with `α = 0`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.AffineSolution

variable {z : Plane} {l σ : ℝ} {ρ k : Plane → ℝ} {w : Plane → ℝ} {q : Plane → Plane}

lemma volume_real_ne_zero (hl : 0 < l) : volume.real (openSquare z l) ≠ 0 := by
  rw [Hoelder.volume_real_openSquare z hl.le]
  positivity

/-- The average of the gradient is `p`. -/
lemma average_grad (hl : 0 < l) (hq : MemLp q 2 (volume.restrict (openSquare z l)))
    (h0 : IsH10 (openSquare z l) (fun x => w x - x 0) (fun x => q x - unitX)) :
    ⨍ x in openSquare z l, q x = unitX := by
  have h := Bg.H10MeanGrad.proof _ (Spaces.isOpen_openSquare z l)
    (Spaces.isBounded_openSquare z l) _ _ h0
  rw [integral_sub (hq.integrable (by norm_num)) (integrable_const _), sub_eq_zero] at h
  rw [setAverage_eq, h, setIntegral_const, inv_smul_smul₀ (volume_real_ne_zero hl)]

/-- The energy is the average flux in the direction `p`, (13.4). -/
lemma energy_eq (hc : IsCoeff (openSquare z l) ρ k)
    (hq : MemLp q 2 (volume.restrict (openSquare z l)))
    (hsol : IsWeakSol (openSquare z l) ρ k 0 0 q)
    (h0 : IsH10 (openSquare z l) (fun x => w x - x 0) (fun x => q x - unitX)) :
    avgEnergy (openSquare z l) ρ q ^ 2 = ⟪unitX, ⨍ x in openSquare z l, flux ρ k q x⟫ := by
  have hF := hc.memLp_flux hq
  have h := Bg.WeakSolH10.proof _ ρ k 0 q 0 (Spaces.isOpen_openSquare z l) hc MemLp.zero
    MemLp.zero hq hsol _ _ h0
  simp only [inner_sub_right, Pi.zero_apply, zero_mul, inner_zero_left, sub_zero,
    integral_zero] at h
  rw [integral_sub (DirichletAux.integrable_inner hF hq)
    (DirichletAux.integrable_inner hF (memLp_const _)), sub_eq_zero] at h
  simp only [DirichletAux.inner_flux_self] at h
  rw [DualAux.avgEnergy_sq hc, setAverage_eq, setAverage_eq, h, real_inner_smul_right,
    ← integral_inner (hF.integrable (by norm_num)), smul_eq_mul]
  simp only [real_inner_comm]

/-- The equation `-σ Δ(w - x₁) = ∇·((𝐚 - σ)∇w)`, §13.1. -/
lemma isWeakSol_sub (hc : IsCoeff (openSquare z l) ρ k)
    (hq : MemLp q 2 (volume.restrict (openSquare z l)))
    (hsol : IsWeakSol (openSquare z l) ρ k 0 0 q) (y : Plane → ℝ) :
    IsWeakSol (openSquare z l) (fun _ => σ) 0 (fun x => flux ρ k q x - σ • q x)
      (fun x => (0 : Plane → ℝ) x - 0 * y x) (fun x => q x - unitX) := by
  intro φ hφ
  have hφ' := hφ.isH10.gradMemLp
  have h1 := hsol φ hφ
  have h2 := Bg.H10MeanGrad.proof _ (Spaces.isOpen_openSquare z l)
    (Spaces.isBounded_openSquare z l) _ _ hφ.isH10
  have h3 : ∫ x in openSquare z l, ⟪unitX, ∇ φ x⟫ = 0 := by
    rw [integral_inner (hφ'.integrable (by norm_num)), h2, inner_zero_right]
  have i1 := DirichletAux.integrable_inner (hc.memLp_flux hq) hφ'
  have i2 := (DirichletAux.integrable_inner hq hφ').const_mul σ
  have i3 := (DirichletAux.integrable_inner (memLp_const unitX) hφ').const_mul σ
  simp only [Pi.zero_apply, zero_mul, inner_zero_left, sub_zero, integral_zero] at h1
  simp only [flux, Pi.zero_apply, zero_mul, zero_smul, sub_zero, zero_sub] at i1 h1 ⊢
  simp only [inner_sub_left (_ - _) (σ • _), smul_sub, inner_sub_left (σ • _) (σ • _),
    real_inner_smul_left _ _ σ]
  rw [integral_neg, integral_sub i1 i2, integral_sub i2 i3, integral_const_mul,
    integral_const_mul, h1, h3]
  ring

/-- The bound of the energy, §13.1. -/
lemma avgEnergy_le {E : ℝ} (hl : 0 < l) (hc : IsCoeff (openSquare z l) ρ k)
    (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (hE : E ∈ Icc (0 : ℝ) 1)
    (hex : excess z l ρ k σ ≤ ENNReal.ofReal E) (hw : IsH1 (openSquare z l) w q)
    (hsol : IsWeakSol (openSquare z l) ρ k 0 0 q)
    (h0 : IsH10 (openSquare z l) (fun x => w x - x 0) (fun x => q x - unitX)) :
    avgEnergy (openSquare z l) ρ q ≤ 4 := by
  have hq := hw.gradMemLp
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have e1 := average_grad hl hq h0
  have e2 := energy_eq hc hq hsol h0
  have hZ := DualAux.avgEnergy_nonneg (openSquare z l) ρ q
  set Z := avgEnergy (openSquare z l) ρ q
  have h := TK.FluxGradient.proof z l σ ρ k hl hσ0 hc w q hw hsol
  have h' := h.trans (mul_le_mul' (mul_le_mul' le_rfl
    ((DualAux.defect_le_excess z l ρ k σ).trans hex)) le_rfl)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul
    (mul_nonneg (Real.sqrt_nonneg _) hE.1), ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hE.1) hZ)] at h'
  have e3 : ⨍ x in openSquare z l, (flux ρ k q x - σ • q x) =
      (⨍ x in openSquare z l, flux ρ k q x) - σ • unitX := by
    rw [← e1, setAverage_eq, setAverage_eq, setAverage_eq,
      integral_sub (g := fun x => σ • q x) ((hc.memLp_flux hq).integrable (by norm_num))
        ((hq.integrable (by norm_num)).smul σ), integral_smul, smul_sub, smul_comm σ]
  have hu : ‖unitX‖ = 1 := by simp
  have h4 := real_inner_le_norm unitX (⨍ x in openSquare z l, (flux ρ k q x - σ • q x))
  rw [hu, one_mul] at h4
  have h5 := h4.trans h'
  rw [e3, inner_sub_right, ← e2, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at h5
  have hs : √σ ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith [hσ.2])
  have h6 : √σ * E * Z ≤ 2 * Z :=
    mul_le_mul_of_nonneg_right (by nlinarith [hE.1, hE.2, Real.sqrt_nonneg σ]) hZ
  nlinarith [hσ.2]

end PlanarDrift.AffineSolution

namespace PlanarDrift

open AffineSolution

/-- (13.4) and §13.1. -/
theorem Sharp.Test.AffineSolution.proof : Sharp.Test.AffineSolution.Stmt := by
  obtain ⟨C₁, hC₁, hW⟩ := TK.WeakNorm.proof
  obtain ⟨C₂, hC₂, hD⟩ := TK.NormsDual.proof (1 / 10) (by norm_num) (by norm_num)
  have hp : 0 < C₁ * C₂ := mul_pos hC₁ hC₂
  refine ⟨4 + 8 * C₁ + 8 * (C₁ * C₂), by positivity, ?_⟩
  intro z l σ E ρ k hl hc hσ hE hex w q hw hsol h0
  have hq := hw.gradMemLp
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hZ4 := avgEnergy_le hl hc hσ hE hex hw hsol h0
  have hZ := DualAux.avgEnergy_nonneg (openSquare z l) ρ q
  have hl' : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  have hs : √σ ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith [hσ.2])
  have hN : negNorm (1 / 10) z l (fun x => flux ρ k q x - σ • q x) ≤
      ENNReal.ofReal (8 * C₁ * E) := by
    rw [← ENNReal.mul_le_mul_iff_right hl' ENNReal.ofReal_ne_top]
    refine (hW z l σ ρ k hl hσ0 hc w q hw hsol).trans
      ((mul_le_mul' (mul_le_mul' le_rfl hex) le_rfl).trans ?_)
    rw [DualAux.energyNorm_eq hl, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hE.1), ← ENNReal.ofReal_mul hl.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : √σ * avgEnergy (openSquare z l) ρ q ≤ 2 * 4 :=
      mul_le_mul hs hZ4 hZ (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hl.le hC₁.le) hE.1)
    linarith
  have hG : MemLp (fun x => flux ρ k q x - σ • q x) 2 (volume.restrict (openSquare z l)) :=
    (hc.memLp_flux hq).sub (hq.const_smul σ)
  have hF := hD z l σ 0 hl hσ le_rfl _ 0 _ _ hG MemLp.zero h0 (isWeakSol_sub hc hq hsol _)
  have hz : negNorm (1 / 10) z l (0 : Plane → ℝ) = 0 := by simp [negNorm]
  rw [hz, mul_zero, add_zero] at hF
  have hF' := hF.trans (mul_le_mul' le_rfl hN)
  rw [← ENNReal.ofReal_mul (by positivity), funNorm] at hF'
  have hCE : 0 ≤ C₁ * E := mul_nonneg hC₁.le hE.1
  have hCE' : 0 ≤ C₁ * C₂ * E := mul_nonneg hp.le hE.1
  refine ⟨average_grad hl hq h0, energy_eq hc hq hsol h0, by linarith, ?_, ?_, ?_⟩
  · refine (le_self_add.trans hF').trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hCE hl.le, mul_nonneg hE.1 hl.le]
  · rw [← ENNReal.mul_le_mul_iff_right hl' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hl.le]
    refine (le_add_self.trans hF').trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hCE hl.le, mul_nonneg hE.1 hl.le]
  · exact hN.trans (ENNReal.ofReal_le_ofReal (by linarith [hE.1]))

end PlanarDrift
