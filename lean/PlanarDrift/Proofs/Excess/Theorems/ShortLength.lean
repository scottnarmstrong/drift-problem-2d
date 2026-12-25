module

public import PlanarDrift.Statements.Excess.Theorems
public import PlanarDrift.Statements.Good.Background
public import PlanarDrift.Proofs.Bg.Dirichlet.Basic

/-! Target `Drift.ShortLength` (§4.6), from `Good.SupDrift`: the function `u - h` solves the
problem with zero boundary values and the right side `f + σΔh - β·∇h`, which is in `L²(U)`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace MainSteps

variable {U : Set Plane}

/-- `∫ ∇h·∇φ = -∫ Δh φ` for `h ∈ H²(U)` and a test function `φ`. -/
theorem integral_inner_grad_of_isH2 {h : Plane → ℝ} {ph : Plane → Plane}
    {H : Fin 2 → Plane → Plane} (hh : IsH2 U h ph H) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∫ x in U, ⟪ph x, ∇ φ x⟫ = -∫ x in U, (H 0 x 0 + H 1 x 1) * φ x := by
  have i1 : ∀ i, Integrable (fun x => ph x i * fderiv ℝ φ x (EuclideanSpace.single i 1))
      (volume.restrict U) := fun i =>
    (hh.grad i).memLp.integrable_mul (hφ.memLp_fderiv_apply _ 2 _)
  have i2 : ∀ i, Integrable (fun x => H i x i * φ x) (volume.restrict U) := fun i =>
    (Spaces.memLp_apply (hh.grad i).gradMemLp i).integrable_mul (hφ.memLp 2 _)
  calc ∫ x in U, ⟪ph x, ∇ φ x⟫
      = ∫ x in U, (ph x 0 * fderiv ℝ φ x (EuclideanSpace.single 0 1) +
          ph x 1 * fderiv ℝ φ x (EuclideanSpace.single 1 1)) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [PiLp.inner_apply, Fin.sum_univ_two, Spaces.gradient_apply]
        simp [mul_comm]
    _ = -∫ x in U, (H 0 x 0 * φ x + H 1 x 1 * φ x) := by
        rw [integral_add (i1 0) (i1 1), integral_add (i2 0) (i2 1),
          (hh.grad 0).weakGrad φ hφ 0, (hh.grad 1).weakGrad φ hφ 1]
        ring
    _ = _ := by simp only [add_mul]

end MainSteps

open MainSteps

/-- §4.6: for a bounded drift the solution is bounded by the data. -/
theorem Drift.ShortLength.proof_of (hS : Good.SupDrift.Stmt) : Drift.ShortLength.Stmt := by
  intro U hU hb B
  obtain ⟨Cs, hS⟩ := hS U hU hb B
  set A : ℝ≥0∞ := volume U ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal Cs with hA
  have hAt : A ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by simp) hb.measure_lt_top.ne) ENNReal.ofReal_ne_top
  refine ⟨1 + A.toReal * (2 + |B|), by positivity, ?_⟩
  intro σ hσ β hβm hβ f h u p ph H hf hh hsol
  obtain ⟨P, q, h1, h2, h3⟩ := hsol
  have hσ0 : 0 ≤ σ := by linarith [hσ.1]
  have hβ' : ∀ᵐ x ∂volume.restrict U, ‖β x‖ ≤ |B| := hβ.mono fun x hx => hx.trans (le_abs_self B)
  have bβ : ∀ {F : Plane → Plane}, ∀ᵐ x ∂volume.restrict U, ‖⟪β x, F x⟫‖ ≤ |B| * ‖F x‖ :=
    fun {F} => hβ'.mono fun x hx => (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have mβ : ∀ {F : Plane → Plane}, MemLp F 2 (volume.restrict U) →
      MemLp (fun x => ⟪β x, F x⟫) 2 (volume.restrict U) := fun {F} hF =>
    (hF.norm.const_mul |B|).mono' (hβm.inner hF.aestronglyMeasurable) bβ
  have mH : ∀ i, MemLp (fun x => H i x i) 2 (volume.restrict U) := fun i =>
    Spaces.memLp_apply (hh.grad i).gradMemLp i
  have mL : MemLp (fun x => σ * (H 0 x 0 + H 1 x 1)) 2 (volume.restrict U) :=
    ((mH 0).add (mH 1)).const_mul σ
  set F : Plane → ℝ := fun x => f x + σ * (H 0 x 0 + H 1 x 1) - ⟪β x, ph x⟫ with hF
  have mF : MemLp F 2 (volume.restrict U) := (hf.memLp.add mL).sub (mβ hh.isH1.gradMemLp)
  have hsol' : SolvesDirichlet U σ β F 0 (fun x => u x - h x) := by
    refine ⟨fun x => P x - ph x, q, h1.sub hh.isH1, by simpa using h2, fun φ hφ => ?_⟩
    have mφ := hφ.memLp 2 (volume.restrict U)
    have mφ' := hφ.memLp_gradient 2 (volume.restrict U)
    have e1 := h3 φ hφ
    have e2 := integral_inner_grad_of_isH2 hh hφ
    have j1 : ∫ x in U, ⟪P x - ph x, ∇ φ x⟫ =
        (∫ x in U, ⟪P x, ∇ φ x⟫) - ∫ x in U, ⟪ph x, ∇ φ x⟫ := by
      simp only [inner_sub_left]
      exact integral_sub (DirichletAux.integrable_inner h1.gradMemLp mφ')
        (DirichletAux.integrable_inner hh.isH1.gradMemLp mφ')
    have j2 : ∫ x in U, ⟪β x, P x - ph x⟫ * φ x =
        (∫ x in U, ⟪β x, P x⟫ * φ x) - ∫ x in U, ⟪β x, ph x⟫ * φ x := by
      simp only [inner_sub_right, sub_mul]
      exact integral_sub ((mβ h1.gradMemLp).integrable_mul mφ)
        ((mβ hh.isH1.gradMemLp).integrable_mul mφ)
    have k1 : Integrable (fun x => f x * φ x) (volume.restrict U) := hf.memLp.integrable_mul mφ
    have k2 : Integrable (fun x => σ * ((H 0 x 0 + H 1 x 1) * φ x)) (volume.restrict U) :=
      (((mH 0).add (mH 1)).integrable_mul mφ).const_mul σ
    have k3 : Integrable (fun x => ⟪β x, ph x⟫ * φ x) (volume.restrict U) :=
      (mβ hh.isH1.gradMemLp).integrable_mul mφ
    have j3 : ∫ x in U, F x * φ x = (∫ x in U, f x * φ x) +
        σ * (∫ x in U, (H 0 x 0 + H 1 x 1) * φ x) - ∫ x in U, ⟪β x, ph x⟫ * φ x := by
      have k4 : Integrable (fun x => f x * φ x + σ * ((H 0 x 0 + H 1 x 1) * φ x))
        (volume.restrict U) := k1.add k2
      rw [← integral_const_mul, ← integral_add k1 k2, ← integral_sub k4 k3]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hF]
      ring
    rw [j1, j2, j3, e2, ← e1]
    ring
  have hsup := hS σ hσ β hβm hβ F _ mF hsol'
  set N := h1Norm U f p + h2Norm U h ph H with hN
  have n1 : eLpNorm f 2 (volume.restrict U) + eLpNorm ph 2 (volume.restrict U) +
      (eLpNorm (H 0) 2 (volume.restrict U) + eLpNorm (H 1) 2 (volume.restrict U)) ≤ N := by
    rw [hN, h2Norm, h1Norm, h1Norm, Fin.sum_univ_two, add_assoc]
    exact add_le_add le_self_add (add_le_add le_add_self le_rfl)
  have n2 : eLpNorm h 2 (volume.restrict U) ≤ N :=
    le_self_add.trans (le_self_add.trans le_add_self)
  have hFN : eLpNorm F 2 (volume.restrict U) ≤ ENNReal.ofReal (2 + |B|) * N := by
    have a1 : eLpNorm (fun x => σ * (H 0 x 0 + H 1 x 1)) 2 (volume.restrict U) ≤
        ENNReal.ofReal 2 *
          (eLpNorm (H 0) 2 (volume.restrict U) + eLpNorm (H 1) 2 (volume.restrict U)) := by
      have e : (fun x => σ * (H 0 x 0 + H 1 x 1)) =
          σ • ((fun x => H 0 x 0) + fun x => H 1 x 1) := by funext x; simp
      rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal hσ0]
      gcongr
      · exact hσ.2
      · refine (eLpNorm_add_le (by norm_num)).trans ?_
        gcongr
        · exact Spaces.eLpNorm_apply_le (hh.grad 0).gradMemLp.aestronglyMeasurable 0
        · exact Spaces.eLpNorm_apply_le (hh.grad 1).gradMemLp.aestronglyMeasurable 1
    have a2 : eLpNorm (fun x => ⟪β x, ph x⟫) 2 (volume.restrict U) ≤
        ENNReal.ofReal |B| * eLpNorm ph 2 (volume.restrict U) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (hβm.inner hh.isH1.gradMemLp.aestronglyMeasurable) bβ 2
    have a3 : ∀ X Y Z : ℝ≥0∞, X + Y + Z ≤ N → X + ENNReal.ofReal 2 * Z + ENNReal.ofReal |B| * Y ≤
        ENNReal.ofReal (2 + |B|) * N := by
      intro X Y Z hXYZ
      rw [ENNReal.ofReal_add (by norm_num) (abs_nonneg _), add_mul]
      have hX : X ≤ ENNReal.ofReal 2 * X := le_mul_of_one_le_left zero_le (by norm_num)
      refine add_le_add ?_ ?_
      · calc X + ENNReal.ofReal 2 * Z ≤ ENNReal.ofReal 2 * (X + Z) := by rw [mul_add]; gcongr
          _ ≤ _ := by
              gcongr
              exact le_trans (by gcongr; exact le_self_add) hXYZ
      · gcongr
        exact (le_add_self.trans le_self_add).trans hXYZ
    refine (eLpNorm_sub_le (by norm_num)).trans ?_
    refine le_trans ?_ (a3 _ _ _ n1)
    gcongr
    exact (eLpNorm_add_le (by norm_num)).trans (by gcongr)
  have hw : eLpNorm (fun x => u x - h x) 2 (volume.restrict U) ≤
      A * eLpNorm F 2 (volume.restrict U) := by
    have := eLpNorm_le_of_ae_enorm_bound (p := 2) h2.memLp.aestronglyMeasurable
      (hsup.mono fun x hx => by
        rwa [← Real.enorm_eq_ofReal_abs] at hx)
    rw [Measure.restrict_apply_univ, smul_eq_mul] at this
    exact this.trans_eq (by rw [hA]; ring)
  have e : u = (fun x => u x - h x) + h := by funext x; simp
  calc eLpNorm u 2 (volume.restrict U)
      ≤ eLpNorm (fun x => u x - h x) 2 (volume.restrict U) + eLpNorm h 2 (volume.restrict U) := by
        conv_lhs => rw [e]
        exact eLpNorm_add_le (by norm_num)
    _ ≤ A * (ENNReal.ofReal (2 + |B|) * N) + N := by gcongr; exact hw.trans (by gcongr)
    _ = ENNReal.ofReal (1 + A.toReal * (2 + |B|)) * N := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAt]
        ring

end PlanarDrift
