module

public import PlanarDrift.Statements.Excess.Theorems
public import PlanarDrift.Proofs.Bg.Basic.L2
public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
public import PlanarDrift.Proofs.Bg.Spaces.Facts

/-! Target `Drift.DiffusivityChange` (§4.6): the solutions of `-σΔv = f` for two values of
`σ`. The difference is tested with itself, and Poincaré's inequality is used in a square which
contains `U`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

/-- §4.6: the change of the diffusivity. -/
theorem Drift.DiffusivityChange.proof : Drift.DiffusivityChange.Stmt := by
  intro U hU hb
  obtain ⟨CP, hCP, hP⟩ := Bg.Poincare.proof
  obtain ⟨l, hl, hUl⟩ := Spaces.exists_subset_openSquare hb
  refine ⟨CP * l ^ 2 * 4, by positivity, ?_⟩
  intro σ hσ σ' hσ' f h v v' p hf hv hv'
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hσ0' : 0 < σ' := by linarith [hσ'.1]
  obtain ⟨p₁, q₁, a1, a2, a3⟩ := hv
  obtain ⟨p₂, q₂, b1, b2, b3⟩ := hv'
  -- the difference is in `H¹₀`
  have hz : IsH10 U (fun x => v x - v' x) (fun x => q₁ x - q₂ x) :=
    (a2.sub b2).congr_ae (.of_forall fun x => by simp) (.of_forall fun x => rfl)
  have hgr : (fun x => p₁ x - p₂ x) =ᵐ[volume.restrict U] fun x => q₁ x - q₂ x :=
    (a1.sub b1).grad_unique hU hz.toIsH1
  set z : Plane → ℝ := fun x => v x - v' x
  set r : Plane → Plane := fun x => q₁ x - q₂ x with hr
  set c : ℝ := σ⁻¹ - σ'⁻¹ with hc
  have hcoeff : IsCoeff U (fun _ => 1) 0 :=
    ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, 1, one_pos,
      .of_forall fun x => by simp⟩
  have hflux : ∀ x, flux (fun _ => 1) 0 r x = r x := fun x => by simp [flux]
  have hweak : IsWeakSol U (fun _ => 1) 0 0 (fun x => c * f x) r := by
    intro φ hφ
    have mφ := hφ.memLp_gradient 2 (volume.restrict U)
    have e1 := a3 φ hφ
    have e2 := b3 φ hφ
    simp only [Pi.zero_apply, inner_zero_left, zero_mul, integral_zero, add_zero] at e1 e2
    simp only [hflux, Pi.zero_apply, inner_zero_left, sub_zero, mul_assoc]
    rw [integral_const_mul]
    calc ∫ x in U, ⟪r x, ∇ φ x⟫ = ∫ x in U, (⟪p₁ x, ∇ φ x⟫ - ⟪p₂ x, ∇ φ x⟫) := by
          refine integral_congr_ae (hgr.mono fun x hx => ?_)
          simp only at hx
          simp only [← hx, inner_sub_left]
      _ = (∫ x in U, ⟪p₁ x, ∇ φ x⟫) - ∫ x in U, ⟪p₂ x, ∇ φ x⟫ :=
          integral_sub (DirichletAux.integrable_inner a1.gradMemLp mφ)
            (DirichletAux.integrable_inner b1.gradMemLp mφ)
      _ = c * ∫ x in U, f x * φ x := by
          rw [hc, sub_mul, ← e1]
          nth_rewrite 2 [e1]
          rw [← e2]
          field_simp
  have key := Bg.WeakSolH10.proof U _ _ _ _ _ hU hcoeff MemLp.zero (hf.memLp.const_mul c)
    hz.gradMemLp hweak z r hz
  simp only [hflux, Pi.zero_apply, inner_zero_left, sub_zero, mul_assoc,
    real_inner_self_eq_norm_sq] at key
  rw [integral_const_mul] at key
  have hpo := (hP 0 l hl z r).1 U hU hUl hz
  have hcs := Basic.abs_integral_mul_le hf.memLp hz.memLp
  have hsz : ∫ x in U, ‖z x‖ ^ 2 = ∫ x in U, z x ^ 2 := by simp only [Real.norm_eq_abs, sq_abs]
  set F := √(∫ x in U, ‖f x‖ ^ 2) with hF
  set Z := √(∫ x in U, ‖z x‖ ^ 2) with hZ
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hZ2 : Z ^ 2 = ∫ x in U, z x ^ 2 := by
    rw [← hsz]; exact Real.sq_sqrt (integral_nonneg fun x => by positivity)
  have hcb : |c| ≤ 4 * |σ - σ'| := by
    have e : c = (σ' - σ) * (σ⁻¹ * σ'⁻¹) := by rw [hc]; field_simp
    have h1 : σ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hσ0 two_pos]; linarith [hσ.1]
    have h2 : σ'⁻¹ ≤ 2 := by rw [inv_le_comm₀ hσ0' two_pos]; linarith [hσ'.1]
    rw [e, abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < σ⁻¹ * σ'⁻¹), mul_comm]
    gcongr
    calc σ⁻¹ * σ'⁻¹ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  have h1 : Z ^ 2 ≤ CP * l ^ 2 * (4 * |σ - σ'| * (F * Z)) := by
    rw [hZ2]
    refine hpo.trans ?_
    rw [key]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (by positivity)
    rw [abs_mul]
    exact mul_le_mul hcb hcs (abs_nonneg _) (by positivity)
  have h2 : Z ≤ CP * l ^ 2 * 4 * |σ - σ'| * F := by
    rcases hZ0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right ?_ h0
      calc Z * Z = Z ^ 2 := (sq Z).symm
        _ ≤ _ := h1
        _ = _ := by ring
  rw [eLpNorm_two_eq_ofReal_sqrt hz.memLp]
  calc ENNReal.ofReal Z ≤ ENNReal.ofReal (CP * l ^ 2 * 4 * |σ - σ'| * F) :=
        ENNReal.ofReal_le_ofReal h2
    _ = ENNReal.ofReal (CP * l ^ 2 * 4 * |σ - σ'|) * eLpNorm f 2 (volume.restrict U) := by
        rw [ENNReal.ofReal_mul (by positivity), eLpNorm_two_eq_ofReal_sqrt hf.memLp]
    _ ≤ _ := by unfold h1Norm; gcongr; exact le_self_add

end PlanarDrift
