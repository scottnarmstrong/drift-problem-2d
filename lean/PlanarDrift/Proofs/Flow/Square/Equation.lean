module

public import PlanarDrift.Statements.Elliptic.Equations
public import PlanarDrift.Proofs.Good.AssemblyHarnack
public import PlanarDrift.Proofs.Flow.Comparison.Gauge

/-! The gauge at the length one as a local gauge, for every field and every strength `a ≥ 0`, and
the equation `(1+𝓛)w = 0` in the form (6.5) with `𝐠 = 0`, §7.1 (Section 7, Lemma 7.2). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace
open PlanarDrift.FlowComparison (isLocalGauge_one)

namespace PlanarDrift.FlowSquare

variable {a : ℝ} {b : Plane → Plane}

/-- The equation (6.5) restricts to a smaller open set. -/
theorem isPerturbedSol_mono {U V : Set Plane} (hU : MeasurableSet U) (hVU : V ⊆ U)
    {ρ k : Plane → ℝ} {e g : Plane → Plane} {c₁ c₂ c₃ : ℝ} {f : Plane → ℝ} {p : Plane → Plane}
    (h : IsPerturbedSol U ρ k e c₁ c₂ c₃ g f p) : IsPerturbedSol V ρ k e c₁ c₂ c₃ g f p :=
  IsWeakSol.mono hU hVU h

/-- A function in `H¹` of a square is in `H¹_loc`. -/
theorem isH1Loc_of_isH1 {U : Set Plane} {w : Plane → ℝ} {p : Plane → Plane} (h : IsH1 U w p) :
    IsH1Loc U w p := fun _ _ hs => h.mono (Norms.isOpen_openSquare _ _) (subset_closure.trans hs)

/-- §7.1: a solution of `(1+𝓛)w = 0` in a square solves (6.5) with `𝐠 = 0`. -/
theorem isPerturbedSol_of_resolvent (hP : TK.Primal.Stmt) (hL : Excess.LocalGauge.Stmt)
    (ha : 0 ≤ a) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) {z : Plane} {l : ℝ} (hl : 0 < l)
    {w : Plane → ℝ} {p : Plane → Plane} (hw : IsH1 (openSquare z l) w p)
    (h : IsWeakDriftSol (openSquare z l) a b 1 0 w p) :
    IsPerturbedSol (openSquare z l) (density a b 1) (stream a b 1) (residual a b 1) (-1) 0 (-1) 0
      w p := by
  have := hP (openSquare z l) a 1 1 b _ _ _ (Norms.isOpen_openSquare z l) one_pos hb hb1
    (isLocalGauge_one hL ha hb hb1 z hl) w 0 p 0 (isH1Loc_of_isH1 hw) (isH1Loc_of_isH1 IsH1.zero) h
  unfold IsPerturbedSol
  convert this using 2 <;> simp

/-- The equation `(1-σΔ)w = 0` as (6.5) for the field `σ I`. -/
theorem isPerturbedSol_of_laplace {σ : ℝ} (hσ : 0 < σ) {z : Plane} {l : ℝ}
    {w : Plane → ℝ} {p : Plane → Plane} (hw : IsH1 (openSquare z l) w p)
    (h : IsWeakDriftSol (openSquare z l) 0 b σ⁻¹ 0 w p) :
    IsPerturbedSol (openSquare z l) (fun _ => σ) (fun _ => 0) (fun _ => 0) 0 0 (-1) 0 w p := by
  intro φ hφ
  have h1 : Integrable (fun x => ⟪p x, ∇ φ x⟫) (volume.restrict (openSquare z l)) :=
    Norms.integrable_inner hw.gradMemLp (hφ.memLp_gradient 2 _)
  have h2 : Integrable (fun x => w x * φ x) (volume.restrict (openSquare z l)) :=
    hw.memLp.integrable_mul (hφ.memLp 2 _)
  have h3 := h φ hφ
  have e1 : (fun x => ⟪p x, ∇ φ x⟫ + (0 * ⟪b x, p x⟫ + σ⁻¹ * w x) * φ x) =
      fun x => ⟪p x, ∇ φ x⟫ + σ⁻¹ * (w x * φ x) := by ext x; ring
  rw [e1, integral_add h1 (h2.const_mul _), integral_const_mul] at h3
  simp only [Pi.zero_apply, zero_mul, integral_zero] at h3
  have e2 : (fun x => ⟪flux (fun _ => σ) (fun _ => 0) p x, ∇ φ x⟫) =
      fun x => σ * ⟪p x, ∇ φ x⟫ := by ext x; simp [flux]
  have e3 : (fun x => (0 * ⟪(0 : Plane), p x⟫ + -1 * w x) * φ x -
      ⟪(0 * w x) • (0 : Plane) + (0 : Plane → Plane) x, ∇ φ x⟫) = fun x => -1 * (w x * φ x) := by
    ext x; simp
  simp only [e2, e3, integral_const_mul]
  field_simp at h3
  linarith

end PlanarDrift.FlowSquare

end
