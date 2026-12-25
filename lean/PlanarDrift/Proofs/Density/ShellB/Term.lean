module

public import PlanarDrift.Proofs.Density.ShellB.Tiles
public import PlanarDrift.Statements.Model.Continuity

/-! The linear term `Z_s(a)` of an octave as a function of the centre `a` and of the drift: joint
measurability, and the sum of the octaves of a shell (§9.3). -/

public section

open MeasureTheory Set Metric
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.DensShellB

lemma continuous_gradient_potential (hR : Density.Ring.Stmt) {s : ℝ} (hs : 0 < s) :
    Continuous (∇ (ringPotential s)) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := hR.1 s hs
  exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (h.continuous_fderiv (by simp))

/-- `Z_s(a)` is measurable jointly in the drift and `a`. -/
lemma measurable_octaveTerm (hR : Density.Ring.Stmt) (hM : Model.Continuous.Stmt)
    (μ : Measure Drift) {η ℓ s : ℝ} (hη : 0 ≤ η) (hℓ : 0 < ℓ) (hs : 0 < s) :
    Measurable fun q : Drift × Plane => octaveTerm μ η ℓ s q.2 q.1 := by
  have h1 := (hM η ℓ hη hℓ).2.1
  have h2 := continuous_gradient_potential hR hs
  have h3 : Continuous fun q : (Drift × Plane) × Plane =>
      ⟪residual η q.1.1 ℓ q.2, ∇ (ringPotential s) (q.2 - q.1.2)⟫ :=
    (h1.comp (by fun_prop : Continuous fun q : (Drift × Plane) × Plane => (q.1.1, q.2))).inner
      (h2.comp (by fun_prop))
  have h4 : Measurable fun q : Drift × Plane =>
      ∫ x, ⟪residual η q.1 ℓ x, ∇ (ringPotential s) (x - q.2)⟫ :=
    (h3.measurable.stronglyMeasurable.integral_prod_right').measurable
  exact (h4.const_mul _).neg

/-- The sum of the octaves of the shell `j`, §9.3. -/
@[expose] noncomputable def octaveSum (μ : Measure Drift) (η Q : ℝ) (j : ℕ) (a : Plane)
    (b : Drift) : ℝ :=
  ∑ i ∈ Finset.range (shellOctaves η Q j),
    octaveTerm μ η (shellGauge η Q j i) (shellOctave η Q j i) a b

lemma shellLinear_eq (μ : Measure Drift) (η Q : ℝ) (j : ℕ) (b : Drift) :
    shellLinear μ η Q j b = ∫ a, shellWeight η Q j a * octaveSum μ η Q j a b := rfl

variable {η Q C : ℝ} {j : ℕ}

lemma Num.gauge_pos (H : Num η Q C j) (hη : 0 < η) (hQ : 0 < Q) (i : ℕ) :
    0 < shellGauge η Q j i := by
  have := coupling_pos hη hQ (shellTile η Q j)
  have := zero_lt_one.trans_le (H.octave_ge i)
  unfold shellGauge
  positivity

lemma measurable_octaveSum (hR : Density.Ring.Stmt) (hM : Model.Continuous.Stmt)
    (μ : Measure Drift) (H : Num η Q C j) (hη : 0 < η) (hQ : 0 < Q) :
    Measurable fun q : Drift × Plane => octaveSum μ η Q j q.2 q.1 :=
  Finset.measurable_fun_sum _ fun i _ => measurable_octaveTerm hR hM μ hη.le (H.gauge_pos hη hQ i)
    (zero_lt_one.trans_le (H.octave_ge i))

end PlanarDrift.DensShellB
