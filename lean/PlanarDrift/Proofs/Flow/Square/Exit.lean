module

public import PlanarDrift.Proofs.Flow.Square.Decay
public import PlanarDrift.Proofs.Model.KilledB.Order

/-! `Flow.Exit.Stmt` (`u.s7.exit`, first part, §7.1): the exit probability of a square solves
`(1+𝓛)w = 0` and is at most one, so Lemma 7.2 applies to it. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.FlowSquare

variable {η r : ℝ} {b : Plane → Plane} {U : Set Plane}

theorem exitProb_eq (U : Set Plane) (η : ℝ) (b : Plane → Plane) (r : ℝ) (x : Plane) :
    exitProb U η b r x = 1 - (r ^ 2)⁻¹ * killedSol U η b (r ^ 2)⁻¹ (fun _ => 1) x := by
  rw [← KilledB.killedMean_eq, killedMean, exitProb, integral_const, smul_eq_mul, mul_one]

/-- If `(θ+𝓛)u = 1`, then `(θ+𝓛)(1-θu) = 0`. -/
theorem one_sub_sol {θ : ℝ} {u : Plane → ℝ} {p : Plane → Plane} (hu : IsH1 U u p)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (hs : IsWeakDriftSol U η b θ (fun _ => 1) u p) :
    IsWeakDriftSol U η b θ 0 (fun x => 1 - θ * u x) fun x => -(θ • p x) := by
  intro φ hφ
  have hp2 := hu.gradMemLp
  have hbp : MemLp (fun x => ⟪b x, p x⟫) 2 (volume.restrict U) :=
    MemLp.of_le hp2 (hb.aestronglyMeasurable.inner hp2.aestronglyMeasurable) (.of_forall fun x =>
      (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb1 x)))
  have hq : MemLp (fun x => η * ⟪b x, p x⟫ + θ * u x) 2 (volume.restrict U) :=
    (hbp.const_mul η).add (hu.memLp.const_mul θ)
  have j1 : Integrable (fun x => ⟪p x, ∇ φ x⟫) (volume.restrict U) :=
    DirichletAux.integrable_inner hp2 (hφ.memLp_gradient 2 _)
  have j2 : Integrable (fun x => (η * ⟪b x, p x⟫ + θ * u x) * φ x) (volume.restrict U) :=
    hq.integrable_mul (hφ.memLp 2 _)
  have i1 : Integrable (fun x => ⟪p x, ∇ φ x⟫ + (η * ⟪b x, p x⟫ + θ * u x) * φ x)
      (volume.restrict U) :=
    j1.add j2
  have i2 : Integrable φ (volume.restrict U) := memLp_one_iff_integrable.1 (hφ.memLp 1 _)
  have hs' := hs φ hφ
  set F := fun x => ⟪p x, ∇ φ x⟫ + (η * ⟪b x, p x⟫ + θ * u x) * φ x with hF
  have e : ∀ x, ⟪-(θ • p x), ∇ φ x⟫ + (η * ⟪b x, -(θ • p x)⟫ + θ * (1 - θ * u x)) * φ x =
      -θ * F x + θ * φ x := fun x => by
    rw [hF, inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have h1 : ∫ x in U, F x = ∫ x in U, φ x := by simpa only [one_mul] using hs'
  have h2 : ∫ x in U, (0 : Plane → ℝ) x * φ x = 0 := by simp
  rw [h2]
  simp only [e]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, h1]
  ring

/-- §7.1: the exit probability of a bounded open set solves `(θ+𝓛)w = 0`, `θ = r⁻²`, and
`1 - w` has zero boundary values. -/
theorem exitProb_sol (hK : Killed.Solves.Stmt) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hr : 0 < r) (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    ContinuousOn (exitProb U η b r) U ∧ (∀ x ∉ U, exitProb U η b r x = 1) ∧
      ∃ p, IsH1 U (exitProb U η b r) p ∧ IsH10 U (fun x => 1 - exitProb U η b r x) (fun x => -p x) ∧
        IsWeakDriftSol U η b (r ^ 2)⁻¹ 0 (exitProb U η b r) p := by
  have hθ : 0 < (r ^ 2)⁻¹ := by positivity
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hUb.measure_lt_top⟩
  obtain ⟨_, h0, hc, p, hp, hs, _⟩ := hK U η (r ^ 2)⁻¹ b hU (.inl hθ) hb hb1 (fun _ => 1)
    (memLp_const 1)
  have hw := funext (exitProb_eq U η b r)
  rw [hw]
  generalize (r ^ 2)⁻¹ = θ at *
  generalize killedSol U η b θ (fun _ => 1) = u at *
  have hθp := hp.const_smul θ
  have h1 : IsH1 U (fun _ => (1 : ℝ)) fun _ => 0 := IsH1.const 1
  have hwp := h1.sub hθp.toIsH1
  have e1 : (fun _ => (1 : ℝ)) - θ • u = fun x => 1 - θ * u x := by ext x; simp
  have e2 : (fun _ => (0 : Plane)) - θ • p = fun x => -(θ • p x) := by ext x; simp
  have e3 : θ • u = fun x => 1 - (1 - θ * u x) := by ext x; simp
  have e4 : θ • p = fun x => - -(θ • p x) := by ext x; simp
  rw [e1, e2] at hwp
  rw [e3, e4] at hθp
  exact ⟨continuousOn_const.sub (continuousOn_const.mul hc), fun x hx => by simp [h0 x hx],
    _, hwp, hθp, one_sub_sol hp.toIsH1 hb hb1 hs⟩

/-- A linear factor is absorbed by the exponential. -/
theorem mul_exp_le {c t : ℝ} (hc : 0 < c) :
    t * Real.exp (-(c * t)) ≤ 2 / c * Real.exp (-(c / 2 * t)) := by
  have h1 := Real.add_one_le_exp (c / 2 * t)
  have h2 : Real.exp (-(c * t)) = Real.exp (-(c / 2 * t)) * Real.exp (-(c / 2 * t)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : t ≤ 2 / c * Real.exp (c / 2 * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  calc _ ≤ 2 / c * Real.exp (c / 2 * t) * Real.exp (-(c * t)) := by gcongr
    _ = 2 / c * Real.exp (-(c / 2 * t)) * (Real.exp (c / 2 * t) * Real.exp (-(c / 2 * t))) := by
        rw [h2]; ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end PlanarDrift.FlowSquare

open PlanarDrift.FlowSquare

namespace PlanarDrift

/-- `u.s7.exit`, first part, §7.1. -/
theorem Flow.Exit.proof_of (hK : Killed.Solves.Stmt) (hO : Killed.Order.Stmt) :
    Flow.Exit.Stmt := by
  obtain ⟨δ₀, C, c, hδ₀, hc, h⟩ := Flow.Decay.proof
  refine ⟨δ₀, |C| * (2 / c), c / 2, hδ₀, by positivity, ?_⟩
  intro a σ b z ℓ ha hb hb1 hσ hodd hℓ hg y hy
  have hℓ0 : (0 : ℝ) < ℓ := by positivity
  have hℓ3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have ho := Norms.isOpen_openSquare z ℓ
  have hUb : Bornology.IsBounded (openSquare z ℓ) := Spaces.isBounded_openSquare z ℓ
  obtain ⟨hcont, _, p, hp, _, hs⟩ := exitProb_sol (η := a) hK ho hUb one_pos hb hb1
  rw [one_pow, inv_one] at hs
  have h1 := le_self_add.trans (h a σ b z ℓ ha hb hb1 hσ hodd hℓ _ p hp (.inl ⟨hg, hs⟩))
  have h01 : ∀ x, 0 ≤ exitProb (openSquare z ℓ) a b 1 x ∧ exitProb (openSquare z ℓ) a b 1 x ≤ 1 :=
    fun x => by
      obtain ⟨_, h2, _⟩ := hO _ _ a 1 b ho ho le_rfl one_pos hb hb1
      exact ⟨(h2 x).2.1, (h2 x).2.2.2⟩
  have h2 : eLpNorm (exitProb (openSquare z ℓ) a b 1) 2 (volume.restrict (openSquare z ℓ)) ≤
      ENNReal.ofReal ℓ := by
    refine (eLpNorm_le_of_ae_bound (C := 1) hp.memLp.aestronglyMeasurable
      (.of_forall fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]; exact (h01 x).2
    · rw [Measure.restrict_apply_univ, Triadic.volume_openSquare z,
        ← ENNReal.ofReal_mul hℓ0.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by simp)]
      simp [← Real.sqrt_eq_rpow, ← one_div]
  have h3 := h1.trans (mul_le_mul' le_rfl h2)
  rw [← ENNReal.ofReal_mul' hℓ0.le] at h3
  have hsub : openSquare z 2 ⊆ openSquare z ℓ := fun x hx i => (hx i).trans_le (by linarith)
  have h4 := Norms.abs_le_of_avgNorm_top two_pos (by positivity) (hcont.mono hsub)
    (h3.trans (ENNReal.ofReal_le_ofReal
      (q := |C| * (2 / c) * Real.exp (-(c / 2 * ℓ))) ?_)) y hy
  · exact (le_abs_self _).trans h4
  · calc _ ≤ |C| * Real.exp (-(c * ℓ)) * ℓ := by gcongr; exact le_abs_self C
      _ = |C| * (ℓ * Real.exp (-(c * ℓ))) := by ring
      _ ≤ |C| * _ := mul_le_mul_of_nonneg_left (mul_exp_le hc) (abs_nonneg _)
      _ = _ := by ring

end PlanarDrift

end
