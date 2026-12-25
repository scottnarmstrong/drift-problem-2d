-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Statements.Bg.Dirichlet
public import PlanarDrift.Proofs.Bg.Spaces.Basic
public import PlanarDrift.Proofs.Bg.Spaces.Rot

/-! Tools for the linear equations of `PlanarDrift.Statements.Bg.Dirichlet` (the flux of an `L²`
field, extension of an equation from test functions to `H¹₀(U)`) and the target `Bg.WeakSolH10`
(used at §6.4 and §8.2). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

namespace DirichletAux

open Spaces

variable {U : Set Plane} {ρ k : Plane → ℝ}

/-- The coefficient `ρ` of the standing assumption is in `L^∞`. -/
theorem memLp_rho (h : IsCoeff U ρ k) : MemLp ρ ∞ (volume.restrict U) := by
  obtain ⟨M, hM, hb⟩ := h.bounds
  refine memLp_top_of_bound h.aestronglyMeasurable_rho M (hb.mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1, inv_pos.2 hM], hx.2.1⟩

/-- The coefficient `k` of the standing assumption is in `L^∞`. -/
theorem memLp_k (h : IsCoeff U ρ k) : MemLp k ∞ (volume.restrict U) := by
  obtain ⟨M, -, hb⟩ := h.bounds
  exact memLp_top_of_bound h.aestronglyMeasurable_k M (hb.mono fun x hx => hx.2.2)

theorem _root_.PlanarDrift.IsCoeff.memLp_flux (h : IsCoeff U ρ k) {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict U)) :
    MemLp (flux ρ k p) 2 (volume.restrict U) :=
  ((memLp_rho h).smul (r := 2) hp).sub ((memLp_k h).smul (r := 2) (memLp_rot hp))

theorem flux_add (p q : Plane → Plane) (x : Plane) :
    flux ρ k (p + q) x = flux ρ k p x + flux ρ k q x := by
  simp only [flux, Pi.add_apply, rot_add, smul_add]
  abel

/-- `(ρI - kJ)ξ · ξ = ρ|ξ|²`. -/
theorem inner_flux_self (p : Plane → Plane) (x : Plane) :
    ⟪flux ρ k p x, p x⟫ = ρ x * ‖p x‖ ^ 2 := by
  rw [flux, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_rot_self,
    real_inner_self_eq_norm_sq, mul_zero, sub_zero]

theorem integrable_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → Plane}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => ⟪f x, g x⟫) μ := by
  refine (MemLp.integrable_mul (p := 2) (q := 2) hf.norm hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => norm_inner_le_norm (𝕜 := ℝ) (f x) (g x)

/-- `L²` convergence of fields gives convergence of the integrals against a fixed field. -/
theorem tendsto_integral_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → Plane} {f₀ g : α → Plane} (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hg : MemLp g 2 μ) (h : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪g x, f n x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪g x, f₀ x⟫ ∂μ)) := by
  have key : ∀ (v : α → Plane) (hv : MemLp v 2 μ),
      ⟪hg.toLp g, hv.toLp v⟫ = ∫ x, ⟪g x, v x⟫ ∂μ := fun v hv => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have h1 : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hf₀.toLp f₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).2 h
  have h2 := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hg.toLp g)) h1
  simpa only [key _ (hf _), key _ hf₀] using h2

/-- An equation with data in `L²(U)` that holds for test functions holds for `H¹₀(U)`. -/
theorem eq_of_isTest {F g : Plane → Plane} {h q : Plane → ℝ}
    (hF : MemLp F 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hh : MemLp h 2 (volume.restrict U)) (hq : MemLp q 2 (volume.restrict U))
    (eqn : ∀ φ, IsTest U φ →
      ∫ x in U, (⟪F x, ∇ φ x⟫ + h x * φ x) = ∫ x in U, (q x * φ x - ⟪g x, ∇ φ x⟫))
    {w : Plane → ℝ} {r : Plane → Plane} (hw : IsH10 U w r) :
    ∫ x in U, (⟪F x, r x⟫ + h x * w x) = ∫ x in U, (q x * w x - ⟪g x, r x⟫) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hw.approx
  have split : ∀ (v : Plane → ℝ) (s : Plane → Plane), MemLp v 2 (volume.restrict U) →
      MemLp s 2 (volume.restrict U) →
      (∫ x in U, (⟪F x, s x⟫ + h x * v x) =
        (∫ x in U, ⟪F x, s x⟫) + ∫ x in U, v x * h x) ∧
      ∫ x in U, (q x * v x - ⟪g x, s x⟫) =
        (∫ x in U, v x * q x) - ∫ x in U, ⟪g x, s x⟫ := by
    intro v s hv hs
    have a : Integrable (fun x => h x * v x) (volume.restrict U) := hh.integrable_mul hv
    have b : Integrable (fun x => q x * v x) (volume.restrict U) := hq.integrable_mul hv
    refine ⟨?_, ?_⟩
    · rw [integral_add (integrable_inner hF hs) a]
      simp only [mul_comm (v _)]
    · rw [integral_sub b (integrable_inner hg hs)]
      simp only [mul_comm (v _)]
  have hm : ∀ n, MemLp (φ n) 2 (volume.restrict U) := fun n => (hφ n).memLp 2 _
  have hdm : ∀ n, MemLp (∇ (φ n)) 2 (volume.restrict U) := fun n => (hφ n).memLp_gradient 2 _
  have L := (tendsto_integral_inner hdm hw.gradMemLp hF h2).add
    (tendsto_integral_mul hm hw.memLp hh h1)
  have R := (tendsto_integral_mul hm hw.memLp hq h1).sub
    (tendsto_integral_inner hdm hw.gradMemLp hg h2)
  rw [(split w r hw.memLp hw.gradMemLp).1, (split w r hw.memLp hw.gradMemLp).2]
  refine tendsto_nhds_unique L (R.congr fun n => ?_)
  rw [← (split _ _ (hm n) (hdm n)).1, ← (split _ _ (hm n) (hdm n)).2]
  exact (eqn _ (hφ n)).symm

end DirichletAux

open DirichletAux

/-- An equation with data in `L²(U)` holds for all test functions in `H¹₀(U)`. -/
theorem Bg.WeakSolH10.proof : Bg.WeakSolH10.Stmt := by
  intro U ρ k g p q _ hc hg hq hp sol w r hw
  have h := eq_of_isTest (h := 0) (hc.memLp_flux hp) hg MemLp.zero hq
    (fun φ hφ => by simpa using sol φ hφ) hw
  simpa using h

end PlanarDrift
