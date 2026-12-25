module

public import PlanarDrift.Statements.Sharp.Test
public import PlanarDrift.Proofs.Good.Exit.GaugeEquations

/-! Target `Sharp.Test.GaugedEquation`, §13.1: the gauged equation, in units of `r`, for the
solutions of `-Δu + β·∇u = 0` with `β = η' b'`. It is `Good.GaugePrimal` with `f = 0`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GaugedEquation

/-- The product of two square integrable fields is integrable. -/
private lemma integrable_inner {ν : Measure Plane} {f g : Plane → Plane} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) : Integrable (fun x => ⟪f x, g x⟫) ν := by
  refine memLp_one_iff_integrable.1 ?_
  refine (hg.norm.mul hf.norm (r := 1)).mono
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (.of_forall fun x => ?_)
  simpa [mul_comm] using abs_real_inner_le_norm (f x) (g x)

/-- The equation of a homogeneous solution, written as `IsWeakDriftSol` with `f = 0`; both integrals
converge because `b'` is bounded. -/
private lemma weakDriftSol {V : Set Plane} {η' : ℝ} {b' : Plane → Plane} (hb : Measurable b')
    (hb1 : ∀ x, ‖b' x‖ ≤ 1) {u : Plane → ℝ} {p : Plane → Plane}
    (hs : IsHomogeneousSol V (fun x => η' • b' x) u p) :
    IsWeakDriftSol V η' b' 0 0 u p := by
  intro φ hφ
  have h2 := hs.eqn φ hφ
  have cφ : Continuous φ := hφ.contDiff.continuous
  have cg : Continuous (∇ φ) := by
    have := hφ.contDiff.continuous_fderiv (by simp)
    exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp this
  have sg : HasCompactSupport (∇ φ) :=
    (hφ.compact.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm)
      (by simp)
  have m1 : MemLp (∇ φ) 2 (volume.restrict V) :=
    (cg.memLp_of_hasCompactSupport sg).restrict V
  have m2 : MemLp φ 2 (volume.restrict V) :=
    (cφ.memLp_of_hasCompactSupport hφ.compact).restrict V
  have i1 : Integrable (fun x => ⟪p x, ∇ φ x⟫) (volume.restrict V) :=
    integrable_inner hs.isH1.gradMemLp m1
  have m3 : MemLp (fun x => φ x • (η' • b' x)) 2 (volume.restrict V) := by
    refine (m2.const_mul |η'|).of_le_mul (c := 1) ?_ (.of_forall fun x => ?_)
    · exact cφ.aestronglyMeasurable.smul (hb.const_smul η').aestronglyMeasurable
    · simp only [norm_smul, norm_mul, Real.norm_eq_abs, abs_abs, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hb1 x)
        (mul_nonneg (abs_nonneg (φ x)) (abs_nonneg η'))]
  have i2 : Integrable (fun x => ⟪η' • b' x, p x⟫ * φ x) (volume.restrict V) := by
    refine (integrable_inner m3 hs.isH1.gradMemLp).congr (.of_forall fun x => ?_)
    simp [real_inner_smul_left]
    ring
  rw [← integral_add i1 i2] at h2
  simpa [real_inner_smul_left] using h2

end GaugedEquation

/-- §13.1: `-∇·(𝐚∇u) + 𝐞·∇u = 0` for the solutions of `-Δu + η' b'·∇u = 0`. -/
theorem Sharp.Test.GaugedEquation.proof : Sharp.Test.GaugedEquation.Stmt := by
  intro V η' h b' e ρ k hV hh hb hb1 hg u p hs
  have hloc : IsH1Loc V u p := fun z l hzl =>
    hs.isH1.mono (Spaces.isOpen_openSquare z l) (subset_closure.trans hzl)
  have key := (Good.GaugePrimal.proof V η' b' ρ k e h hV hb hb1 hh hg u 0 p hloc
    MemLp.zero).1 (GaugedEquation.weakDriftSol hb hb1 hs)
  intro φ hφ
  simpa using key φ hφ

end PlanarDrift
