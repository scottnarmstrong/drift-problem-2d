module

public import PlanarDrift.Proofs.Bg.Spaces.Basic
import PlanarDrift.Bridge.SobolevTransport
import Homogenization.Sobolev.Foundations.CubeDirichletH2.Regularity

/-! The `H²` bound for the Dirichlet problem on the unit square, from CoarseGraining
(`exists_cubeDirichletH2RegularityVolumeL2InDimension`), for the target `Bg.SquareH2` of the node
`b.square.h2` (Lemma 6.3 (ii)) before the change of scale. -/

public section

open MeasureTheory Set Homogenization
open scoped RealInnerProductSpace

namespace PlanarDrift

open Spaces

namespace Bridge

private theorem vecSet_unit : vecSet (openSquare 0 1) = openCubeSet (originCube 2 0) := by
  ext y
  rw [mem_openCubeSet_originCube_iff]
  refine forall_congr' fun i => ?_
  change |y i - 0| < 1 / 2 ↔ _
  rw [sub_zero, abs_lt, zpow_zero, mul_one, mul_one]

private theorem exists_hessian {C : ℝ} (hC : CubeDirichletH2RegularityVolumeL2InDimension 2 C)
    {V : Set (Vec 2)} (hV : V = openCubeSet (originCube 2 0)) (u : H10Function V) (f : Vec 2 → ℝ)
    (hf : MemScalarL2 V f)
    (h : ∀ φ : H10Function V, ∫ x in V, vecDot (u.toH1Function.grad x) (φ.toH1Function.grad x) =
      ∫ x in V, f x * φ.toH1Function x) :
    ∃ H : HasWeakHessianOn V u.toH1Function, H.hessianCoordL2NormSum ≤ C * ‖toScalarL2 hf‖ := by
  subst hV
  have hf' : MemLp f 2 (volume.restrict (cubeSet (originCube 2 0))) := by
    rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact hf
  exact (hC.2 _).2 u f (hf'.of_measure_le_smul
    (c := ENNReal.ofReal ((cubeVolume (originCube 2 0))⁻¹)) ENNReal.ofReal_ne_top
    (by rw [normalizedCubeMeasure, cubeMeasure])) h

private theorem norm_sq_toScalarL2 {v : Vec 2 → ℝ} (hv : MemScalarL2 (vecSet (openSquare 0 1)) v)
    (f : Plane → ℝ) (hf : ∀ y, v y = f (WithLp.toLp 2 y)) :
    ‖toScalarL2 hv‖ ^ 2 = ∫ x in openSquare 0 1, f x ^ 2 := by
  have h : toScalarL2 hv = MemLp.toLp v hv := rfl
  rw [h, norm_toLp_sq]
  simp only [Real.norm_eq_abs, sq_abs, hf]
  exact setIntegral_vecSet _ fun x => f x ^ 2

/-- On the unit square the solution of `-Δy = F` in `H¹₀`, tested with `H¹₀`, has second
derivatives in `L²`, with a bound. -/
theorem exists_squareH2_unit : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F y : Plane → ℝ) (r : Plane → Plane),
    MemLp F 2 (volume.restrict (openSquare 0 1)) → IsH10 (openSquare 0 1) y r →
    (∀ w q, IsH10 (openSquare 0 1) w q →
      ∫ x in openSquare 0 1, ⟪r x, q x⟫ = ∫ x in openSquare 0 1, F x * w x) →
    ∃ H : Fin 2 → Plane → Plane, IsH2 (openSquare 0 1) y r H ∧
      ∑ i, ∫ x in openSquare 0 1, ‖H i x‖ ^ 2 ≤ C * ∫ x in openSquare 0 1, F x ^ 2 := by
  obtain ⟨C, hC⟩ :=
    CubeDirichletWeakPoissonProblem.exists_cubeDirichletH2RegularityVolumeL2InDimension 2
  refine ⟨C ^ 2, sq_nonneg _, fun F y r hF hy h => ?_⟩
  have hf : MemScalarL2 (vecSet (openSquare 0 1)) fun y => F (WithLp.toLp 2 y) :=
    hF.comp_measurePreserving (measurePreserving_toLp _)
  obtain ⟨H, hH⟩ := exists_hessian hC vecSet_unit (toH10 hy) _ hf fun φ => by
    have key := h _ _ (isH10_of φ)
    rw [← setIntegral_vecSet, ← setIntegral_vecSet] at key
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) key
    simp only [PiLp.inner_apply, vecDot, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hm : ∀ i j, MemLp (fun x : Plane => H.hess i j (WithLp.ofLp x)) 2
      (volume.restrict (openSquare 0 1)) := fun i j =>
    (H.hess_memL2 i j).comp_measurePreserving (measurePreserving_ofLp _)
  refine ⟨fun i x => WithLp.toLp 2 fun j => H.hess i j (WithLp.ofLp x), ⟨hy.toIsH1, fun i =>
    ⟨memLp_apply hy.gradMemLp i, MemLp.of_eval_piLp fun j => hm i j, fun φ hφ j => ?_⟩⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := isTest_comp_toLp hφ
    have key := H.weak_second i j _ h1 h2 h3
    simp only [fderiv_comp_toLp] at key
    rw [← setIntegral_vecSet, ← setIntegral_vecSet]
    exact key
  · have hn : ∀ i j, ‖H.hessCoordToScalarL2 i j‖ ^ 2 =
        ∫ x in openSquare 0 1, H.hess i j (WithLp.ofLp x) ^ 2 := fun i j =>
      norm_sq_toScalarL2 (H.hess_memL2 i j) (fun x => H.hess i j (WithLp.ofLp x)) fun _ => rfl
    have hs : ∀ i, ∫ x in openSquare 0 1,
        ‖(WithLp.toLp 2 fun j => H.hess i j (WithLp.ofLp x) : Plane)‖ ^ 2 =
          ∑ j, ‖H.hessCoordToScalarL2 i j‖ ^ 2 := fun i => by
      simp only [hn, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact integral_finsetSum _ fun j _ => (hm i j).integrable_sq
    have h2 := pow_le_pow_left₀ H.hessianCoordL2NormSum_nonneg hH 2
    rw [mul_pow, norm_sq_toScalarL2 hf F fun _ => rfl] at h2
    refine le_trans ?_ h2
    simp only [hs, HasWeakHessianOn.hessianCoordL2NormSum, Fin.sum_univ_two]
    have p : ∀ i j, 0 ≤ ‖H.hessCoordToScalarL2 i j‖ := fun _ _ => norm_nonneg _
    nlinarith [mul_nonneg (p 0 0) (p 0 1), mul_nonneg (p 0 0) (p 1 0), mul_nonneg (p 0 0) (p 1 1),
      mul_nonneg (p 0 1) (p 1 0), mul_nonneg (p 0 1) (p 1 1), mul_nonneg (p 1 0) (p 1 1)]

end Bridge

end PlanarDrift
