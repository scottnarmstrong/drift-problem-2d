module

public import PlanarDrift.Proofs.Bg.Spaces.Affine
import PlanarDrift.Proofs.Bg.Spaces.Skew

/-! Tools for the targets `Bg.SquareH2` (§6.1) and `Bg.GreenSquare` (§8.4): limits of
integrals of inner products, equations tested with `H¹₀`, and the change of scale. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift.SquareH2

open Spaces

/-- The inner product of two fields in `L²` is integrable. -/
theorem integrable_inner_of_memLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- `L²` convergence gives convergence of the integrals of the inner products with a fixed field. -/
theorem tendsto_integral_inner {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f : ℕ → α → E} {f₀ g : α → E}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪g x, f n x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪g x, f₀ x⟫ ∂μ)) := by
  have key : ∀ (k : α → E) (hk : MemLp k 2 μ),
      ⟪hg.toLp g, hk.toLp k⟫ = ∫ x, ⟪g x, k x⟫ ∂μ := fun k hk => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hk.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have h1 : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hf₀.toLp f₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).2 h
  have h2 := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hg.toLp g)) h1
  simpa only [key _ (hf _), key _ hf₀] using h2

/-- An equation `-∇·p = F` with data in `L²(U)` holds for the test functions in `H¹₀(U)`. -/
theorem integral_inner_of_test {U : Set Plane} {p : Plane → Plane} {F : Plane → ℝ}
    (hp : MemLp p 2 (volume.restrict U)) (hF : MemLp F 2 (volume.restrict U))
    (h : ∀ φ, IsTest U φ → ∫ x in U, ⟪p x, ∇ φ x⟫ = ∫ x in U, F x * φ x)
    {w : Plane → ℝ} {q : Plane → Plane} (hw : IsH10 U w q) :
    ∫ x in U, ⟪p x, q x⟫ = ∫ x in U, F x * w x := by
  obtain ⟨φ, hφ, h1, h2⟩ := hw.approx
  have a := tendsto_integral_inner (fun n => (hφ n).memLp_gradient 2 _) hw.gradMemLp hp h2
  have b := tendsto_integral_mul (fun n => (hφ n).memLp 2 _) hw.memLp hF h1
  simp only [mul_comm _ (F _)] at b
  exact tendsto_nhds_unique a (b.congr fun n => (h _ (hφ n)).symm)

/-- Integration by parts: the Dirichlet form of an `H¹` function and a test function. -/
theorem integral_inner_gradient {U : Set Plane} {y φ : Plane → ℝ} {r : Plane → Plane}
    (hy : IsH1 U y r) (hφ : IsTest U φ) :
    ∫ x in U, ⟪r x, ∇ φ x⟫ = -∫ x in U, y x * ∑ i : Fin 2,
      fderiv ℝ (fun w => fderiv ℝ φ w (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) := by
  have ht : ∀ i : Fin 2, IsTest U fun w => fderiv ℝ φ w (EuclideanSpace.single i 1) :=
    fun i => hφ.fderiv_apply _
  have h1 : ∀ i : Fin 2, Integrable (fun x => y x *
      fderiv ℝ (fun w => fderiv ℝ φ w (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)) (volume.restrict U) := fun i =>
    hy.memLp.integrable_mul ((ht i).memLp_fderiv_apply _ 2 _)
  have h2 : ∀ i : Fin 2, Integrable (fun x => r x i *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict U) := fun i =>
    (memLp_apply hy.gradMemLp i).integrable_mul ((ht i).memLp 2 _)
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => h1 i, ← Finset.sum_neg_distrib]
  simp only [hy.weakGrad _ (ht _), neg_neg]
  rw [← integral_finsetSum _ fun i _ => h2 i]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gradient_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The Dirichlet form with a test function after the change of variables `x = z + l • y`; in two
dimensions the factors cancel. -/
theorem integral_inner_affine {U : Set Plane} (z : Plane) {l : ℝ} (hl : l ≠ 0)
    (p : Plane → Plane) {φ : Plane → ℝ} (hφ : Differentiable ℝ φ) :
    ∫ y in (fun y : Plane => z + l • y) ⁻¹' U, ⟪l • p (z + l • y), ∇ φ y⟫ =
      ∫ x in U, ⟪p x, ∇ (fun x => φ (l⁻¹ • (-z + x))) x⟫ := by
  have hd : ∀ y : Plane, ∇ φ y = l • ∇ (fun x => φ (l⁻¹ • (-z + x))) (z + l • y) := fun y => by
    have h1 : HasFDerivAt (fun x : Plane => l⁻¹ • (-z + x))
        (l⁻¹ • ContinuousLinearMap.id ℝ Plane) (z + l • y) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (z + l • y)).const_add (-z)).const_smul l⁻¹
    have h0 : HasFDerivAt φ (fderiv ℝ φ y) (l⁻¹ • (-z + (z + l • y))) := by
      rw [neg_add_cancel_left, inv_smul_smul₀ hl]
      exact (hφ y).hasFDerivAt
    have h2 : HasFDerivAt (fun x => φ (l⁻¹ • (-z + x)))
        ((fderiv ℝ φ y).comp (l⁻¹ • ContinuousLinearMap.id ℝ Plane)) (z + l • y) :=
      h0.comp (z + l • y) h1
    ext i
    rw [PiLp.smul_apply, gradient_apply, gradient_apply, h2.fderiv]
    simp [mul_inv_cancel_left₀ hl]
  have key := setIntegral_affine z hl U
    fun x => l ^ 2 * ⟪p x, ∇ (fun x => φ (l⁻¹ • (-z + x))) x⟫
  rw [integral_const_mul, integral_const_mul, inv_mul_cancel_left₀ (pow_ne_zero 2 hl)] at key
  rw [← key, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hd y, real_inner_smul_left, real_inner_smul_right]
  ring

end PlanarDrift.SquareH2
