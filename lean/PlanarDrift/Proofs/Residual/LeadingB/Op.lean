module

public import PlanarDrift.Defs.Residual
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Tools for `u.CU.mean`, `u.CU.bernstein` and Lemma 11.9 (§11.4): the operator
`𝓑φ = φ - Δφ - (σ-1)∇∇·φ` is the identity minus a linear map of the second derivative, so it is
linear, local, commutes with translations, and is bounded by the derivatives up to order two; and
products and dilations of functions of the class `IsCkTest`. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.LeadingB

/-! ### The second order part of the operator -/

/-- The unit vectors. -/
@[expose] noncomputable def unit (i : Fin 2) : Plane := EuclideanSpace.single i 1

lemma norm_unit (i : Fin 2) : ‖unit i‖ = 1 := by simp [unit]

/-- `Δφ + (σ-1)∇∇·φ` as a function of the second derivative. -/
noncomputable def opFun (σ : ℝ) (T : Plane →L[ℝ] Plane →L[ℝ] Plane) : Plane :=
  ∑ i, T (unit i) (unit i) + (σ - 1) • ∑ i, ∑ j, (T (unit i) (unit j) j) • unit i

lemma norm_opFun_le {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (T : Plane →L[ℝ] Plane →L[ℝ] Plane) :
    ‖opFun σ T‖ ≤ 6 * ‖T‖ := by
  have h (i j : Fin 2) : ‖T (unit i) (unit j)‖ ≤ ‖T‖ := by
    refine (T.le_opNorm₂ _ _).trans_eq ?_
    simp [norm_unit]
  have h1 (i j : Fin 2) : ‖(T (unit i) (unit j) j) • unit i‖ ≤ ‖T‖ := by
    rw [norm_smul, norm_unit, mul_one]
    exact (PiLp.norm_apply_le _ _).trans (h i j)
  have hs : |σ - 1| ≤ 1 := abs_le.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have a1 : ‖∑ i, T (unit i) (unit i)‖ ≤ 2 * ‖T‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]; linarith [h 0 0, h 1 1]
  have a2 : ‖∑ i, ∑ j, (T (unit i) (unit j) j) • unit i‖ ≤ 4 * ‖T‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have b (i : Fin 2) : ‖∑ j, (T (unit i) (unit j) j) • unit i‖ ≤ 2 * ‖T‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Fin.sum_univ_two]; linarith [h1 i 0, h1 i 1]
    linarith [b 0, b 1]
  nlinarith [norm_nonneg (∑ i, ∑ j, (T (unit i) (unit j) j) • unit i), norm_nonneg T,
    abs_nonneg (σ - 1)]

/-- `opFun` as a continuous linear map. -/
noncomputable def opMap (σ : ℝ) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) :
    (Plane →L[ℝ] Plane →L[ℝ] Plane) →L[ℝ] Plane :=
  LinearMap.mkContinuous
    { toFun := opFun σ
      map_add' := fun S T => by
        simp only [opFun, Fin.sum_univ_two, add_apply, PiLp.add_apply]
        module
      map_smul' := fun c T => by
        simp only [opFun, Fin.sum_univ_two, smul_apply, PiLp.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        module } 6 (norm_opFun_le hσ)

lemma opMap_apply {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (T : Plane →L[ℝ] Plane →L[ℝ] Plane) :
    opMap σ hσ T = opFun σ T := by rw [opMap, LinearMap.mkContinuous_apply]; rfl

lemma second_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : F →L[ℝ] Plane)
    {K : ℝ} (hK : 0 ≤ K) (hL : ∀ T, ‖L T‖ ≤ K * ‖T‖) {f : Plane → F} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun y => L (f y)) ∧ ∀ x,
      ‖iteratedFDeriv ℝ 2 (fun y => L (f y)) x‖ ≤ K * ‖iteratedFDeriv ℝ 2 f x‖ :=
  ⟨L.contDiff.comp hf, fun x => (L.norm_iteratedFDeriv_comp_left hf.contDiffAt (n := 2)
    (x := x) le_rfl).trans
      (mul_le_mul_of_nonneg_right (L.opNorm_le_bound hK hL) (norm_nonneg _))⟩

variable {φ ψ : Plane → Plane} {σ : ℝ}

lemma differentiable_fderiv (h : ContDiff ℝ 2 φ) : Differentiable ℝ (fderiv ℝ φ) :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero

/-- `𝓑φ = φ - L(∇²φ)`. -/
lemma resolventOp_eq_sub (h : ContDiff ℝ 2 φ) (σ : ℝ) (x : Plane) :
    resolventOp σ φ x = φ x - opFun σ (fderiv ℝ (fderiv ℝ φ) x) := by
  have hd := differentiable_fderiv h x
  have e1 : Δ φ x = ∑ i, fderiv ℝ (fderiv ℝ φ) x (unit i) (unit i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [unit, iteratedFDeriv_two_apply]
  have e2 (j : Fin 2) : HasFDerivAt (fun y => fderiv ℝ φ y (unit j) j)
      ((EuclideanSpace.proj j : Plane →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.apply ℝ Plane (unit j)).comp (fderiv ℝ (fderiv ℝ φ) x))) x :=
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ Plane (unit j)).hasFDerivAt.comp x hd.hasFDerivAt)
  have e3 : fderiv ℝ (divergence φ) x = (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.apply ℝ Plane (unit 0)).comp (fderiv ℝ (fderiv ℝ φ) x)) +
      (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.apply ℝ Plane (unit 1)).comp (fderiv ℝ (fderiv ℝ φ) x)) :=
    ((e2 0).add (e2 1)).fderiv
  have e4 : ∇ (divergence φ) x =
      ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ φ) x (unit i) (unit j) j) • unit i := by
    ext k
    have hk : ∇ (divergence φ) x k = fderiv ℝ (divergence φ) x (unit k) := by
      have := inner_gradient_left (𝕜 := ℝ) (f := divergence φ) (x := x) (y := unit k)
      rw [← this, unit, EuclideanSpace.inner_single_right]
      simp
    rw [hk, e3]
    simp only [Fin.sum_univ_two]
    fin_cases k <;> simp [unit]
  rw [resolventOp, opFun, e1, e4]
  module

lemma resolventOp_eq_opMap (h : ContDiff ℝ 2 φ) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) :
    resolventOp σ φ = fun x => φ x - opMap σ hσ (fderiv ℝ (fderiv ℝ φ) x) :=
  funext fun x => by rw [resolventOp_eq_sub h, opMap_apply]

lemma norm_fderiv_fderiv (φ : Plane → Plane) (x : Plane) :
    ‖fderiv ℝ (fderiv ℝ φ) x‖ = ‖iteratedFDeriv ℝ 2 φ x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

lemma continuous_resolventOp (h : ContDiff ℝ 2 φ) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) :
    Continuous (resolventOp σ φ) := by
  rw [resolventOp_eq_opMap h hσ]
  exact h.continuous.sub ((opMap σ hσ).continuous.comp
    ((h.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero))

lemma resolventOp_eq_zero (h : ContDiff ℝ 2 φ) (σ : ℝ) {x : Plane} (hx : x ∉ tsupport φ) :
    resolventOp σ φ x = 0 := by
  rw [resolventOp_eq_sub h, image_eq_zero_of_notMem_tsupport hx,
    image_eq_zero_of_notMem_tsupport fun h => hx
      (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))]
  simp [opFun]

lemma norm_resolventOp_le (h : ContDiff ℝ 2 φ) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (x : Plane) :
    ‖resolventOp σ φ x‖ ≤ ‖φ x‖ + 6 * ‖iteratedFDeriv ℝ 2 φ x‖ := by
  rw [resolventOp_eq_sub h, ← norm_fderiv_fderiv]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_opFun_le hσ _))

lemma resolventOp_const (σ : ℝ) (p : Plane) : resolventOp σ (fun _ => p) = fun _ => p := by
  funext x
  rw [resolventOp_eq_sub contDiff_const]
  simp [opFun]

lemma resolventOp_smul (h : ContDiff ℝ 2 φ) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (c : ℝ) (x : Plane) :
    resolventOp σ (fun y => c • φ y) x = c • resolventOp σ φ x := by
  have h1 : ContDiff ℝ 2 fun y => c • φ y := h.const_smul c
  have e : fderiv ℝ (fun y => c • φ y) = fun y => c • fderiv ℝ φ y :=
    funext fun y => fderiv_fun_const_smul (h.differentiable two_ne_zero y) c
  rw [resolventOp_eq_opMap h1 hσ, resolventOp_eq_opMap h hσ]
  simp only [e]
  rw [fderiv_fun_const_smul (differentiable_fderiv h x), map_smul, smul_sub]

lemma resolventOp_sum {ι : Type*} (s : Finset ι) {f : ι → Plane → Plane}
    (h : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (x : Plane) :
    resolventOp σ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, resolventOp σ (f i) x := by
  have e : fderiv ℝ (fun y => ∑ i ∈ s, f i y) = fun y => ∑ i ∈ s, fderiv ℝ (f i) y :=
    funext fun y => fderiv_fun_sum fun i hi => (h i hi).differentiable two_ne_zero y
  rw [resolventOp_eq_opMap (ContDiff.sum h) hσ]
  simp only [e]
  rw [fderiv_fun_sum fun i hi => differentiable_fderiv (h i hi) x, map_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [resolventOp_eq_opMap (h i hi) hσ]

lemma resolventOp_add (h : ContDiff ℝ 2 φ) (h' : ContDiff ℝ 2 ψ) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2)
    (x : Plane) :
    resolventOp σ (fun y => φ y + ψ y) x = resolventOp σ φ x + resolventOp σ ψ x := by
  have := resolventOp_sum (σ := σ) Finset.univ (f := ![φ, ψ])
    (fun i _ => by fin_cases i; exacts [h, h']) hσ x
  simpa [Fin.sum_univ_two] using this

lemma resolventOp_comp_add (h : ContDiff ℝ 2 φ) (σ : ℝ) (a x : Plane) :
    resolventOp σ (fun y => φ (y + a)) x = resolventOp σ φ (x + a) := by
  have h1 : ContDiff ℝ 2 fun y => φ (y + a) := h.comp (contDiff_id.add contDiff_const)
  have e : fderiv ℝ (fun y => φ (y + a)) = fun y => fderiv ℝ φ (y + a) :=
    funext fun y => fderiv_comp_add_right a
  rw [resolventOp_eq_sub h1, resolventOp_eq_sub h, e, fderiv_comp_add_right]

/-- Two more derivatives. -/
lemma second_resolventOp (h : ContDiff ℝ 4 φ) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) :
    ContDiff ℝ 2 (resolventOp σ φ) ∧ ∀ x, ‖iteratedFDeriv ℝ 2 (resolventOp σ φ) x‖ ≤
      ‖iteratedFDeriv ℝ 2 φ x‖ + 6 * ‖iteratedFDeriv ℝ 4 φ x‖ := by
  have h2 : ContDiff ℝ 2 φ := h.of_le (by norm_num)
  have h3 : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ φ)) :=
    (h.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
  obtain ⟨h4, h5⟩ := second_comp (opMap σ hσ) (K := 6) (by norm_num)
    (fun T => by rw [opMap_apply]; exact norm_opFun_le hσ T) h3
  rw [resolventOp_eq_opMap h2 hσ]
  refine ⟨h2.sub h4, fun x => ?_⟩
  rw [show iteratedFDeriv ℝ 2 (fun y => φ y - opMap σ hσ (fderiv ℝ (fderiv ℝ φ) y)) x =
      iteratedFDeriv ℝ 2 φ x -
        iteratedFDeriv ℝ 2 (fun y => opMap σ hσ (fderiv ℝ (fderiv ℝ φ) y)) x from
      iteratedFDeriv_sub_apply h2.contDiffAt h4.contDiffAt]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  refine (h5 x).trans_eq ?_
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]

/-! ### Products and dilations -/

/-- `|∇^j(ωf)| ≤ 2^j K B`. -/
lemma norm_iteratedFDeriv_smul {ω : Plane → ℝ} {n : ℕ} (hω : ContDiff ℝ n ω) (h : ContDiff ℝ n φ)
    {K B : ℝ} {x : Plane} (hK : ∀ i ≤ n, ‖iteratedFDeriv ℝ i ω x‖ ≤ K)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i φ x‖ ≤ B) {j : ℕ} (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (fun y => ω y • φ y) x‖ ≤ 2 ^ j * (K * B) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_smul_le hω h x (n := j) (by exact_mod_cast hj)).trans ?_
  have hs : (2 : ℝ) ^ j = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose j).symm
  rw [hs, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range_succ_iff.1 hi
  rw [mul_assoc]
  gcongr
  · exact hK i (hi'.trans hj)
  · exact hB _ ((Nat.sub_le _ _).trans hj)

/-- `|∇^j(φ(s·))| = s^j |(∇^jφ)(s·)|`. -/
lemma norm_iteratedFDeriv_dilate {n : ℕ} (h : ContDiff ℝ n φ) {s : ℝ} (hs : 0 ≤ s) {j : ℕ}
    (hj : j ≤ n) (x : Plane) :
    ‖iteratedFDeriv ℝ j (fun y => φ (s • y)) x‖ = s ^ j * ‖iteratedFDeriv ℝ j φ (s • x)‖ := by
  have h1 : ContDiff ℝ j φ := h.of_le (by exact_mod_cast hj)
  rw [congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) s h1) x, norm_smul, norm_pow,
    Real.norm_of_nonneg hs]

end PlanarDrift.LeadingB
