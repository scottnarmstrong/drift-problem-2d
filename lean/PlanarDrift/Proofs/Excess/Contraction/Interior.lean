module

public import PlanarDrift.Proofs.Excess.Contraction.Cutoff
public import PlanarDrift.Statements.Bg.Harmonic
public import PlanarDrift.Proofs.Bg.SpacesNew.ContDiff
import PlanarDrift.Proofs.Bg.Basic.Square
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Interior estimates for the harmonic function `H` of Step 1 of the proof of Lemma 12.2,
§12.2: at distance more than `t l / 2` from the boundary, `|∇H| ≤ C t⁻²` and `∇H` is Lipschitz
continuous with the constant `C t⁻³ / l`. Used for `Excess.CellPairs`. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Contraction

variable {z : Plane} {l t : ℝ} {U : Set Plane}

/-- A partial derivative of a test function is a test function. -/
lemma isTest_partial {φ : Plane → ℝ} (hφ : IsTest U φ) (i : Fin 2) :
    IsTest U fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) where
  contDiff := (hφ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
  compact := hφ.compact.fderiv_apply (𝕜 := ℝ) _
  support := (tsupport_fderiv_apply_subset ℝ _).trans hφ.support

lemma laplacian_eq_partial {φ : Plane → ℝ} (hφ : IsTest U φ) (x : Plane) :
    Δ φ x = ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) := by
  have d : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.contDiff.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero) x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply,
    fderiv_clm_apply d (differentiableAt_const _)]
  simp

/-- A weak solution of `ΔH = 0` in the sense of `H¹` is one in the sense of distributions. -/
lemma integral_mul_laplacian {H : Plane → ℝ} {DH : Plane → Plane} (hH : IsH1 U H DH)
    (hs : IsWeakSol U (fun _ => 1) 0 0 0 DH) {φ : Plane → ℝ} (hφ : IsTest U φ) :
    ∫ x in U, H x * Δ φ x = 0 := by
  have h1 := weakSol_iff.1 hs φ hφ
  have hf : ∀ x, flux (fun _ => 1) 0 DH x = DH x := fun x => by simp [flux]
  simp only [hf, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    Spaces.gradient_apply] at h1
  have hi : ∀ i : Fin 2, Integrable (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) * DH x i)
      (volume.restrict U) := fun i =>
    (hφ.memLp_fderiv_apply _ 2 _).integrable_mul (Spaces.memLp_apply hH.gradMemLp i)
  have hj : ∀ i : Fin 2, Integrable (fun x => H x *
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1))
      (volume.restrict U) := fun i =>
    hH.memLp.integrable_mul ((isTest_partial hφ i).memLp_fderiv_apply _ 2 _)
  rw [integral_add (hi 0) (hi 1)] at h1
  simp only [laplacian_eq_partial hφ, Fin.sum_univ_two, mul_add]
  rw [integral_add (hj 0) (hj 1), hH.weakGrad _ (isTest_partial hφ 0) 0,
    hH.weakGrad _ (isTest_partial hφ 1) 1]
  simp only [mul_comm (DH _ _)]
  linarith

/-- The average of the square from the normalized norm. -/
lemma average_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hl : 0 < l)
    {f : Plane → E} (hf : MemLp f 2 (volume.restrict (openSquare z l))) {a : ℝ} (ha : 0 ≤ a)
    (h : avgNorm 2 z l f ≤ ENNReal.ofReal a) : ⨍ x in openSquare z l, ‖f x‖ ^ 2 ≤ a ^ 2 := by
  have hf' := (Norms.memLp_squareMeasure_iff hl).2 hf
  rw [Norms.setAverage_eq_integral, ← Spaces.norm_toLp_sq hf', Lp.norm_toLp]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal ha h) 2

lemma ball_subset {x : Plane} (hx : x ∈ openSquare z ((1 - t) * l)) :
    Metric.ball x (t * l / 2) ⊆ openSquare z l := by
  intro y hy i
  have h1 : |y i - x i| < t * l / 2 := by
    have := (PiLp.norm_apply_le (y - x) i).trans_lt (mem_ball_iff_norm.1 hy)
    simpa using this
  have h2 := hx i
  have h3 := abs_add_le (y i - x i) (x i - z i)
  rw [sub_add_sub_cancel] at h3
  linarith

/-- The interior estimates of the gradient, for a function which is given in `H¹`. -/
theorem exists_interior_gradient (hI : Bg.InteriorDerivatives.Stmt) {c : ℝ} (hc : 0 ≤ c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (z : Plane) (l t : ℝ) (H : Plane → ℝ) (DH : Plane → Plane), 0 < l →
      t ∈ Ioc (0 : ℝ) 1 → IsH1 (openSquare z l) H DH →
      IsWeakSol (openSquare z l) (fun _ => 1) 0 0 0 DH →
      avgNorm 2 z l H ≤ ENNReal.ofReal (c * l) →
      ∃ g : Plane → Plane, g =ᵐ[volume.restrict (openSquare z ((1 - t) * l))] DH ∧
        (∀ x ∈ openSquare z ((1 - t) * l), ‖g x‖ ≤ B / t ^ 2) ∧
        ∀ x ∈ openSquare z ((1 - t) * l), ∀ y ∈ openSquare z ((1 - t) * l),
          ‖g x - g y‖ ≤ B / (t ^ 3 * l) * ‖x - y‖ := by
  obtain ⟨C, HC⟩ := hI 0
  refine ⟨8 * (|C 1| + |C 2|) * c + 1, by positivity, ?_⟩
  intro z l t H DH hl ht hH hs hn
  have ht0 := ht.1
  set U := openSquare z l with hU
  set V := openSquare z ((1 - t) * l) with hV
  have hUo : IsOpen U := Norms.isOpen_openSquare z l
  have hVo : IsOpen V := Norms.isOpen_openSquare z _
  have hVU : V ⊆ U := fun x hx =>
    ball_subset hx (Metric.mem_ball_self (by positivity))
  obtain ⟨v, hv, hvH, -, hd⟩ := HC U 0 H hUo hH.memLp fun φ hφ => by
    simpa using integral_mul_laplacian hH hs hφ
  have hint : ∫ y in U, H y ^ 2 ≤ (c * l ^ 2) ^ 2 := by
    have h := average_sq_le hl hH.memLp (by positivity) hn
    rw [setAverage_eq, Hoelder.volume_real_openSquare z hl.le, smul_eq_mul,
        inv_mul_le_iff₀ (by positivity)]
      at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h.trans (le_of_eq (by ring))
  have hder : ∀ n, ∀ x ∈ V, ‖iteratedFDeriv ℝ n v x‖ ≤
      |C n| / (t * l / 2) ^ (n + 1) * (c * l ^ 2) := fun n x hx => by
    have hb := ball_subset hx
    refine (hd n x (t * l / 2) (by positivity) hb (by simp)).trans ?_
    have h1 : √(∫ y in Metric.ball x (t * l / 2), H y ^ 2) ≤ c * l ^ 2 := by
      refine (Real.sqrt_le_left (by positivity)).2 (le_trans ?_ hint)
      exact setIntegral_mono_set hH.memLp.integrable_sq (.of_forall fun _ => sq_nonneg _)
        (LE.le.eventuallySubset hb)
    refine mul_le_mul ?_ h1 (Real.sqrt_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
  have b1 : ∀ x ∈ V, ‖∇ v x‖ ≤ (8 * (|C 1| + |C 2|) * c + 1) / t ^ 2 := fun x hx => by
    rw [Basic.norm_gradient_eq_iteratedFDeriv]
    refine (hder 1 x hx).trans ?_
    rw [show |C 1| / (t * l / 2) ^ (1 + 1) * (c * l ^ 2) = 4 * |C 1| * c / t ^ 2 by
      field_simp; ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg (abs_nonneg (C 1)) hc, mul_nonneg (abs_nonneg (C 2)) hc]
  have b2 : ∀ x ∈ V, ‖iteratedFDeriv ℝ 2 v x‖ ≤ (8 * (|C 1| + |C 2|) * c + 1) / (t ^ 3 * l) :=
    fun x hx => by
    refine (hder 2 x hx).trans ?_
    rw [show |C 2| / (t * l / 2) ^ (2 + 1) * (c * l ^ 2) = 8 * |C 2| * c / (t ^ 3 * l) by
      field_simp; ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg (abs_nonneg (C 1)) hc, mul_nonneg (abs_nonneg (C 2)) hc]
  have hvV := hv.mono hVU
  refine ⟨∇ v, ?_, b1, fun x hx y hy =>
    norm_gradient_sub_le hVo (Basic.convex_openSquare z _) hvV b2 hx hy⟩
  have hvH' : v =ᵐ[volume.restrict V] H := ae_mono (Measure.restrict_mono hVU le_rfl) hvH
  have hHV : IsH1 V H DH := Bg.H1Restrict.proof U V hVo hVU H DH hH
  have hcont : ContinuousOn (∇ v) V :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp_continuousOn
      (hvV.continuousOn_fderiv_of_isOpen hVo (by norm_cast))
  have hgrad : MemLp (∇ v) 2 (volume.restrict V) := by
    have := Spaces.isFiniteMeasure_openSquare z ((1 - t) * l)
    exact MemLp.of_bound (hcont.aestronglyMeasurable hVo.measurableSet) _
      ((ae_restrict_iff' hVo.measurableSet).2 (.of_forall b1))
  have hvH1 := Bg.H1OfContDiff.proof V hVo v (hvV.of_le (by norm_cast)) (hHV.memLp.ae_eq hvH'.symm)
    hgrad
  exact Bg.WeakGradUnique.proof V hVo H _ _ (hvH1.congr_ae hvH' .rfl) hHV

end PlanarDrift.Contraction
