module

public import PlanarDrift.Proofs.Residual.Tests.Slices
import PlanarDrift.Proofs.Model.Gauge.Weights

/-! The gradient of `(θ-Δ)⁻¹ φ` as an integral over the times of the heat kernel, for
`Residual.TestsDensity`, §11.1: `∂_l (θ-Δ)⁻¹ φ = ∫₀^∞ e^{-θt} ∂_l heat t ⋆ φ dt`. For a test
function `φ` at the scale `τ`, the part `t ≤ T²` with `τ ≤ T < 2τ` lives at the scale `T` and has
size `T`, and the slice `j` with `2ʲτ ≤ 1` lives at the scale `2⁻ʲ` and has size `τ² 2ʲ`. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.ResidualTests

open Kernels

/-- The kernel in the time and in space. -/
@[expose] noncomputable def phiKer (θ : ℝ) (l : Fin 2) (p : ℝ × Plane) : ℝ :=
  Real.exp (-(θ * p.1)) * pd l (heat p.1) p.2

/-- The measure on the times in `I` and on space. -/
@[expose] noncomputable def timeSpace (I : Set ℝ) : Measure (ℝ × Plane) :=
  (volume.restrict I).prod volume

/-- The part of `∂_l (θ-Δ)⁻¹ φ` with the times in `I`. -/
@[expose] noncomputable def tconv (θ : ℝ) (l : Fin 2) (I : Set ℝ) (φ : Plane → ℝ) (y : Plane) : ℝ :=
  ∫ p, phiKer θ l p * φ (y - p.2) ∂timeSpace I

variable {θ : ℝ} {l : Fin 2} {I : Set ℝ} {φ : Plane → ℝ}

theorem integrable_phiKer (hθ : 0 < θ) (l : Fin 2) (hI : I ⊆ Ioi 0) :
    Integrable (phiKer θ l) (timeSpace I) := by
  have h := (EuclideanSpace.proj l : Plane →L[ℝ] ℝ).integrable_comp
    (integrable_prod_gradient_heat hθ)
  have h2 : Integrable (phiKer θ l) (timeSpace (Ioi 0)) := by
    refine h.congr (.of_forall fun p => ?_)
    simp [phiKer, pd, Spaces.gradient_apply]
  exact h2.mono_measure (Measure.prod_mono (Measure.restrict_mono hI le_rfl) le_rfl)

theorem smoothFamily_tconv (hθ : 0 < θ) (l : Fin 2) (hI : I ⊆ Ioi 0) (hφ : BddSmooth φ) :
    SmoothFamily (timeSpace I) (fun p y => phiKer θ l p * φ (y - p.2)) (univ : Set Plane) ∧
    ∀ n p y, iteratedFDeriv ℝ n (fun y => phiKer θ l p * φ (y - p.2)) y =
      phiKer θ l p • iteratedFDeriv ℝ n φ (y - p.2) := by
  have e : ∀ n p y, iteratedFDeriv ℝ n (fun y => phiKer θ l p * φ (y - p.2)) y =
      phiKer θ l p • iteratedFDeriv ℝ n φ (y - p.2) := by
    intro n p y
    have h : ContDiffAt ℝ n (fun y => φ (y - p.2)) y :=
      ((hφ.contDiff.comp (contDiff_id.sub contDiff_const)).of_le
        (by exact_mod_cast le_top)).contDiffAt
    rw [← iteratedFDeriv_comp_sub n p.2 y]
    exact iteratedFDeriv_const_smul_apply' (a := phiKer θ l p) h
  refine ⟨⟨fun p => contDiff_const.mul (hφ.contDiff.comp (contDiff_id.sub contDiff_const)),
    fun n y _ => ?_, fun n y _ => ?_⟩, e⟩
  · simp_rw [e]
    exact (integrable_phiKer hθ l hI).aestronglyMeasurable.smul
      ((hφ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (by fun_prop)).aestronglyMeasurable
  · obtain ⟨M, hM⟩ := hφ.bound n
    refine ⟨1, one_pos, fun p => ‖phiKer θ l p‖ * M, (integrable_phiKer hθ l hI).norm.mul_const M,
      .of_forall fun p y _ => ?_⟩
    rw [e, norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

theorem contDiff_tconv (hθ : 0 < θ) (l : Fin 2) (hI : I ⊆ Ioi 0) (hφ : BddSmooth φ) :
    ContDiff ℝ (⊤ : ℕ∞) (tconv θ l I φ) :=
  contDiffOn_univ.1 ((smoothFamily_tconv hθ l hI hφ).1.contDiffOn isOpen_univ)

theorem iteratedFDeriv_tconv (hθ : 0 < θ) (l : Fin 2) (hI : I ⊆ Ioi 0) (hφ : BddSmooth φ) (n : ℕ)
    (y : Plane) : iteratedFDeriv ℝ n (tconv θ l I φ) y =
      ∫ p, phiKer θ l p • iteratedFDeriv ℝ n φ (y - p.2) ∂timeSpace I := by
  obtain ⟨h1, h2⟩ := smoothFamily_tconv hθ l hI hφ
  simp_rw [← h2]
  exact h1.iteratedFDeriv_integral isOpen_univ n (mem_univ y)

theorem integrable_tconv (hθ : 0 < θ) (l : Fin 2) (hI : I ⊆ Ioi 0) (hφ : BddSmooth φ)
    (y : Plane) : Integrable (fun p => phiKer θ l p * φ (y - p.2)) (timeSpace I) := by
  obtain ⟨M, hM⟩ := hφ.bound 0
  exact (integrable_phiKer hθ l hI).mul_bdd (c := M)
    (hφ.contDiff.continuous.comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun p => by simpa using hM (y - p.2))

/-- The whole integral. -/
theorem tconv_Ioi (hθ : 0 < θ) (l : Fin 2) (hφ : BddSmooth φ) (y : Plane) :
    tconv θ l (Ioi 0) φ y = pd l (kconv θ φ) y := by
  have hφ' : ContDiff ℝ (⊤ : ℕ∞) (pd l φ) := contDiff_pd hφ.contDiff l
  obtain ⟨M, hM⟩ := hφ.bound 0
  obtain ⟨M', hM'⟩ := hφ.bound 1
  have b0 : ∀ x, ‖φ x‖ ≤ M := fun x => by simpa using hM x
  have b1 : ∀ x, ‖pd l φ x‖ ≤ M' := fun x => by
    have := norm_iteratedFDeriv_pd_le hφ.contDiff l 0 x
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (hM' x)
  have h1 := (integral_yukawa_mul hθ (w := fun z => pd l φ (y - z))
    (hφ'.continuous.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun z => b1 _)).2
  rw [pd_kconv hθ hφ, kconv, h1, tconv, timeSpace,
    integral_prod _ (integrable_tconv hθ l Subset.rfl hφ y)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [phiKer, mul_assoc]
  rw [integral_const_mul]
  congr 1
  have dh := uDecay_heat_zero (mem_Ioi.1 ht)
  have hi {g : Plane → ℝ} (hg : UDecay (3 / 10) fun _ : Unit => g) : Integrable g := by
    obtain ⟨M, -, hM⟩ := hg.abs_le
    exact ((GaugeLemmas.integrable_exp (by norm_num)).const_mul M).mono'
      (hg.contDiff ()).continuous.aestronglyMeasurable (.of_forall fun x => hM () x)
  have hd (z : Plane) : fderiv ℝ (fun z => φ (y - z)) z (EuclideanSpace.single l 1) =
      -pd l φ (y - z) := by
    have h := ((hφ.contDiff.differentiable (by simp) (y - z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_sub y)).fderiv
    refine (congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single l 1)) h).trans ?_
    simp [pd]
  have c0 : Continuous fun z => φ (y - z) := hφ.contDiff.continuous.comp (by fun_prop)
  have c1 : Continuous fun z => pd l φ (y - z) := hφ'.continuous.comp (by fun_prop)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := heat t) (g := fun z => φ (y - z)) (v := EuclideanSpace.single l 1)
    ((hi (dh.pd l)).mul_bdd c0.aestronglyMeasurable (.of_forall fun z => b0 _))
    (by
      simp only [hd, mul_neg]
      exact ((hi dh).mul_bdd c1.aestronglyMeasurable (.of_forall fun z => b1 _)).neg)
    ((hi dh).mul_bdd c0.aestronglyMeasurable (.of_forall fun z => b0 _))
    (fun z _ => (contDiff_heat t).differentiable (by simp) z)
    (fun z _ => (hφ.contDiff.comp (contDiff_const.sub contDiff_id)).differentiable (by simp) z)
  simp only [hd, mul_neg, integral_neg, neg_inj] at key
  exact key.symm

/-- The times are divided into the first slices and the rest. -/
theorem tconv_split (hθ : 0 < θ) (l : Fin 2) (hφ : BddSmooth φ) (m : ℕ) (y : Plane) :
    tconv θ l (Ioi 0) φ y = tconv θ l (Ioc 0 ((1 / 4 : ℝ) ^ m)) φ y +
      ∑ j ∈ Finset.range (m + 1), tconv θ l (sliceTimes j) φ y := by
  have union {I J : Set ℝ} (hI : I ⊆ Ioi 0) (hJ : J ⊆ Ioi 0) (hJm : MeasurableSet J)
      (hd : Disjoint I J) : tconv θ l (I ∪ J) φ y = tconv θ l I φ y + tconv θ l J φ y := by
    have e : timeSpace (I ∪ J) = timeSpace I + timeSpace J := by
      rw [timeSpace, Measure.restrict_union hd hJm, Measure.add_prod]; rfl
    rw [tconv, e, integral_add_measure (integrable_tconv hθ l hI hφ y)
      (integrable_tconv hθ l hJ hφ y)]
    rfl
  have hs (j : ℕ) : sliceTimes j ⊆ Ioi 0 := (sliceTimes_subset j).trans
    (Ioi_subset_Ioi (quarter_pow_pos j).le)
  have h1 : ∑ j ∈ Finset.range (m + 1), tconv θ l (sliceTimes j) φ y =
      tconv θ l (Ioi ((1 / 4 : ℝ) ^ m)) φ y := by
    induction m with
    | zero => simp [sliceTimes]
    | succ m ih =>
      have hle : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
      rw [Finset.sum_range_succ, ih, ← Ioc_union_Ioi_eq_Ioi hle, add_comm]
      exact (union (hs (m + 1)) (Ioi_subset_Ioi (quarter_pow_pos m).le) measurableSet_Ioi
        (Ioc_disjoint_Ioi le_rfl)).symm
  rw [h1, ← Ioc_union_Ioi_eq_Ioi (quarter_pow_pos m).le]
  exact union Ioc_subset_Ioi_self (Ioi_subset_Ioi (quarter_pow_pos m).le) measurableSet_Ioi
    (Ioc_disjoint_Ioi le_rfl)

/-- For a slice the derivatives are on the kernel. -/
theorem tconv_slice (hθ : 1 / 2 ≤ θ) (l : Fin 2) (hφ : BddSmooth φ) (j : ℕ) (y : Plane) :
    tconv θ l (sliceTimes j) φ y =
      ∫ w, φ w * pd l (slab (sliceTimes j) fun t => Real.exp (-(θ * t))) (y - w) := by
  have hθ0 : 0 < θ := by linarith
  have hs : sliceTimes j ⊆ Ioi 0 := (sliceTimes_subset j).trans
    (Ioi_subset_Ioi (quarter_pow_pos j).le)
  rw [tconv, timeSpace, integral_prod_symm _ (integrable_tconv hθ0 l hs hφ y),
    ← integral_sub_left_eq_self _ volume y]
  congr 1; funext w
  dsimp only
  rw [integral_mul_const, sub_sub_cancel, mul_comm]
  congr 1
  obtain ⟨h1, h2⟩ := (smoothFamily_slab (isWeight_exp hθ) (quarter_pow_pos j)
    (measurableSet_sliceTimes j) (sliceTimes_subset j)).fderiv_integral isOpen_univ
      (mem_univ (y - w))
  have h3 := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single l 1)) h2
  refine Eq.trans ?_ h3.symm
  rw [ContinuousLinearMap.integral_apply h1]
  congr 1; funext t
  exact (pd_const_mul (contDiff_heat t) _ l _).symm

end PlanarDrift.ResidualTests
