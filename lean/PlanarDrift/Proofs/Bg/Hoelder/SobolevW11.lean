-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Statements.Bg.Regularity
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import PlanarDrift.Proofs.Bg.Hoelder.Cut
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Bg.Spaces.Product
import PlanarDrift.Proofs.Bg.SpacesNew.Dominated

/-! Proof of `Bg.SobolevW11.Stmt` (node `b.sobolev.w11`, §10.1): Sobolev's inequality of
`W^{1,1}` in `L²` for `H¹₀(U)`. For test functions it is in Mathlib; a limit gives it in sets of
finite measure, and a cutoff at the distance `n` in all open sets. -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace Hoelder

variable {U : Set Plane}

/-- The constant of the Sobolev inequality `W^{1,1} ⊂ L²` in the plane. -/
@[expose] noncomputable def sobolevConst : ℝ≥0 :=
  eLpNormLESNormFDerivOneConst (volume : Measure Plane) 2

theorem eLpNorm_isTest_le {φ : Plane → ℝ} (hφ : IsTest U φ) :
    eLpNorm φ 2 volume ≤ sobolevConst * eLpNorm (∇ φ) 1 volume := by
  have h := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure Plane) (hφ.contDiff.of_le (by simp))
    hφ.compact (p := 2) (by
      rw [finrank_euclideanSpace_fin]
      exact_mod_cast NNReal.HolderConjugate.two_two)
  refine h.trans (le_of_eq ?_)
  rw [sobolevConst]
  congr 1
  refine eLpNorm_congr_norm_ae ?_ ?_ (ae_of_all _ fun x => ?_)
  · exact (hφ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
  · exact hφ.continuous_gradient.aestronglyMeasurable
  · simp [gradient]

/-- Convergence in `L²` gives convergence of the norms. -/
theorem tendsto_eLpNorm_of_sub {E : Type*} [NormedAddCommGroup E] {μ : Measure Plane}
    {f : ℕ → Plane → E} {f' : Plane → E} (hf : ∀ n, MemLp (f n) 2 μ) (hf' : MemLp f' 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f' x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 (eLpNorm f' 2 μ)) := by
  have t := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f' hf').2 h).enorm
  simpa only [Lp.enorm_toLp] using t

/-- `‖w‖_{L²} ≤ C ‖∇w‖_{L¹}` in `H¹₀(U)`, for `U` of finite measure. -/
theorem eLpNorm_le_grad_one {w : Plane → ℝ} {r : Plane → Plane} (hw : IsH10 U w r)
    (hU : volume U ≠ ⊤) : eLpNorm w 2 (volume.restrict U) ≤
      sobolevConst * eLpNorm r 1 (volume.restrict U) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hw.approx
  have t1 := tendsto_eLpNorm_of_sub (fun n => (hφ n).memLp 2 _) hw.memLp h1
  have c : volume U ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hU
  have t2 : Tendsto (fun n => sobolevConst * (eLpNorm (fun x => ∇ (φ n) x - r x) 2
      (volume.restrict U) * volume U ^ (1 / 2 : ℝ) + eLpNorm r 1 (volume.restrict U))) atTop
      (𝓝 (sobolevConst * (0 * volume U ^ (1 / 2 : ℝ) + eLpNorm r 1 (volume.restrict U)))) :=
    ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.mul_const h2 (Or.inr c)).add_const _)
      (Or.inr (by simp))
  rw [zero_mul, zero_add] at t2
  refine le_of_tendsto_of_tendsto' t1 t2 fun n => ?_
  have hm := (hφ n).continuous_gradient.aestronglyMeasurable (μ := volume)
  calc eLpNorm (φ n) 2 (volume.restrict U) ≤ eLpNorm (φ n) 2 volume := eLpNorm_restrict_le _ _ _ _
    _ ≤ sobolevConst * eLpNorm (∇ (φ n)) 1 volume := eLpNorm_isTest_le (hφ n)
    _ = sobolevConst * eLpNorm (∇ (φ n)) 1 (volume.restrict U) := by
      rw [eLpNorm_restrict_eq_of_support_subset hm fun x hx => ?_]
      by_contra h
      exact hx ((hφ n).gradient_eq_zero_of_notMem h)
    _ ≤ _ := by
      gcongr
      have e : ∇ (φ n) = (fun x => ∇ (φ n) x - r x) + r := by ext x : 1; simp
      conv_lhs => rw [e]
      refine (eLpNorm_add_le le_rfl).trans ?_
      gcongr
      have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U) (p := 1) (q := 2)
        (by simp) (hm.restrict.sub hw.gradMemLp.aestronglyMeasurable)
      refine this.trans (le_of_eq ?_)
      rw [Measure.restrict_apply_univ]
      norm_num
      rfl

end Hoelder

open Hoelder

theorem Bg.SobolevW11.proof : Bg.SobolevW11.Stmt := by
  obtain ⟨K, hK, hcut⟩ := exists_cutoff
  refine ⟨sobolevConst, fun U u p hU h => ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  -- cutoffs between the squares of sides `n+1` and `2(n+1)`
  choose θ h1 h2 h3 h4 h5 using fun n : ℕ =>
    hcut 0 ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)) (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
  let S (n : ℕ) := openSquare 0 ((n : ℝ) + 1)
  have hS n : MeasurableSet (S n) := (Spaces.isOpen_openSquare _ _).measurableSet
  have mem (x : Plane) : ∀ᶠ n : ℕ in atTop, x ∈ S n := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖x‖)
    filter_upwards [eventually_ge_atTop N] with n hn i
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    have := abs_apply_le_norm x i
    simp only [PiLp.zero_apply, sub_zero]
    linarith
  -- the functions `θₙ u` tend to `u`
  have t1 : Tendsto (fun n => eLpNorm (fun x => θ n x * u x) 2 (volume.restrict U)) atTop
      (𝓝 (eLpNorm u 2 (volume.restrict U))) := by
    refine tendsto_eLpNorm_of_sub (fun n => Spaces.memLp_test_mul (h1 n) h.memLp) h.memLp ?_
    refine Spaces.tendsto_eLpNorm_of_ae_tendsto_of_norm_le (p := u)
      (fun n => (Spaces.memLp_test_mul (h1 n) h.memLp).aestronglyMeasurable.sub
        h.memLp.aestronglyMeasurable) h.memLp (fun n x => ?_) (ae_of_all _ fun x => ?_)
    · have : θ n x * u x - u x = (θ n x - 1) * u x := by ring
      rw [this, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(h2 n x).1, (h2 n x).2]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem x] with n hn
      rw [h3 n x fun i => (hn i).le]
      ring
  -- the error of the gradient tends to zero in `L¹`
  let A : ℝ≥0∞ := ENNReal.ofReal (2 * K)
  have t2 : Tendsto (fun n => eLpNorm ((S n)ᶜ.indicator u) 2 (volume.restrict U)) atTop (𝓝 0) := by
    refine Spaces.tendsto_eLpNorm_of_ae_tendsto_of_norm_le (p := u)
      (fun n => h.memLp.aestronglyMeasurable.indicator (hS n).compl) h.memLp
      (fun n x => norm_indicator_le_norm_self _ _) (ae_of_all _ fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem x] with n hn
    rw [indicator_of_notMem (by simpa using hn)]
  have t3 : Tendsto (fun n => sobolevConst * (eLpNorm p 1 (volume.restrict U) +
      A * eLpNorm ((S n)ᶜ.indicator u) 2 (volume.restrict U))) atTop
      (𝓝 (sobolevConst * (eLpNorm p 1 (volume.restrict U) + A * 0))) :=
    ENNReal.Tendsto.const_mul
      ((ENNReal.Tendsto.const_mul t2 (Or.inr ENNReal.ofReal_ne_top)).const_add _) (Or.inr (by simp))
  rw [mul_zero, add_zero] at t3
  refine le_of_tendsto_of_tendsto' t1 t3 fun n => ?_
  set V := U ∩ openSquare 0 (2 * ((n : ℝ) + 1)) with hV
  have hw := h.mul_test (h1 n)
  have hVt : volume V ≠ ⊤ := ne_top_of_le_ne_top (Spaces.volume_openSquare_ne_top _ _)
    (measure_mono inter_subset_right)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have e1 : eLpNorm (fun x => θ n x * u x) 2 (volume.restrict U) =
      eLpNorm (fun x => θ n x * u x) 2 (volume.restrict V) := by
    rw [hV, inter_comm, ← Measure.restrict_restrict (Spaces.isOpen_openSquare _ _).measurableSet]
    symm
    refine eLpNorm_restrict_eq_of_support_subset
      (Spaces.memLp_test_mul (h1 n) h.memLp).aestronglyMeasurable fun x hx => ?_
    by_contra h'
    exact hx (by simp [(h1 n).eq_zero_of_notMem h'])
  rw [e1]
  refine (eLpNorm_le_grad_one hw hVt).trans ?_
  gcongr
  have hVU : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono inter_subset_left le_rfl
  have mu := h.memLp.aestronglyMeasurable.mono_measure hVU
  have mp := h.gradMemLp.aestronglyMeasurable.mono_measure hVU
  have mθ := (h1 n).continuous.aestronglyMeasurable (μ := volume.restrict V)
  have mg := (h1 n).continuous_gradient.aestronglyMeasurable (μ := volume.restrict V)
  refine (eLpNorm_add_le (f := fun x => θ n x • p x) (g := fun x => u x • ∇ (θ n) x)
    le_rfl).trans ?_
  refine add_le_add ?_ ?_
  · refine (eLpNorm_mono (g := p) (mθ.smul mp) fun x => ?_).trans
      (eLpNorm_mono_measure _ hVU)
    rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (h2 n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h2 n x).2
  · calc eLpNorm (fun x => u x • ∇ (θ n) x) 1 (volume.restrict V)
        ≤ eLpNorm ((K / ((n : ℝ) + 1)) • (S n)ᶜ.indicator u) 1 (volume.restrict V) := by
          refine eLpNorm_mono (mu.smul mg) fun x => ?_
          by_cases hx : x ∈ S n
          · rw [h4 n x hx, smul_zero, norm_zero]; positivity
          · rw [Pi.smul_apply, indicator_of_mem (by simpa using hx), norm_smul, norm_smul,
              Real.norm_of_nonneg (r := K / _) (by positivity), mul_comm]
            gcongr
            refine (h5 n x).trans (le_of_eq ?_)
            ring
      _ ≤ A * eLpNorm ((S n)ᶜ.indicator u) 2 (volume.restrict V) := by
          refine eLpNorm_const_smul_le.trans ?_
          have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict V) (p := 1)
            (q := 2) (by simp) (mu.indicator (hS n).compl)
          refine (mul_le_mul_right this _).trans ?_
          rw [Measure.restrict_apply_univ, mul_comm (eLpNorm _ _ _), ← mul_assoc]
          gcongr
          obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 * ((n : ℝ) + 1) := ⟨_, rfl⟩
          have hL0 : 0 ≤ L := by rw [hL]; positivity
          have hv : volume V ≤ ENNReal.ofReal (L ^ (2 : ℝ)) := by
            refine (measure_mono inter_subset_right).trans (le_of_eq ?_)
            rw [volume_openSquare, Real.rpow_two, ENNReal.ofReal_pow hL0, hL]
          have h2 := ENNReal.rpow_le_rpow hv (z := 1 / 2) (by norm_num)
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← Real.rpow_mul hL0] at h2
          norm_num at h2 ⊢
          refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
          rw [Real.enorm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity), hL]
          congr 1
          field_simp
      _ ≤ _ := by gcongr

end PlanarDrift
