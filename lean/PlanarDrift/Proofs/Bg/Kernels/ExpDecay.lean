module

public import PlanarDrift.Proofs.Bg.Kernels.YukawaConv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Families of smooth functions whose derivatives decay exponentially, uniformly in the family;
their convolution with the kernel of `(θ-Δ)⁻¹`; and the approximation by test functions. For
`Bg.ResolventUnique` and `Bg.ResolventUniqueField` (§11.1). -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Kernels

/-- The partial derivative. -/
@[expose] noncomputable def pd (i : Fin 2) (f : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The Laplacian as a sum of partial derivatives. -/
@[expose] noncomputable def lap (f : Plane → ℝ) (x : Plane) : ℝ := pd 0 (pd 0 f) x + pd 1 (pd 1 f) x

theorem contDiff_pd {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (pd i f) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const

theorem laplacian_eq_lap {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Plane) :
    Δ f x = lap f x := by
  rw [Basic.laplacian_eq_sum, Fin.sum_univ_two, ← fderiv_fderiv_apply hf, ← fderiv_fderiv_apply hf]
  rfl

theorem pd_add {f g : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (i : Fin 2) (x : Plane) : pd i (fun x => f x + g x) x = pd i f x + pd i g x := by
  unfold pd
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem pd_const_mul {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) (i : Fin 2)
    (x : Plane) : pd i (fun x => c * f x) x = c * pd i f x := by
  unfold pd
  rw [fderiv_const_mul (hf.differentiable (by simp) x)]
  rfl

theorem pd_comm {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin 2) (x : Plane) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have h0 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero x
  have h (v w : Plane) : fderiv ℝ (fun y => fderiv ℝ f y v) x w =
      fderiv ℝ (fderiv ℝ f) x w v := by
    rw [fderiv_clm_apply h0 (differentiableAt_const v)]; simp
  unfold pd
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

variable {ι : Type*} {c : ℝ} {φ ψ : ι → Plane → ℝ}

/-- All derivatives decay like `e^{-c|x|}`, uniformly in the family. -/
structure UDecay (c : ℝ) (φ : ι → Plane → ℝ) : Prop where
  contDiff : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)
  bound : ∀ n : ℕ, ∃ M, 0 ≤ M ∧ ∀ k x,
    ‖iteratedFDeriv ℝ n (φ k) x‖ ≤ M * Real.exp (-(c * ‖x‖))

namespace UDecay

theorem contDiffAt (h : UDecay c φ) (k : ι) (n : ℕ) (x : Plane) : ContDiffAt ℝ n (φ k) x :=
  ((h.contDiff k).of_le (by exact_mod_cast le_top)).contDiffAt

theorem add (h : UDecay c φ) (h' : UDecay c ψ) : UDecay c fun k x => φ k x + ψ k x where
  contDiff k := (h.contDiff k).add (h'.contDiff k)
  bound n := by
    obtain ⟨M, hM, hb⟩ := h.bound n
    obtain ⟨M', hM', hb'⟩ := h'.bound n
    refine ⟨M + M', by positivity, fun k x => ?_⟩
    have e : iteratedFDeriv ℝ n (fun x => φ k x + ψ k x) x =
      iteratedFDeriv ℝ n (φ k) x + iteratedFDeriv ℝ n (ψ k) x :=
      iteratedFDeriv_add_apply (h.contDiffAt k n x) (h'.contDiffAt k n x)
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hb k x) (hb' k x))

theorem const_mul (h : UDecay c φ) (a : ℝ) : UDecay c fun k x => a * φ k x where
  contDiff k := contDiff_const.mul (h.contDiff k)
  bound n := by
    obtain ⟨M, hM, hb⟩ := h.bound n
    refine ⟨|a| * M, by positivity, fun k x => ?_⟩
    have e : iteratedFDeriv ℝ n (fun x => a * φ k x) x = a • iteratedFDeriv ℝ n (φ k) x :=
      iteratedFDeriv_const_smul_apply' (a := a) (h.contDiffAt k n x)
    rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb k x) (abs_nonneg _)

theorem pd (h : UDecay c φ) (i : Fin 2) : UDecay c fun k => pd i (φ k) where
  contDiff k := contDiff_pd (h.contDiff k) i
  bound n := by
    obtain ⟨M, hM, hb⟩ := h.bound (n + 1)
    set L := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ) : Plane)
    refine ⟨‖L‖ * M, by positivity, fun k x => ?_⟩
    have h1 : ContDiffAt ℝ n (fderiv ℝ (φ k)) x :=
      ((h.contDiff k).fderiv_right (m := (n : ℕ∞)) (by norm_cast; exact le_top)).contDiffAt
    have h2 := L.norm_iteratedFDeriv_comp_left h1 le_rfl
    rw [norm_iteratedFDeriv_fderiv] at h2
    rw [mul_assoc]
    exact h2.trans (mul_le_mul_of_nonneg_left (hb k x) (norm_nonneg _))

theorem lap (h : UDecay c φ) : UDecay c fun k => lap (φ k) :=
  ((h.pd 0).pd 0).add ((h.pd 1).pd 1)

theorem abs_le (h : UDecay c φ) : ∃ M, 0 ≤ M ∧ ∀ k x, |φ k x| ≤ M * Real.exp (-(c * ‖x‖)) := by
  obtain ⟨M, hM, hb⟩ := h.bound 0
  exact ⟨M, hM, fun k x => by simpa using hb k x⟩

theorem bddSmooth (h : UDecay c φ) (hc : 0 ≤ c) (k : ι) : BddSmooth (φ k) where
  contDiff := h.contDiff k
  bound n := by
    obtain ⟨M, hM, hb⟩ := h.bound n
    refine ⟨M, fun x => (hb k x).trans (mul_le_of_le_one_right hM ?_)⟩
    exact Real.exp_le_one_iff.2 (by simp; positivity)

end UDecay

/-- A smooth function with compact support decays at every rate. -/
theorem uDecay_of_compact {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (c : ℝ) : UDecay c fun _ : Unit => f where
  contDiff _ := hf
  bound n := by
    have h1 : Continuous fun x => Real.exp (c * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖ :=
      (by fun_prop : Continuous fun x : Plane => Real.exp (c * ‖x‖)).mul
        (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    have h3 : HasCompactSupport fun x => ‖iteratedFDeriv ℝ n f x‖ :=
      (hc.iteratedFDeriv (𝕜 := ℝ) n).norm
    obtain ⟨M, hM⟩ := h1.bounded_above_of_compact_support h3.mul_left
    refine ⟨M, (norm_nonneg _).trans (hM 0), fun _ x => ?_⟩
    have h2 := hM x
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h2

/-! ### The convolution -/

/-- The convolution with the kernel of `(θ-Δ)⁻¹`. -/
@[expose] noncomputable def kconv (θ : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ z, yukawa θ z * f (x - z)

theorem integrable_yukawa_mul_exp {θ c : ℝ} (hθ : 0 < θ) (hc : c < √θ / 2) :
    Integrable fun z : Plane => yukawa θ z * Real.exp (c * ‖z‖) := by
  have hp := Real.pi_pos
  have h0 : 0 < √θ / 2 - c := by linarith
  set A := (4 * Real.pi)⁻¹ * 28 with hA
  have hA0 : 0 < A := by positivity
  have i1 := integrable_norm_rpow_mul_exp (a := 0) (by norm_num) h0
  have i2 := integrable_norm_rpow_mul_exp (a := 1) (by norm_num) h0
  refine ((i1.const_mul A).add (i2.const_mul (A * (√θ)⁻¹))).mono'
    ((integrable_yukawa hθ).aestronglyMeasurable.mul
      (by fun_prop : Continuous fun z : Plane => Real.exp (c * ‖z‖)).aestronglyMeasurable)
    (ae_ne_zero.mono fun z hz => ?_)
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [Real.norm_of_nonneg (mul_nonneg (yukawa_nonneg _ _) (Real.exp_pos _).le)]
  have h1 : Real.posLog (√θ * ‖z‖)⁻¹ ≤ (√θ)⁻¹ * ‖z‖⁻¹ := by
    rw [← mul_inv]
    exact max_le (by positivity) (Real.log_le_self (by positivity))
  have h2 : Real.exp (-(√θ * ‖z‖ / 2)) * Real.exp (c * ‖z‖) =
      Real.exp (-((√θ / 2 - c) * ‖z‖)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Pi.add_apply, neg_zero, Real.rpow_zero, one_mul, Real.rpow_neg_one]
  calc _ ≤ A * (1 + Real.posLog (√θ * ‖z‖)⁻¹) * Real.exp (-(√θ * ‖z‖ / 2)) *
        Real.exp (c * ‖z‖) := by gcongr; exact yukawa_le hθ hz
    _ = A * (1 + Real.posLog (√θ * ‖z‖)⁻¹) * Real.exp (-((√θ / 2 - c) * ‖z‖)) := by
      rw [mul_assoc, h2]
    _ ≤ A * (1 + (√θ)⁻¹ * ‖z‖⁻¹) * Real.exp (-((√θ / 2 - c) * ‖z‖)) := by gcongr
    _ = _ := by ring

theorem smoothFamily_kconv {θ : ℝ} (hθ : 0 < θ) {f : Plane → ℝ} (hf : BddSmooth f) :
    SmoothFamily volume (fun z x => yukawa θ z * f (x - z)) (univ : Set Plane) ∧
    ∀ n z x, iteratedFDeriv ℝ n (fun x => yukawa θ z * f (x - z)) x =
      yukawa θ z • iteratedFDeriv ℝ n f (x - z) := by
  have e : ∀ n z x, iteratedFDeriv ℝ n (fun x => yukawa θ z * f (x - z)) x =
      yukawa θ z • iteratedFDeriv ℝ n f (x - z) := by
    intro n z x
    have h : ContDiffAt ℝ n (fun x => f (x - z)) x :=
      ((hf.contDiff.comp (contDiff_id.sub contDiff_const)).of_le
        (by exact_mod_cast le_top)).contDiffAt
    rw [← iteratedFDeriv_comp_sub]
    exact iteratedFDeriv_const_smul_apply' (a := yukawa θ z) h
  refine ⟨⟨fun z => contDiff_const.mul (hf.contDiff.comp (contDiff_id.sub contDiff_const)),
    fun n x _ => ?_, fun n x _ => ?_⟩, e⟩
  · simp_rw [e]
    exact (integrable_yukawa hθ).aestronglyMeasurable.smul
      ((hf.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (by fun_prop)).aestronglyMeasurable
  · obtain ⟨M, hM⟩ := hf.bound n
    refine ⟨1, one_pos, fun z => yukawa θ z * M, (integrable_yukawa hθ).mul_const M,
      .of_forall fun z y _ => ?_⟩
    rw [e, norm_smul, Real.norm_of_nonneg (yukawa_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hM _) (yukawa_nonneg _ _)

theorem integrable_kconv {θ : ℝ} (hθ : 0 < θ) {f : Plane → ℝ} (hf : BddSmooth f) (x : Plane) :
    Integrable fun z => yukawa θ z * f (x - z) := by
  obtain ⟨M, hM⟩ := hf.bound 0
  exact (integrable_yukawa hθ).mul_bdd (c := M)
    (hf.contDiff.continuous.comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun z => by simpa using hM (x - z))

theorem kconv_add {θ : ℝ} (hθ : 0 < θ) {f g : Plane → ℝ} (hf : BddSmooth f) (hg : BddSmooth g)
    (x : Plane) : kconv θ (fun x => f x + g x) x = kconv θ f x + kconv θ g x := by
  unfold kconv
  rw [← integral_add (integrable_kconv hθ hf x) (integrable_kconv hθ hg x)]
  congr 1; ext z; ring

theorem pd_kconv {θ : ℝ} (hθ : 0 < θ) {f : Plane → ℝ} (hf : BddSmooth f) (i : Fin 2) (x : Plane) :
    pd i (kconv θ f) x = kconv θ (pd i f) x := by
  obtain ⟨h1, h2⟩ := (smoothFamily_kconv hθ hf).1.fderiv_integral isOpen_univ (mem_univ x)
  have e : ∀ z, fderiv ℝ (fun x => yukawa θ z * f (x - z)) x = yukawa θ z • fderiv ℝ f (x - z) := by
    intro z
    have h : HasFDerivAt (fun x => f (x - z)) (fderiv ℝ f (x - z)) x := by
      have h5 := (hf.contDiff.differentiable (by simp) (x - z)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const z)
      rw [ContinuousLinearMap.comp_id] at h5
      exact h5
    exact (h.const_mul _).fderiv
  simp_rw [e] at h1 h2
  unfold pd kconv
  rw [h2, ContinuousLinearMap.integral_apply h1]
  rfl

/-- The convolution inverts `θ - Δ`. -/
theorem kconv_apply {θ : ℝ} (hθ : 0 < θ) {f : Plane → ℝ} (hf : BddSmooth f) (x : Plane) :
    kconv θ (fun y => θ * f y - lap f y) x = f x := by
  have h := integral_yukawa_mul_apply hθ (hf.reflect x)
  simp only [laplacian_reflect hf.contDiff, sub_zero, laplacian_eq_lap hf.contDiff] at h
  exact h

theorem UDecay.kconv {θ : ℝ} (hθ : 0 < θ) (h : UDecay c φ) (hc : 0 ≤ c) (hcθ : c < √θ / 2) :
    UDecay c fun k => kconv θ (φ k) where
  contDiff k := contDiffOn_univ.1
    ((smoothFamily_kconv hθ (h.bddSmooth hc k)).1.contDiffOn isOpen_univ)
  bound n := by
    obtain ⟨M, hM, hb⟩ := h.bound n
    have hi := integrable_yukawa_mul_exp hθ hcθ
    have hpos : 0 ≤ ∫ z : Plane, yukawa θ z * Real.exp (c * ‖z‖) := integral_nonneg fun z =>
      mul_nonneg (yukawa_nonneg _ _) (Real.exp_pos _).le
    refine ⟨M * ∫ z : Plane, yukawa θ z * Real.exp (c * ‖z‖), by positivity, fun k x => ?_⟩
    obtain ⟨h1, h2⟩ := smoothFamily_kconv hθ (h.bddSmooth hc k)
    have h3 := h1.iteratedFDeriv_integral isOpen_univ n (mem_univ x)
    simp_rw [h2] at h3
    refine (congrArg norm h3).trans_le ((norm_integral_le_of_norm_le
      (hi.const_mul (M * Real.exp (-(c * ‖x‖)))) (.of_forall fun z => ?_)).trans_eq ?_)
    · rw [norm_smul, Real.norm_of_nonneg (yukawa_nonneg _ _)]
      have h4 : Real.exp (-(c * ‖x - z‖)) ≤ Real.exp (-(c * ‖x‖)) * Real.exp (c * ‖z‖) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [norm_sub_norm_le x z]
      calc _ ≤ yukawa θ z * (M * (Real.exp (-(c * ‖x‖)) * Real.exp (c * ‖z‖))) :=
            mul_le_mul_of_nonneg_left ((hb k _).trans (by gcongr)) (yukawa_nonneg _ _)
        _ = _ := by ring
    · rw [integral_const_mul]; ring

/-! ### The approximation by test functions -/

/-- Near each point the family is eventually equal to `f`. -/
@[expose] def EvEq (φ : ℕ → Plane → ℝ) (f : Plane → ℝ) : Prop := ∀ x, ∀ᶠ k in atTop, φ k =ᶠ[𝓝 x] f

theorem EvEq.add {φ ψ : ℕ → Plane → ℝ} {f g : Plane → ℝ} (h : EvEq φ f) (h' : EvEq ψ g) :
    EvEq (fun k x => φ k x + ψ k x) fun x => f x + g x := fun x =>
  ((h x).and (h' x)).mono fun _ hk => hk.1.add hk.2

theorem EvEq.const_mul {φ : ℕ → Plane → ℝ} {f : Plane → ℝ} (h : EvEq φ f) (a : ℝ) :
    EvEq (fun k x => a * φ k x) fun x => a * f x := fun x =>
  (h x).mono fun _ hk => hk.fun_comp (a * ·)

theorem EvEq.pd {φ : ℕ → Plane → ℝ} {f : Plane → ℝ} (h : EvEq φ f) (i : Fin 2) :
    EvEq (fun k => pd i (φ k)) (pd i f) := fun x =>
  (h x).mono fun _ hk => (hk.fderiv (𝕜 := ℝ)).fun_comp fun L => L (EuclideanSpace.single i 1)

theorem EvEq.lap {φ : ℕ → Plane → ℝ} {f : Plane → ℝ} (h : EvEq φ f) :
    EvEq (fun k => lap (φ k)) (lap f) := ((h.pd 0).pd 0).add ((h.pd 1).pd 1)

theorem exists_approx {f : Plane → ℝ} (hf : UDecay c fun _ : Unit => f) :
    ∃ φ : ℕ → Plane → ℝ, (∀ k, HasCompactSupport (φ k)) ∧ UDecay c φ ∧ EvEq φ f := by
  let χ : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : BddSmooth (χ : Plane → ℝ) := bddSmooth_of_compact χ.contDiff χ.hasCompactSupport
  let a : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have ha : ∀ k, 0 < a k := fun k => by positivity
  have ha1 : ∀ k, a k ≤ 1 := fun k => inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])
  have hs : ∀ k, ContDiff ℝ (⊤ : ℕ∞) fun x => χ (a k • x) := fun k =>
    χ.contDiff.comp (contDiff_const_smul (a k))
  refine ⟨fun k x => χ (a k • x) * f x, fun k => ?_, ⟨fun k => (hs k).mul (hf.contDiff ()),
    fun n => ?_⟩, fun x => ?_⟩
  · exact (χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (a k) (ha k).ne')).mul_right
  · choose A hA using hχ.bound
    choose M hM hb using hf.bound
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * M (n - i),
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity)
        ((norm_nonneg _).trans (hA i 0))) (hM _), fun k x => ?_⟩
    refine (norm_iteratedFDeriv_mul_le (N := (⊤ : ℕ∞)) (hs k) (hf.contDiff ()) x
      (by exact_mod_cast le_top)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ‖iteratedFDeriv ℝ i (fun x => χ (a k • x)) x‖ ≤ A i := by
      have h2 := congrFun (iteratedFDeriv_comp_const_smul (a k)
        (χ.contDiff.of_le (by exact_mod_cast le_top) : ContDiff ℝ i (χ : Plane → ℝ))) x
      rw [h2, norm_smul, norm_pow, Real.norm_of_nonneg (ha k).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (ha k).le (ha1 k))).trans (hA i _)
    have h3 := hb (n - i) () x
    have hA0 : 0 ≤ A i := (norm_nonneg _).trans h1
    calc _ ≤ (n.choose i : ℝ) * A i * (M (n - i) * Real.exp (-(c * ‖x‖))) := by gcongr
      _ = _ := by ring
  · obtain ⟨m, hm⟩ := exists_nat_gt (‖x‖ + 1)
    filter_upwards [eventually_ge_atTop m] with k hk
    filter_upwards [ball_mem_nhds x one_pos] with y hy
    have h1 : ‖y‖ ≤ k + 1 := by
      have h2 : (m : ℝ) ≤ k := by exact_mod_cast hk
      have h3 := norm_sub_norm_le y x
      rw [mem_ball, dist_eq_norm] at hy
      linarith
    have h4 : χ (a k • y) = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (ha k).le]
      exact (inv_mul_le_iff₀ (by positivity)).2 (by simpa [χ] using h1))
    rw [h4, one_mul]

/-- Testing with the members of the family, in the limit. -/
theorem tendsto_integral_mul {u : Plane → ℝ} {B g : ℝ} (hg : g < c)
    (hm : AEStronglyMeasurable u volume) (hu : ∀ᵐ x, |u x| ≤ B * Real.exp (g * ‖x‖))
    {φ : ℕ → Plane → ℝ} {f : Plane → ℝ} (h : UDecay c φ) (h' : EvEq φ f) :
    (∀ k, Integrable fun x => u x * φ k x) ∧
      Tendsto (fun k => ∫ x, u x * φ k x) atTop (𝓝 (∫ x, u x * f x)) := by
  obtain ⟨M, hM, hb⟩ := h.abs_le
  have hi : Integrable fun x : Plane => B * M * (‖x‖ ^ (-(0 : ℝ)) * Real.exp (-((c - g) * ‖x‖))) :=
    (integrable_norm_rpow_mul_exp (by norm_num) (by linarith)).const_mul _
  have hle : ∀ k, ∀ᵐ x, ‖u x * φ k x‖ ≤
      B * M * (‖x‖ ^ (-(0 : ℝ)) * Real.exp (-((c - g) * ‖x‖))) := fun k => by
    filter_upwards [hu] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul hx (hb k x) (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq ?_
    rw [neg_zero, Real.rpow_zero, one_mul, mul_mul_mul_comm, ← Real.exp_add]
    congr 2; ring
  have hme : ∀ k, AEStronglyMeasurable (fun x => u x * φ k x) volume := fun k =>
    hm.mul (h.contDiff k).continuous.aestronglyMeasurable
  refine ⟨fun k => hi.mono' (hme k) (hle k), tendsto_integral_of_dominated_convergence _ hme hi hle
    (.of_forall fun x => ?_)⟩
  exact tendsto_const_nhds.congr' ((h' x).mono fun k hk =>
    congrArg (u x * ·) hk.eq_of_nhds.symm)

/-- A function which is orthogonal to the test functions vanishes. -/
theorem ae_eq_zero_of_test {u : Plane → ℝ} {B g : ℝ}
    (hm : AEStronglyMeasurable u volume) (hu : ∀ᵐ x, |u x| ≤ B * Real.exp (g * ‖x‖))
    (h : ∀ f : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → ∫ x, u x * f x = 0) :
    u =ᵐ[volume] 0 := by
  have hl : LocallyIntegrable u volume := by
    have h1 : LocallyIntegrable (fun x : Plane => B * Real.exp (g * ‖x‖)) volume :=
      (by fun_prop : Continuous fun x : Plane => B * Real.exp (g * ‖x‖)).locallyIntegrable
    exact h1.mono hm (hu.mono fun x hx => hx.trans (le_abs_self _))
  exact ae_eq_zero_of_integral_contDiff_smul_eq_zero hl fun f hf hc => by
    simpa [mul_comm] using h f hf hc

end PlanarDrift.Kernels
