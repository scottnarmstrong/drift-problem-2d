module

public import PlanarDrift.Proofs.Flow.FreeSum.Periodize
public import PlanarDrift.Proofs.Flow.Bonds.KernelConv
public import PlanarDrift.Proofs.Bg.Kernels.ResolventUnique
public import Mathlib.Analysis.Distribution.TemperateGrowth

/-! The identity `x_i (G * u) = G * (x_i u) - 2σ ∂_i(G * G * u)` for the kernel `G` of
`(θ-σΔ)⁻¹`, for `Flow.FreeSum.Stmt` (ii); here with `yukawa θ`. The kernel form is
`x_i yukawa θ = -2 yukawa θ * ∂_i yukawa θ`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

namespace PlanarDrift.FreeSum

open Kernels

/-! ### Associativity -/

theorem conv_conv_at {a b c : Plane → ℝ} {x : Plane}
    (h : Integrable (fun p : Plane × Plane => a (x - p.1) * (b (p.1 - p.2) * c p.2))
      (volume.prod volume)) : conv a (conv b c) x = conv (conv a b) c x := by
  calc _ = ∫ z, ∫ y, a (x - z) * (b (z - y) * c y) :=
        integral_congr_ae (.of_forall fun z => (integral_const_mul _ _).symm)
    _ = ∫ y, ∫ z, a (x - z) * (b (z - y) * c y) :=
        integral_integral_swap (f := fun z y => a (x - z) * (b (z - y) * c y)) h
    _ = _ := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [conv]
        rw [← integral_mul_const,
          ← integral_sub_right_eq_self (fun w => a (x - y - w) * b w * c y) y]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only
        rw [mul_assoc]
        congr 2; abel

theorem conv_conv {a b c : Plane → ℝ} (ha : Integrable a) (hb : Integrable b) (hc : Integrable c)
    (hm : Measurable a) : conv a (conv b c) =ᵐ[volume] conv (conv a b) c := by
  have h1 := integrable_pair hb hc
  have h2 : Integrable (fun q : Plane × (Plane × Plane) =>
      a (q.1 - q.2.1) * (b (q.2.1 - q.2.2) * c q.2.2)) (volume.prod (volume.prod volume)) := by
    have m : AEStronglyMeasurable (fun q : Plane × (Plane × Plane) =>
        a (q.1 - q.2.1) * (b (q.2.1 - q.2.2) * c q.2.2)) (volume.prod (volume.prod volume)) :=
      (hm.comp (measurable_fst.sub measurable_snd.fst)).aestronglyMeasurable.mul
        h1.aestronglyMeasurable.comp_snd
    refine (integrable_prod_iff' m).2 ⟨.of_forall fun q => ?_, ?_⟩
    · exact (ha.comp_sub_right q.1).mul_const (b (q.1 - q.2) * c q.2)
    · refine (h1.norm.const_mul (∫ x, ‖a x‖)).congr (.of_forall fun q => ?_)
      simp only [norm_mul]
      rw [integral_mul_const, integral_sub_right_eq_self (fun x => ‖a x‖)]
  filter_upwards [h2.prod_right_ae] with x hx
  exact conv_conv_at hx

/-! ### Products with a coordinate -/

theorem bddSmooth_mul {g f : Plane → ℝ} {c : ℝ} (hc : 0 < c) (hg : g.HasTemperateGrowth)
    (hf : UDecay c fun _ : Unit => f) : BddSmooth fun x => g x * f x where
  contDiff := hg.1.mul (hf.contDiff ())
  bound n := by
    choose k A hA using hg.2
    choose M hM0 hM using hf.bound
    have hb : ∀ (m : ℕ) (x : Plane), (1 + ‖x‖) ^ m * Real.exp (-(c * ‖x‖)) ≤
        m.factorial * Real.exp c / c ^ m := fun m x => by
      have h1 := Real.pow_div_factorial_le_exp (c * (1 + ‖x‖)) (by positivity) m
      rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h1
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    refine ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
      (|A j| * M (n - j) * ((k j).factorial * Real.exp c / c ^ k j)), fun x => ?_⟩
    refine (norm_iteratedFDeriv_mul_le hg.1 (hf.contDiff ()) x (n := n)
      (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ (|A j| * (1 + ‖x‖) ^ k j) * (M (n - j) * Real.exp (-(c * ‖x‖))) := by
          have h1 : A j * (1 + ‖x‖) ^ k j ≤ |A j| * (1 + ‖x‖) ^ k j := by
            gcongr; exact le_abs_self _
          exact mul_le_mul ((hA j x).trans h1) (hM (n - j) () x) (norm_nonneg _) (by positivity)
      _ = |A j| * M (n - j) * ((1 + ‖x‖) ^ k j * Real.exp (-(c * ‖x‖))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb _ x) (mul_nonneg (abs_nonneg _) (hM0 _))

theorem temperate_coord (i : Fin 2) : (fun x : Plane => x i).HasTemperateGrowth :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).hasTemperateGrowth

theorem pd_coord_mul {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin 2) (x : Plane) :
    pd j (fun y => y i * f y) x = (if i = j then 1 else 0) * f x + x i * pd j f x := by
  have h1 : HasFDerivAt (fun y : Plane => y i) (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).hasFDerivAt
  have h2 := h1.fun_mul (hf.differentiable (by simp) x).hasFDerivAt
  rw [pd, h2.fderiv]
  simp [pd]
  ring

theorem lap_coord_mul {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) (x : Plane) :
    lap (fun y => y i * f y) x = x i * lap f x + 2 * pd i f x := by
  have h : ∀ j, pd j (pd j fun y => y i * f y) x =
      2 * ((if i = j then 1 else 0) * pd j f x) + x i * pd j (pd j f) x := fun j => by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun y : Plane => (if i = j then (1 : ℝ) else 0) * f y :=
      contDiff_const.mul hf
    have h2 : ContDiff ℝ (⊤ : ℕ∞) fun y : Plane => y i * pd j f y :=
      (temperate_coord i).1.mul (contDiff_pd hf j)
    rw [funext (pd_coord_mul hf i j), pd_add h1 h2, pd_const_mul hf,
      pd_coord_mul (contDiff_pd hf j)]
    ring
  rw [lap, h, h, lap]
  fin_cases i <;> simp <;> ring

/-! ### The kernel -/

/-- The partial derivative of the kernel. -/
@[expose] noncomputable def dk (θ : ℝ) (i : Fin 2) (z : Plane) : ℝ := (∇ (yukawa θ) z) i

variable {θ : ℝ}

theorem integrable_dk (hθ : 0 < θ) (i : Fin 2) : Integrable (dk θ i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (integrable_gradient_yukawa hθ)

theorem pd_eq (i : Fin 2) (f : Plane → ℝ) (b : Plane) : pd i f b = (∇ f b) i := by
  have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i (1 : ℝ))
    (y := fderiv ℝ f b)
  rw [Kernels.pd, ← this, EuclideanSpace.inner_single_right]
  simp [gradient]

theorem pd_conv (hθ : 0 < θ) {φ : Plane → ℝ} (hφ : BddSmooth φ) (i : Fin 2) (x : Plane) :
    pd i (conv (yukawa θ) φ) x = conv (dk θ i) φ x := by
  obtain ⟨M, hM⟩ := hφ.bound 0
  have hM' : ∀ y, |φ y| ≤ M := fun y => by simpa using hM y
  have hm : AEStronglyMeasurable φ volume := hφ.contDiff.continuous.aestronglyMeasurable
  have h2 := gradient_yukawa_conv hθ hm (.of_forall hM') x
  have hi : Integrable fun y => φ y • ∇ (yukawa θ) (x - y) :=
    ((integrable_gradient_yukawa hθ).comp_sub_left x).bdd_smul M hm (.of_forall hM')
  rw [pd_eq]
  change (∇ (fun x => ∫ y, yukawa θ (x - y) * φ y) x) i = _
  rw [h2]
  refine ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi).symm.trans ?_
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [dk, mul_comm]

/-- `x_i yukawa θ = -2 yukawa θ * ∂_i yukawa θ`. -/
theorem coord_mul_yukawa (hθ : 0 < θ) (i : Fin 2) :
    (fun w : Plane => w i * yukawa θ w) =ᵐ[volume]
      fun w => -2 * conv (yukawa θ) (dk θ i) w := by
  have iy := integrable_yukawa hθ
  have id := integrable_dk hθ i
  have ic := integrable_conv iy id
  have hc : 0 < √θ / 4 := by have := Real.sqrt_pos.2 hθ; positivity
  have key : ∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ w, φ w • (w i * yukawa θ (0 - w) - 2 * conv (yukawa θ) (dk θ i) (0 - w)) = 0 := by
    intro φ h1 h2
    have hφ := bddSmooth_of_compact h1 h2
    obtain ⟨B, hB⟩ := h1.continuous.bounded_above_of_compact_support h2
    have hU := uDecay_of_compact h1 h2 (√θ / 4)
    have hV : UDecay (√θ / 4) fun _ : Unit => kconv θ φ := hU.kconv hθ hc.le (by linarith)
    have eV : kconv θ φ = conv (yukawa θ) φ := funext fun x => (conv_eq _ _ x).symm
    have h3 := kconv_apply hθ (bddSmooth_mul hc (temperate_coord i) hV) 0
    have h4 : (fun y : Plane => θ * (y i * kconv θ φ y) - lap (fun y => y i * kconv θ φ y) y) =
        fun y => y i * φ y - 2 * conv (dk θ i) φ y := by
      funext y
      rw [lap_coord_mul (hV.contDiff ()), lap_kconv_eq hθ hc.le hU, ← pd_conv hθ hφ, eV]
      ring
    have h5 : conv (yukawa θ) (fun y => y i * φ y - 2 * conv (dk θ i) φ y) 0 = 0 := by
      rw [← h4, conv_eq]
      simpa [kconv] using h3
    have hx : Continuous fun y : Plane => y i * φ y := (temperate_coord i).1.continuous.mul
      h1.continuous
    obtain ⟨B', hB'⟩ := hx.bounded_above_of_compact_support h2.mul_left
    have i1 : Integrable fun y => yukawa θ (0 - y) * (y i * φ y) :=
      (iy.comp_sub_left 0).mul_bdd (c := B') hx.aestronglyMeasurable (.of_forall hB')
    have i0 : Integrable (fun p : Plane × Plane =>
        yukawa θ (0 - p.1) * (dk θ i (p.1 - p.2) * φ p.2)) (volume.prod volume) := by
      have j := (integrable_pair (id.comp_neg) (iy.comp_neg)).swap
      refine (j.mul_bdd (c := B) (g := fun p => φ p.2)
        (h1.continuous.comp continuous_snd).aestronglyMeasurable
        (.of_forall fun p => hB _)).congr (.of_forall fun p => ?_)
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, neg_sub, zero_sub]
      ring
    have h6 := conv_conv_at i0
    have i2 : Integrable fun y => yukawa θ (0 - y) * conv (dk θ i) φ y := by
      refine i0.integral_prod_left.congr (.of_forall fun y => ?_)
      exact integral_const_mul (yukawa θ (0 - y)) fun w => dk θ i (y - w) * φ w
    have i3 : Integrable fun w => conv (yukawa θ) (dk θ i) (0 - w) * φ w :=
      (ic.comp_sub_left 0).mul_bdd (c := B) h1.continuous.aestronglyMeasurable (.of_forall hB)
    have h7 : conv (yukawa θ) (fun y => y i * φ y - 2 * conv (dk θ i) φ y) 0 =
        (∫ y, yukawa θ (0 - y) * (y i * φ y)) - 2 * conv (yukawa θ) (conv (dk θ i) φ) 0 := by
      rw [conv, conv, ← integral_const_mul, ← integral_sub i1 (i2.const_mul 2)]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only; ring
    rw [h5, h6] at h7
    rw [h7, conv, ← integral_const_mul, ← integral_sub i1 (i3.const_mul 2)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [smul_eq_mul]; ring
  have hl : LocallyIntegrable
      (fun w : Plane => w i * yukawa θ (0 - w) - 2 * conv (yukawa θ) (dk θ i) (0 - w)) volume := by
    refine LocallyIntegrable.sub ?_ ((ic.comp_sub_left 0).const_mul 2).locallyIntegrable
    exact ((iy.comp_sub_left 0).locallyIntegrable).continuous_mul
      (temperate_coord i).1.continuous
  have h := ae_eq_zero_of_integral_contDiff_smul_eq_zero hl key
  filter_upwards [(volume.measurePreserving_sub_left (0 : Plane)).quasiMeasurePreserving.ae h]
    with w hw
  rw [sub_sub_cancel] at hw
  simp only [zero_sub, PiLp.neg_apply] at hw
  linarith

theorem integrable_coord_yukawa (hθ : 0 < θ) (i : Fin 2) :
    Integrable fun w : Plane => w i * yukawa θ w :=
  ((integrable_conv (integrable_yukawa hθ) (integrable_dk hθ i)).const_mul (-2)).congr
    (coord_mul_yukawa hθ i).symm

/-- `x_i (yukawa θ * u) = yukawa θ * (x_i u) - 2 yukawa θ * (∂_i yukawa θ * u)`. -/
theorem coord_mul_conv (hθ : 0 < θ) (i : Fin 2) {u : Plane → ℝ} (hu : Integrable u)
    (hu' : Integrable fun x : Plane => x i * u x) :
    (fun x : Plane => x i * conv (yukawa θ) u x) =ᵐ[volume] fun x =>
      conv (yukawa θ) (fun y => y i * u y) x -
        2 * conv (yukawa θ) (conv (dk θ i) u) x := by
  have iy := integrable_yukawa hθ
  have id := integrable_dk hθ i
  filter_upwards [ae_integrable_conv iy hu', ae_integrable_conv (integrable_coord_yukawa hθ i) hu,
    conv_conv iy id hu (Res.measurable_yukawa θ)] with x h1 h2 h3
  have h4 : conv (fun w : Plane => w i * yukawa θ w) u x =
      -2 * conv (conv (yukawa θ) (dk θ i)) u x := by
    rw [conv_congr_left (coord_mul_yukawa hθ i), conv, conv, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by simp only; ring)
  rw [h3]
  have h5 : x i * conv (yukawa θ) u x = conv (yukawa θ) (fun y => y i * u y) x +
      conv (fun w : Plane => w i * yukawa θ w) u x := by
    rw [conv, conv, conv, ← integral_const_mul, ← integral_add h1 h2]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [PiLp.sub_apply]; ring
  rw [h5, h4]; ring

end PlanarDrift.FreeSum
