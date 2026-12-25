module

public import PlanarDrift.Proofs.Bg.Mean.Cells
public import PlanarDrift.Proofs.Flow.Bonds.Osc
public import PlanarDrift.Proofs.Flow.Bonds.Weights
public import Mathlib.Analysis.Convolution

/-! The sum of all translates by `ℤ²` of an integrable function, for `Flow.FreeSum.Stmt`
(§7.3): absolute convergence, the integral over a cell, and the fact that the sum
of the translates of a convolution depends only on the sum of the translates of the function. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open PlanarDrift.FlowSeries (latticePoint_add)

namespace PlanarDrift.FreeSum

open BgMean FlowBonds

/-- The sum of the translates of `F` by `ℤ²`. -/
@[expose] noncomputable def per (F : Plane → ℝ) (y : Plane) : ℝ :=
  ∑' k : Fin 2 → ℤ, F (y + latticePoint k)

theorem ae_shift {P : Plane → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ y : Plane, ∀ k : Fin 2 → ℤ, P (y + latticePoint k) :=
  ae_all_iff.2 fun k =>
    (measurePreserving_add_right volume (latticePoint k)).quasiMeasurePreserving.ae h

theorem per_congr {F F' : Plane → ℝ} (h : F =ᵐ[volume] F') : per F =ᵐ[volume] per F' := by
  filter_upwards [ae_shift h] with y hy
  exact tsum_congr hy

theorem per_add (F : Plane → ℝ) (y : Plane) (n : Fin 2 → ℤ) :
    per F (y + latticePoint n) = per F y := by
  rw [per, per, ← (Equiv.addLeft n).tsum_eq fun k => F (y + latticePoint k)]
  refine tsum_congr fun k => ?_
  rw [Equiv.coe_addLeft, latticePoint_add, add_assoc]

theorem lintegral_cells (f : Plane → ℝ≥0∞) (n : Fin 2 → ℤ) :
    ∑' k, ∫⁻ y in cellAt n, f (y + latticePoint k) = ∫⁻ y, f y := by
  have h1 : ∀ k, ∫⁻ y in cellAt n, f (y + latticePoint k) = ∫⁻ y in cellAt (n + k), f y := by
    intro k
    have h := (measurePreserving_add_right volume (latticePoint k)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight (latticePoint k)).measurableEmbedding f (cellAt (n + k))
    rw [← h]
    congr 2
    ext x
    simp only [mem_cellAt, mem_preimage, PiLp.add_apply, latticePoint, Pi.add_apply,
      Int.floor_add_intCast, add_left_inj]
  simp_rw [h1]
  have h2 := (Equiv.addLeft n).tsum_eq fun k => ∫⁻ y in cellAt k, f y
  simp only [Equiv.coe_addLeft] at h2
  rw [h2, ← lintegral_iUnion measurableSet_cellAt pairwise_disjoint_cellAt, iUnion_cellAt,
    Measure.restrict_univ]

theorem ae_summable {F : Plane → ℝ} (hF : Integrable F) :
    ∀ᵐ y, Summable fun k : Fin 2 → ℤ => F (y + latticePoint k) := by
  rw [← Measure.restrict_univ (μ := (volume : Measure Plane)), ← iUnion_cellAt,
    ae_restrict_iUnion_iff]
  intro n
  have hm : ∀ k : Fin 2 → ℤ, AEMeasurable (fun y => ‖F (y + latticePoint k)‖ₑ)
      (volume.restrict (cellAt n)) := fun k =>
    (hF.comp_add_right (latticePoint k)).aestronglyMeasurable.enorm.restrict
  have h1 : ∫⁻ y in cellAt n, ∑' k, ‖F (y + latticePoint k)‖ₑ ≠ ∞ := by
    rw [lintegral_tsum hm, lintegral_cells (fun y => ‖F y‖ₑ)]
    exact hF.hasFiniteIntegral.ne
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h1] with y hy
  refine Summable.of_norm ?_
  have := ENNReal.summable_toReal hy.ne
  simpa using this

/-- The integral as a sum of the integrals over the cells around the points of `ℤ²`. -/
theorem hasSum_cells {F : Plane → ℝ} (hF : Integrable F) :
    HasSum (fun k => ∫ y in openSquare 0 1, F (y + latticePoint k)) (∫ y, F y) := by
  set a : Plane := WithLp.toLp 2 fun _ => 1 / 2 with ha
  have e : openSquare 0 1 =ᵐ[volume] (fun y => y + a) ⁻¹' unitCell := by
    have h0 : ∀ᵐ x : Fin 2 → ℝ, ∀ i, x i ≠ -(1 / 2) := by
      refine ae_all_iff.2 fun i => ?_
      have h1 : ∀ᵐ t : ℝ, t ≠ -(1 / 2) := by simp [ae_iff]
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure ℝ)) i).ae h1
    have h2 := (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving.ae h0
    filter_upwards [h2] with x hx
    refine propext ?_
    change (∀ i, |x i - (0 : Plane) i| < 1 / 2) ↔ ∀ i, 0 ≤ (x + a) i ∧ (x + a) i < 1
    refine forall_congr' fun i => ?_
    have h3 : x i ≠ -(1 / 2) := hx i
    have h4 : (x + a) i = x i + 1 / 2 := by simp [ha]
    rw [h4, PiLp.zero_apply, sub_zero, abs_lt]
    constructor
    · intro h; constructor <;> linarith [h.1, h.2]
    · intro h
      exact ⟨lt_of_le_of_ne (by linarith [h.1]) (Ne.symm h3), by linarith [h.2]⟩
  have hF' : Integrable fun y => F (y - a) := hF.comp_sub_right a
  have h1 := hasSum_integral_iUnion (μ := volume) (f := fun y => F (y - a))
    measurableSet_cellAt pairwise_disjoint_cellAt (by rw [iUnion_cellAt]; exact hF'.integrableOn)
  rw [iUnion_cellAt, setIntegral_univ, integral_sub_right_eq_self] at h1
  refine hasSum_congr' h1 fun k => ?_
  rw [setIntegral_cellAt_eq, setIntegral_congr_set e]
  have h5 := (measurePreserving_add_right volume a).setIntegral_preimage_emb
    (MeasurableEquiv.addRight a).measurableEmbedding (fun y => F (y + latticePoint k - a)) unitCell
  rw [← h5]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  congr 1; abel

/-! ### Convolutions -/

/-- The convolution of the kernel `κ` with `f`. -/
@[expose] noncomputable def conv (κ f : Plane → ℝ) (x : Plane) : ℝ := ∫ y, κ (x - y) * f y

theorem conv_eq (κ f : Plane → ℝ) (x : Plane) : conv κ f x = ∫ z, κ z * f (x - z) := by
  rw [conv, ← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]

variable {κ f : Plane → ℝ}

theorem integrable_pair (hκ : Integrable κ) (hf : Integrable f) :
    Integrable (fun p : Plane × Plane => κ (p.1 - p.2) * f p.2) (volume.prod volume) := by
  refine (hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hκ).congr (.of_forall fun p => ?_)
  simp [mul_comm]

theorem integrable_conv (hκ : Integrable κ) (hf : Integrable f) : Integrable (conv κ f) :=
  (integrable_pair hκ hf).integral_prod_left

theorem integral_conv (hκ : Integrable κ) (hf : Integrable f) :
    ∫ x, conv κ f x = (∫ z, κ z) * ∫ y, f y := by
  have h := integral_integral_swap (f := fun x y => κ (x - y) * f y) (integrable_pair hκ hf)
  change ∫ x, conv κ f x = _ at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  rw [integral_mul_const, integral_sub_right_eq_self]

theorem ae_integrable_conv (hκ : Integrable κ) (hf : Integrable f) :
    ∀ᵐ x, Integrable fun y => κ (x - y) * f y := (integrable_pair hκ hf).prod_right_ae

theorem conv_congr_left {κ' : Plane → ℝ} (h : κ =ᵐ[volume] κ') : conv κ f = conv κ' f :=
  funext fun x => integral_congr_ae
    (((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae h).mono fun y hy => by
      simp only [hy])

/-- The sum of the translates of a convolution. -/
theorem per_conv (hκ : Integrable κ) (hf : Integrable f) :
    per (conv κ f) =ᵐ[volume] fun y => ∫ z, κ z * per f (y - z) := by
  have h1 := ae_summable (integrable_pair hκ hf).integral_norm_prod_left
  filter_upwards [h1, ae_shift (ae_integrable_conv hκ hf)] with y h1 h2
  have e : ∀ k : Fin 2 → ℤ, ∀ z : Plane,
      κ (y + latticePoint k - (y + latticePoint k - z)) * f (y + latticePoint k - z) =
        κ z * f (y - z + latticePoint k) := fun k z => by
    rw [sub_sub_cancel]; congr 2; abel
  have h3 : ∀ k : Fin 2 → ℤ, Integrable fun z => κ z * f (y - z + latticePoint k) := fun k =>
    ((h2 k).comp_sub_left (y + latticePoint k)).congr (.of_forall (e k))
  have h4 : ∀ k : Fin 2 → ℤ, ∫ z, ‖κ (y + latticePoint k - z) * f z‖ =
      ∫ z, ‖κ z * f (y - z + latticePoint k)‖ := fun k => by
    rw [← integral_sub_left_eq_self _ volume (y + latticePoint k)]
    exact integral_congr_ae (.of_forall fun z => congrArg norm (e k z))
  simp only [h4] at h1
  have h5 := hasSum_integral_of_summable_integral_norm h3 h1
  have h6 : ∀ k : Fin 2 → ℤ, conv κ f (y + latticePoint k) =
      ∫ z, κ z * f (y - z + latticePoint k) := fun k => by
    rw [conv_eq]
    exact integral_congr_ae (.of_forall fun z => by simp only; congr 2; abel)
  rw [per]
  simp only [h6]
  rw [h5.tsum_eq]
  exact integral_congr_ae (.of_forall fun z => by simp only [per, tsum_mul_left])

/-- The sum of the translates of `κ * f` depends only on the sum of the translates of `f`. -/
theorem per_conv_congr {f' : Plane → ℝ} (hκ : Integrable κ) (hf : Integrable f)
    (hf' : Integrable f') (h : per f =ᵐ[volume] per f') :
    per (conv κ f) =ᵐ[volume] per (conv κ f') := by
  filter_upwards [per_conv hκ hf, per_conv hκ hf'] with y h1 h2
  rw [h1, h2]
  exact integral_congr_ae
    (((volume.measurePreserving_sub_left y).quasiMeasurePreserving.ae h).mono fun z hz => by
      simp only [hz])

/-! ### The window -/

theorem hasSum_window {ω : Plane → ℝ} (hω : IsWindow ω) (y : Plane) :
    HasSum (fun k : Fin 2 → ℤ => ω (y + latticePoint k)) 1 := by
  have h1 : (Function.support fun k : Fin 2 → ℤ => ω (y - latticePoint k)).Finite := by
    by_contra h
    have := hω.sum y
    rw [finsum_of_infinite_support h] at this
    exact zero_ne_one this
  have h2 : HasSum (fun k : Fin 2 → ℤ => ω (y - latticePoint k)) 1 := by
    rw [← hω.sum y, finsum_eq_sum _ h1]
    exact hasSum_sum_of_ne_finset_zero fun k hk => by simpa using hk
  refine (Equiv.neg _).hasSum_iff.1 (hasSum_congr' h2 fun k => ?_)
  simp [latticePoint_neg, sub_eq_add_neg]

theorem per_window {ω p : Plane → ℝ} (hω : IsWindow ω)
    (hp : ∀ y (k : Fin 2 → ℤ), p (y + latticePoint k) = p y) (y : Plane) :
    per (fun x => ω x * p x) y = p y := by
  simp only [per, hp, tsum_mul_right, (hasSum_window hω y).tsum_eq, one_mul]

end PlanarDrift.FreeSum
