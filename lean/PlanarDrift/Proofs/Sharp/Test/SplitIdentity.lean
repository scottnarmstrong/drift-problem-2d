module

public import PlanarDrift.Statements.Sharp.TestSplit
public import PlanarDrift.Proofs.Bg.Dirichlet.Basic
public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Elliptic.CoeffMono
public import PlanarDrift.Proofs.Elliptic.Interior.Tools
import PlanarDrift.Proofs.Bg.Hoelder.Square
import PlanarDrift.Proofs.Excess.FluxDefect.Basic

/-! `Sharp.Test.Split` ((13.3), §13.1), first part: the equation of `u` is tested with
`φ`, and the left side becomes one integral over `V`, which is linear in the test function,
§13.1. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.Split

/-- The hypotheses of `Sharp.Test.Split` for one realization. -/
structure Setting (V : Set Plane) (L₀ L σ d : ℝ) (ρ k : Plane → ℝ) (e : Plane → Plane)
    (u w : Plane → ℝ) (p q : Plane → Plane) : Prop where
  isOpen : IsOpen V
  pos : 0 < L₀
  subset : V ⊆ openSquare 0 L₀
  side : L ∈ Icc L₀ (3 * L₀)
  isCoeff : IsCoeff (openSquare 0 L) ρ k
  σ_mem : σ ∈ Icc (1 / 2 : ℝ) 2
  d_mem : d ∈ Icc (0 : ℝ) 1
  cont : ContinuousOn e (openSquare 0 L)
  excess_le : excess 0 L ρ k σ ≤ ENNReal.ofReal d
  holder : holderNorm (1 / 8) 0 L e ≤ ENNReal.ofReal d
  isH1 : IsH1 V u p
  sol : IsWeakSol V ρ k 0 (fun x => -⟪e x, p x⟫) p
  close : eLpNorm (fun x => u x - x 0) 2 (volume.restrict V) ≤ ENNReal.ofReal d
  isH1' : IsH1 (openSquare 0 L) w q
  sol' : IsWeakSol (openSquare 0 L) ρ k 0 0 q
  isH10 : IsH10 (openSquare 0 L) (fun x => w x - x 0) (fun x => q x - unitX)

/-- The difference which (13.3) estimates. -/
@[expose] noncomputable def defectOf (V : Set Plane) (L σ : ℝ) (ρ k : Plane → ℝ)
    (e : Plane → Plane) (u : Plane → ℝ) (q : Plane → Plane) (φ : Plane → ℝ) : ℝ :=
  σ * (∫ x in V, (u x - x 0) * Δ φ x) - (∫ x, φ x * ⟪e x, unitX⟫) -
    ∫ x in openSquare 0 L, ⟪∇ φ x, flux ρ k q x - σ • q x⟫

/-- The same as one integrand over `V`. -/
@[expose] noncomputable def term (σ : ℝ) (ρ k : Plane → ℝ) (e p q : Plane → Plane)
    (φ : Plane → ℝ) (x : Plane) : ℝ :=
  ⟪p x - unitX, φ x • e x⟫ + ⟪flux ρ k p x - flux ρ k q x - σ • (p x - q x), ∇ φ x⟫

variable {V : Set Plane} {L₀ L σ d : ℝ} {ρ k : Plane → ℝ} {e : Plane → Plane}
  {u w : Plane → ℝ} {p q : Plane → Plane}

/-- The function `x₁` in a bounded open set. -/
lemma isH1_coord (hV : IsOpen V) (h : V ⊆ openSquare 0 L₀) :
    IsH1 V (fun x => x 0) fun _ => unitX := by
  have := (FluxDefect.isH1_affine 0 L₀ unitX).mono hV h
  simpa [unitX, EuclideanSpace.inner_single_left] using this

lemma laplacian_eq_partial {φ : Plane → ℝ} (hφ : IsTest V φ) (x : Plane) :
    Δ φ x = fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 1 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.contDiff.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero) x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 2) ℝ), ← Fin.sum_univ_two fun i : Fin 2 =>
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply,
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp

lemma memLp_laplacian {φ : Plane → ℝ} (hφ : IsTest V φ) : MemLp (Δ φ) 2 volume := by
  rw [show Δ φ = _ from funext (laplacian_eq_partial hφ)]
  exact ((hφ.fderiv_apply (EuclideanSpace.single 0 1)).memLp_fderiv_apply _ 2 _).add
    ((hφ.fderiv_apply (EuclideanSpace.single 1 1)).memLp_fderiv_apply _ 2 _)

/-- Integration by parts, §13.1. -/
lemma integral_mul_laplacian {v : Plane → ℝ} {r : Plane → Plane} (hv : IsH1 V v r)
    {φ : Plane → ℝ} (hφ : IsTest V φ) :
    ∫ x in V, v x * Δ φ x = -∫ x in V, ⟪r x, ∇ φ x⟫ := by
  have hj : ∀ i : Fin 2, Integrable (fun x => v x *
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1))
      (volume.restrict V) := fun i =>
    hv.memLp.integrable_mul ((hφ.fderiv_apply (EuclideanSpace.single i 1)).memLp_fderiv_apply _ 2 _)
  have hi : ∀ i : Fin 2, Integrable
      (fun x => r x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict V) := fun i =>
    (Spaces.memLp_apply hv.gradMemLp i).integrable_mul (hφ.memLp_fderiv_apply _ 2 _)
  have e1 : ∀ x, ⟪r x, ∇ φ x⟫ = r x 0 * fderiv ℝ φ x (EuclideanSpace.single 0 1) +
      r x 1 * fderiv ℝ φ x (EuclideanSpace.single 1 1) := fun x => by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Spaces.gradient_apply, mul_comm]
  simp only [laplacian_eq_partial hφ, e1, mul_add]
  rw [integral_add (hj 0) (hj 1), integral_add (hi 0) (hi 1),
    hv.weakGrad _ (hφ.fderiv_apply (EuclideanSpace.single 0 1)) 0,
    hv.weakGrad _ (hφ.fderiv_apply (EuclideanSpace.single 1 1)) 1]
  ring

lemma integral_unitX {φ : Plane → ℝ} (hφ : IsTest V φ) : ∫ x in V, ⟪unitX, ∇ φ x⟫ = 0 := by
  have h1 : ∀ x, ⟪unitX, ∇ φ x⟫ = fderiv ℝ φ x unitX := fun x => by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [hφ.gradient_eq_zero_of_notMem hx, inner_zero_right]]
  simp only [h1]
  exact hφ.integral_fderiv_apply _

/-- Integrals of functions which vanish outside the intersection of two sets. -/
lemma setIntegral_congr_of_zero {W W' : Set Plane} {f : Plane → ℝ} (h : ∀ x ∉ W, f x = 0)
    (h' : ∀ x ∉ W', f x = 0) : ∫ x in W, f x = ∫ x in W', f x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h,
    setIntegral_eq_integral_of_forall_compl_eq_zero h']

namespace Setting

variable (h : Setting V L₀ L σ d ρ k e u w p q)
include h

lemma side_pos : 0 < L := h.pos.trans_le h.side.1

lemma subset' : V ⊆ openSquare 0 L := h.subset.trans (Hoelder.openSquare_mono 0 h.side.1)

lemma norm_le {x : Plane} (hx : x ∈ openSquare 0 L) : ‖e x‖ ≤ d :=
  (Norms.holderNorm_bounds h.side_pos h.d_mem.1 h.holder).1 x hx

lemma memLp_smul {φ : Plane → ℝ} (hφ : MemLp φ 2 (volume.restrict (openSquare 0 L))) :
    MemLp (fun x => φ x • e x) 2 (volume.restrict (openSquare 0 L)) := by
  have hm := (Spaces.isOpen_openSquare 0 L).measurableSet
  refine hφ.of_le_mul (c := d) (hφ.aestronglyMeasurable.smul (h.cont.aestronglyMeasurable hm)) ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.norm_le hx) (norm_nonneg _)

lemma memLp_defect : MemLp (fun x => flux ρ k q x - σ • q x) 2
    (volume.restrict (openSquare 0 L)) :=
  (h.isCoeff.memLp_flux h.isH1'.gradMemLp).sub (h.isH1'.gradMemLp.const_smul σ)

lemma restrict {F : Plane → Plane} (hF : MemLp F 2 (volume.restrict (openSquare 0 L))) :
    MemLp F 2 (volume.restrict V) := hF.mono_measure (Measure.restrict_mono_set volume h.subset')

lemma memLp_diff : MemLp (fun x => flux ρ k p x - flux ρ k q x - σ • (p x - q x)) 2
    (volume.restrict V) :=
  (((h.isCoeff.mono h.subset').memLp_flux h.isH1.gradMemLp).sub
    (h.restrict (h.isCoeff.memLp_flux h.isH1'.gradMemLp))).sub
      ((h.isH1.gradMemLp.sub (h.restrict h.isH1'.gradMemLp)).const_smul σ)

lemma isFinite : IsFiniteMeasure (volume.restrict V) :=
  isFiniteMeasure_restrict.2 ((Spaces.isBounded_openSquare 0 L₀).subset h.subset).measure_lt_top.ne

lemma memLp_sub_unitX : MemLp (fun x => p x - unitX) 2 (volume.restrict V) := by
  have := h.isFinite
  exact h.isH1.gradMemLp.sub (memLp_const _)

lemma integrable_term {φ : Plane → ℝ} (hφ : IsTest V φ) :
    Integrable (term σ ρ k e p q φ) (volume.restrict V) :=
  (DirichletAux.integrable_inner h.memLp_sub_unitX (h.restrict (h.memLp_smul (hφ.memLp 2 _)))).add
    (DirichletAux.integrable_inner h.memLp_diff (hφ.memLp_gradient 2 _))

/-- §13.1: the equation tested with `φ`. -/
theorem defectOf_eq {φ : Plane → ℝ} (hφ : IsTest V φ) :
    defectOf V L σ ρ k e u q φ = ∫ x in V, term σ ρ k e p q φ x := by
  have := h.isFinite
  have hsm := h.restrict (h.memLp_smul (hφ.memLp 2 _))
  have hg : MemLp (∇ φ) 2 (volume.restrict V) := hφ.memLp_gradient 2 _
  have hfl := (h.isCoeff.mono h.subset').memLp_flux h.isH1.gradMemLp
  have a1 : ∫ x in V, (u x - x 0) * Δ φ x = -∫ x in V, ⟪p x, ∇ φ x⟫ := by
    have h1 := integral_mul_laplacian (h.isH1.sub (isH1_coord h.isOpen h.subset)) hφ
    simp only [Pi.sub_apply, inner_sub_left] at h1
    rw [h1, integral_sub (DirichletAux.integrable_inner h.isH1.gradMemLp hg)
      (DirichletAux.integrable_inner (memLp_const _) hg), integral_unitX hφ, sub_zero]
  have a2 : ∫ x in V, ⟪flux ρ k p x, ∇ φ x⟫ = -∫ x in V, ⟪p x, φ x • e x⟫ := by
    rw [h.sol φ hφ, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.zero_apply, inner_zero_left, sub_zero, real_inner_smul_right,
      real_inner_comm (e x)]
    ring
  have a3 : ∫ x, φ x * ⟪e x, unitX⟫ = ∫ x in V, ⟪unitX, φ x • e x⟫ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ.eq_zero_of_notMem hx, zero_smul, inner_zero_right]]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [real_inner_smul_right, real_inner_comm (e x)]
  have a4 : ∫ x in openSquare 0 L, ⟪∇ φ x, flux ρ k q x - σ • q x⟫ =
      ∫ x in V, ⟪flux ρ k q x - σ • q x, ∇ φ x⟫ := by
    refine (integral_congr_ae (.of_forall fun x => real_inner_comm _ _)).trans ?_
    exact setIntegral_congr_of_zero
      (fun x hx => by
        rw [hφ.gradient_eq_zero_of_notMem fun hx' => hx (h.subset' hx'), inner_zero_right])
      fun x hx => by rw [hφ.gradient_eq_zero_of_notMem hx, inner_zero_right]
  have i1 := DirichletAux.integrable_inner h.isH1.gradMemLp hsm
  have i2 := DirichletAux.integrable_inner (memLp_const unitX) hsm
  have i3 := DirichletAux.integrable_inner hfl hg
  have i4 := DirichletAux.integrable_inner h.isH1.gradMemLp hg
  have i5 := DirichletAux.integrable_inner (h.restrict h.memLp_defect) hg
  have e1 : ∀ x, term σ ρ k e p q φ x = ⟪p x, φ x • e x⟫ - ⟪unitX, φ x • e x⟫ +
      (⟪flux ρ k p x, ∇ φ x⟫ - σ * ⟪p x, ∇ φ x⟫ - ⟪flux ρ k q x - σ • q x, ∇ φ x⟫) := fun x => by
    simp only [term, inner_sub_left, real_inner_smul_left]
    ring
  have i6 : Integrable (fun x => ⟪p x, φ x • e x⟫ - ⟪unitX, φ x • e x⟫) (volume.restrict V) :=
    i1.sub i2
  have i7 : Integrable (fun x => ⟪flux ρ k p x, ∇ φ x⟫ - σ * ⟪p x, ∇ φ x⟫)
    (volume.restrict V) := i3.sub (i4.const_mul σ)
  have i8 : Integrable (fun x => ⟪flux ρ k p x, ∇ φ x⟫ - σ * ⟪p x, ∇ φ x⟫ -
    ⟪flux ρ k q x - σ • q x, ∇ φ x⟫) (volume.restrict V) := i7.sub i5
  simp only [e1]
  rw [integral_add i6 i8, integral_sub i1 i2, integral_sub i7 i5,
    integral_sub i3 (i4.const_mul σ),
    integral_const_mul, a2, defectOf, a1, a3, a4]
  ring

/-- The integral is additive in the test function. -/
theorem integral_term_sum {ι : Type*} (s : Finset ι) {φ : Plane → ℝ} {ψ : ι → Plane → ℝ}
    (hψ : ∀ i, IsTest V (ψ i)) (hs : ∀ x, φ x = ∑ i ∈ s, ψ i x) :
    ∫ x in V, term σ ρ k e p q φ x = ∑ i ∈ s, ∫ x in V, term σ ρ k e p q (ψ i) x := by
  rw [← integral_finsetSum _ fun i _ => h.integrable_term (hψ i)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hg : ∇ φ x = ∑ i ∈ s, ∇ (ψ i) x := by
    rw [show φ = fun x => ∑ i ∈ s, ψ i x from funext hs, gradient,
      fderiv_fun_sum fun i _ => (hψ i).differentiable x, map_sum]
    rfl
  simp only [term, hg, hs x, Finset.sum_smul, inner_sum, Finset.sum_add_distrib]

end Setting

end PlanarDrift.Split
