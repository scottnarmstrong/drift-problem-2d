module

public import PlanarDrift.Proofs.Model.Gauge.Conv
public import PlanarDrift.Proofs.Model.Gauge.Rep
public import PlanarDrift.Statements.Model.Gauge
public import PlanarDrift.Proofs.Model.Resolvent.Base
import PlanarDrift.Defs.FlowSpace
import PlanarDrift.Proofs.Bg.Basic.Gradient

/-! Proof of `Gauge.Density.Stmt` (`x.model.density`, §3.1, §6.1), from `Resolvent.Born` and
`Resolvent.Kernel`. By `density_eq` the density is `v + ∂₁w₁ + ∂₂w₂` with the convolutions `v` of
`r⁻² + mρ` and `wᵢ` of `ηρbᵢ` with the kernel of `(Λ-Δ)⁻¹`. This gives continuity, the space
`H¹_loc` and the equation. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace GaugeLemmas

open Spaces

theorem integral_add₃ {f g h : Plane → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) : ∫ x, (f x + g x + h x) = (∫ x, f x) + (∫ x, g x) + ∫ x, h x := by
  have h1 : Integrable fun x => f x + g x := hf.add hg
  rw [integral_add h1 hh, integral_add hf hg]

variable {η r : ℝ} {b : Plane → Plane}

/-- The mass term `r⁻² + mρ`. -/
private noncomputable def srcV (η : ℝ) (b : Plane → Plane) (r : ℝ) (z : Plane) : ℝ :=
  (r ^ 2)⁻¹ + 16 * η ^ 2 * density η b r z

/-- The components of the current `ηρb`. -/
@[expose] noncomputable def cur (η : ℝ) (b : Plane → Plane) (r : ℝ) (i : Fin 2) (z : Plane) : ℝ :=
  η * density η b r z * b z i

theorem measurable_cur (hρ : Measurable (density η b r)) (hb : Measurable b) (i : Fin 2) :
    Measurable (cur η b r i) :=
  (hρ.const_mul η).mul ((by fun_prop : Measurable fun v : Plane => v i).comp hb)

theorem abs_cur_le {C : ℝ} (hη : 0 ≤ η) (hC : ∀ y, density η b r y ≤ C) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (i : Fin 2) (z : Plane) : |cur η b r i z| ≤ η * C := by
  have h0 := density_nonneg η b r z
  rw [cur, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : |b z i| ≤ 1 := (PiLp.norm_apply_le (b z) i).trans (hb1 z)
  calc _ ≤ η * density η b r z * 1 := by gcongr
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hC z) hη

/-- The density is `v + ∂₁w₁ + ∂₂w₂`. -/
private theorem density_eq_conv (h : Resolvent.Born.Stmt) (hK : Resolvent.Kernel.Stmt)
    (hY : Bg.YukawaBasic.Stmt) (hC : Bg.YukawaConv.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) (y : Plane) :
    density η b r y = conv (baseMass η r) (srcV η b r) y +
      ∑ i, ∇ (conv (baseMass η r) (cur η b r i)) y i := by
  have hΛ : 0 < baseMass η r := baseMass_pos hr
  obtain ⟨C, hC0, hρ⟩ := exists_density_le hK (η * r)
  obtain ⟨hρm, hρC⟩ := hρ η r b hη hr le_rfl hb hb1
  have hint : Integrable fun w => ∇ (yukawa (baseMass η r)) (y - w) :=
    (hY _ hΛ).2.2.2.2.1.comp_sub_left y
  have hi (i : Fin 2) : Integrable fun w =>
      cur η b r i w • ∇ (yukawa (baseMass η r)) (y - w) :=
    hint.bdd_smul (η * C) (measurable_cur hρm hb i).aestronglyMeasurable
      (.of_forall fun w => abs_cur_le hη hρC hb1 i w)
  have e1 (i : Fin 2) : ∇ (conv (baseMass η r) (cur η b r i)) y i =
      ∫ w, cur η b r i w * ∇ (yukawa (baseMass η r)) (y - w) i := by
    rw [gradient_conv hC hΛ (measurable_cur hρm hb i).aestronglyMeasurable
      (.of_forall fun w => abs_cur_le hη hρC hb1 i w)]
    have := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm (hi i)
    exact this.symm
  have hi2 (i : Fin 2) : Integrable fun w =>
      cur η b r i w * ∇ (yukawa (baseMass η r)) (y - w) i :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integrable_comp (hi i)
  rw [density_eq h hK hY hη hr hb hb1, sub_eq_add_neg]
  congr 1
  · refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [srcV]
    rw [mul_comm, ← neg_sub, Kernels.yukawa_neg]
  · simp only [e1]
    rw [← integral_finsetSum _ fun i _ => hi2 i, ← integral_neg]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [gradKer, cur]
    rw [← neg_sub y w, Res.gradient_yukawa_neg, inner_neg_right, PiLp.inner_apply]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring

theorem isH1Loc_add {u v : Plane → ℝ} {p q : Plane → Plane} (h : IsH1Loc univ u p)
    (h' : IsH1Loc univ v q) : IsH1Loc univ (u + v) (p + q) :=
  fun z l hz => (h z l hz).add (h' z l hz)

/-- The equation of a weak gradient, tested with a gradient. -/
private theorem integral_inner_grad {u φ : Plane → ℝ} {p : Plane → Plane} (h : IsH1Loc univ u p)
    (hφ : IsTest univ φ) (hu : Continuous u) :
    ∫ x, ⟪p x, ∇ φ x⟫ = -∫ x, u x * lap2 φ x := by
  obtain ⟨R, -, hR⟩ := exists_subset_openSquare hφ.compact.isBounded
  set Q := openSquare (0 : Plane) R with hQ
  have hH : IsH1 Q u p := h 0 R (subset_univ _)
  have hφQ : IsTest Q φ := ⟨hφ.contDiff, hφ.compact, hR⟩
  have ht (i : Fin 2) : IsTest Q fun y => fderiv ℝ φ y (EuclideanSpace.single i 1) :=
    ⟨(isTest_deriv hφ i).contDiff, (isTest_deriv hφ i).compact,
      (tsupport_fderiv_apply_subset ℝ _).trans hR⟩
  have e0 (i : Fin 2) : ∫ x, u x * fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) =
      -∫ x in Q, p x i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [← hH.weakGrad _ (ht i) i]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [(ht i).fderiv_eq_zero_of_notMem hx]
    simp
  have i1 (i : Fin 2) : Integrable (fun x => p x i * fderiv ℝ φ x (EuclideanSpace.single i 1))
      (volume.restrict Q) :=
    (memLp_apply hH.gradMemLp i).integrable_mul (hφ.memLp_fderiv_apply _ 2 _)
  have e1 : ∫ x, ⟪p x, ∇ φ x⟫ =
      ∑ i : Fin 2, ∫ x in Q, p x i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) fun x hx => by
      rw [hφQ.gradient_eq_zero_of_notMem hx, inner_zero_right],
      ← integral_finsetSum _ fun i _ => i1 i]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [PiLp.inner_apply, gradient_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have i2 (i : Fin 2) : Integrable fun x => u x *
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) :=
    integrable_cont_mul_test hu (isTest_deriv (isTest_deriv hφ i) i)
  simp only [lap2, Finset.mul_sum]
  rw [e1, integral_finsetSum _ fun i _ => i2 i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [e0 i, neg_neg]

/-- The density is continuous, in `H¹_loc`, and it solves the adjoint equation. -/
theorem density_facts (h : Resolvent.Born.Stmt) (hK : Resolvent.Kernel.Stmt)
    (hY : Bg.YukawaBasic.Stmt) (hC : Bg.YukawaConv.Stmt) (hη : 0 ≤ η) (hr : 0 < r)
    (hb : Measurable b) (hb1 : ∀ x, ‖b x‖ ≤ 1) :
    Continuous (density η b r) ∧ ∃ p, IsH1Loc univ (density η b r) p ∧
      IsWeakAdjointSol univ η b (r ^ 2)⁻¹ (fun _ => (r ^ 2)⁻¹) (density η b r) p := by
  have hΛ : 0 < baseMass η r := baseMass_pos hr
  obtain ⟨C, hC0, hρ⟩ := exists_density_le hK (η * r)
  obtain ⟨hρm, hρC⟩ := hρ η r b hη hr le_rfl hb hb1
  have mv : AEStronglyMeasurable (srcV η b r) volume :=
    ((hρm.const_mul _).const_add _).aestronglyMeasurable
  have bv : ∀ᵐ x, |srcV η b r x| ≤ (r ^ 2)⁻¹ + 16 * η ^ 2 * C := .of_forall fun z => by
    have := density_nonneg η b r z
    rw [srcV, abs_of_nonneg (by positivity)]
    have := hρC z
    gcongr
  have mw (i : Fin 2) := (measurable_cur hρm hb i).aestronglyMeasurable (μ := volume)
  have bw (i : Fin 2) : ∀ᵐ x, |cur η b r i x| ≤ η * C :=
    .of_forall fun w => abs_cur_le hη hρC hb1 i w
  set v := conv (baseMass η r) (srcV η b r) with hv
  set w := fun i => conv (baseMass η r) (cur η b r i) with hw
  have cv : ContDiff ℝ 1 v := contDiff_conv hC hΛ mv bv
  have cw (i : Fin 2) : ContDiff ℝ 1 (w i) := contDiff_conv hC hΛ (mw i) (bw i)
  have cwi (i j : Fin 2) : Continuous fun x => ∇ (w i) x j :=
    (by fun_prop : Continuous fun v : Plane => v j).comp (Basic.continuous_gradient (cw i))
  have e : density η b r = v + (fun x => ∇ (w 0) x 0) + fun x => ∇ (w 1) x 1 := by
    funext y
    rw [density_eq_conv h hK hY hC hη hr hb hb1, Fin.sum_univ_two, ← add_assoc]
    rfl
  have hcont : Continuous (density η b r) := by
    rw [e]
    exact (cv.continuous.add (cwi 0 0)).add (cwi 1 1)
  obtain ⟨p0, hp0⟩ := exists_isH1Loc_conv hC hΛ (mw 0) (bw 0) 0
  obtain ⟨p1, hp1⟩ := exists_isH1Loc_conv hC hΛ (mw 1) (bw 1) 1
  have hloc : IsH1Loc univ (density η b r) (∇ v + p0 + p1) := by
    rw [e]
    exact isH1Loc_add (isH1Loc_add (fun z l _ => LocalSpace.isH1_of_contDiff cv z l) hp0) hp1
  refine ⟨hcont, _, hloc, fun φ hφ => ?_⟩
  set p := ∇ v + p0 + p1 with hp
  have hl : IsTest univ (lap2 φ) := by
    have h2 := (isTest_deriv (isTest_deriv hφ 0) 0).add (isTest_deriv (isTest_deriv hφ 1) 1)
    have e : lap2 φ = _ := funext fun x => Fin.sum_univ_two _
    rw [e]
    exact h2
  have k0 := integral_inner_grad hloc hφ hcont
  have k1 : ∫ x, density η b r x * lap2 φ x = (∫ x, v x * lap2 φ x) +
      (∫ x, ∇ (w 0) x 0 * lap2 φ x) + ∫ x, ∇ (w 1) x 1 * lap2 φ x := by
    have i0 := integrable_cont_mul_test cv.continuous hl
    have i1 := integrable_cont_mul_test (cwi 0 0) hl
    have i2 := integrable_cont_mul_test (cwi 1 1) hl
    rw [← integral_add₃ i0 i1 i2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [e, Pi.add_apply]
    ring
  have k2 : ∫ x, density η b r x * φ x = (∫ x, v x * φ x) +
      (∫ x, ∇ (w 0) x 0 * φ x) + ∫ x, ∇ (w 1) x 1 * φ x := by
    have i0 := integrable_cont_mul_test cv.continuous hφ
    have i1 := integrable_cont_mul_test (cwi 0 0) hφ
    have i2 := integrable_cont_mul_test (cwi 1 1) hφ
    rw [← integral_add₃ i0 i1 i2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [e, Pi.add_apply]
    ring
  have k3 := conv_weak hC hΛ mv bv hφ
  have k4 := integral_inner_grad (fun z l _ => LocalSpace.isH1_of_contDiff cv z l) hφ cv.continuous
  have k5 := conv_deriv_weak hC hΛ (mw 0) (bw 0) 0 hφ
  have k6 := conv_deriv_weak hC hΛ (mw 1) (bw 1) 1 hφ
  have iφ : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφ.compact
  have iρ : Integrable fun x => density η b r x * φ x := integrable_cont_mul_test hcont hφ
  have k7 : ∫ x, srcV η b r x * φ x = (r ^ 2)⁻¹ * (∫ x, φ x) +
      16 * η ^ 2 * ∫ x, density η b r x * φ x := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (iφ.const_mul _) (iρ.const_mul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [srcV]
    ring
  have ic (i : Fin 2) := integrable_mul_test (mw i) (bw i) (isTest_deriv hφ i)
  have k8 : ∫ x, ⟪(η * density η b r x) • b x, ∇ φ x⟫ =
      (∫ x, cur η b r 0 x * fderiv ℝ φ x (EuclideanSpace.single 0 1)) +
        ∫ x, cur η b r 1 x * fderiv ℝ φ x (EuclideanSpace.single 1 1) := by
    rw [← integral_add (ic 0) (ic 1)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [PiLp.inner_apply, gradient_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, cur, PiLp.smul_apply, smul_eq_mul]
    ring
  have ip : Integrable fun x => ⟪p x, ∇ φ x⟫ := by
    obtain ⟨R, -, hR⟩ := exists_subset_openSquare hφ.compact.isBounded
    have hφQ : IsTest (openSquare 0 R) φ := ⟨hφ.contDiff, hφ.compact, hR⟩
    have h1 := (hloc 0 R (subset_univ _)).gradMemLp
    have h2 : Integrable (fun x => ⟪p x, ∇ φ x⟫) (volume.restrict (openSquare 0 R)) := by
      have h3 (i : Fin 2) := (memLp_apply h1 i).integrable_mul
        (memLp_apply (hφ.memLp_gradient 2 (volume.restrict (openSquare 0 R))) i)
      refine ((h3 0).add (h3 1)).congr (.of_forall fun x => ?_)
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        Pi.add_apply, Pi.mul_apply, mul_comm]
    refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h2
    by_contra hxQ
    exact hx (by simp only [hφQ.gradient_eq_zero_of_notMem hxQ, inner_zero_right])
  have ib : Integrable fun x => ⟪(η * density η b r x) • b x, ∇ φ x⟫ := by
    refine ((ic 0).add (ic 1)).congr (.of_forall fun x => ?_)
    simp only [PiLp.inner_apply, gradient_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, cur, PiLp.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  have k9 : ∫ x, (⟪p x + (η * density η b r x) • b x, ∇ φ x⟫ +
      (r ^ 2)⁻¹ * density η b r x * φ x) = (∫ x, ⟪p x, ∇ φ x⟫) +
        (∫ x, ⟪(η * density η b r x) • b x, ∇ φ x⟫) +
          (r ^ 2)⁻¹ * ∫ x, density η b r x * φ x := by
    rw [← integral_const_mul, ← integral_add₃ ip ib (iρ.const_mul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_add_left]
    ring
  rw [Measure.restrict_univ, k9, integral_const_mul, k8, k0, k1]
  rw [k3, k7] at k4
  have hM : baseMass η r = (r ^ 2)⁻¹ + 16 * η ^ 2 := rfl
  have k10 := congrArg (baseMass η r * ·) k2
  simp only [mul_add] at k10
  have k11 : baseMass η r * ∫ x, density η b r x * φ x = (r ^ 2)⁻¹ *
      (∫ x, density η b r x * φ x) + 16 * η ^ 2 * ∫ x, density η b r x * φ x := by
    rw [hM]; ring
  linarith

end GaugeLemmas

open GaugeLemmas in
theorem Gauge.Density.proof_of (h : Resolvent.Born.Stmt) (hK : Resolvent.Kernel.Stmt) :
    Gauge.Density.Stmt := by
  have hY := Bg.YukawaBasic.proof
  have hC := Bg.YukawaConv.proof
  intro A
  obtain ⟨C, hC0, hρ⟩ := exists_density_le hK A
  refine ⟨max C (3 * (1 + 16 * A ^ 2)), ?_, fun η r b hη hr hA hb hb1 => ?_⟩
  · exact le_max_of_le_right (by nlinarith [sq_nonneg A])
  · obtain ⟨h1, h2⟩ := density_facts h hK hY hC hη hr hb hb1
    refine ⟨h1, fun y => ⟨?_, ((hρ η r b hη hr hA hb hb1).2 y).trans (le_max_left _ _)⟩, h2⟩
    refine le_trans ?_ (le_density h hK hY hη hr hb hb1 y)
    refine inv_anti₀ (by positivity) (le_max_of_le_right ?_)
    have : 0 ≤ η * r := by positivity
    gcongr

end PlanarDrift
