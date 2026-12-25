module

public import PlanarDrift.Defs.Coarse
public import PlanarDrift.Proofs.Bg.Spaces.Facts
import PlanarDrift.Proofs.Bg.Elementary.Cutoff
import PlanarDrift.Proofs.Bg.SquareH2.Main
import PlanarDrift.Defs.FlowSpace
import PlanarDrift.Proofs.Bg.Basic.Gradient
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The derivatives of a solution `w ∈ C¹` of `-Δw = f`, with `f` bounded, are in `H¹_loc` (used at
§6.1 for the density and the stream function). In a square `Q` apply `Bg.SquareH2` to `χw`, for a
cutoff `χ`; the gradients in the different squares fit together, since they are unique. -/

public section

open MeasureTheory Set Filter
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift.GaugeLemmas

open Spaces

/-- Every bounded set is in one of the squares `openSquare 0 (n+1)`. -/
theorem exists_nat_square {K : Set Plane} (hK : Bornology.IsBounded K) :
    ∃ n : ℕ, K ⊆ openSquare 0 (n + 1) := by
  obtain ⟨R, hR⟩ := exists_subset_openSquare hK
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact ⟨n, hR.2.trans (Hoelder.openSquare_mono 0 (by linarith))⟩

/-- A function in `H¹` of every square `openSquare 0 (n+1)` is in `H¹_loc`. -/
theorem exists_isH1Loc_of_squares {u : Plane → ℝ}
    (h : ∀ n : ℕ, ∃ p, IsH1 (openSquare 0 (n + 1)) u p) : ∃ p, IsH1Loc univ u p := by
  classical
  choose P hP using h
  have hex (x : Plane) : ∃ n : ℕ, x ∈ openSquare 0 ((n : ℝ) + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_square (K := {x}) Bornology.isBounded_singleton
    exact ⟨n, hn rfl⟩
  have hae : ∀ᵐ x : Plane, ∀ n m : ℕ, x ∈ openSquare 0 ((n : ℝ) + 1) →
      x ∈ openSquare 0 ((m : ℝ) + 1) → P n x = P m x := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    have hV : IsOpen (openSquare 0 ((n : ℝ) + 1) ∩ openSquare 0 ((m : ℝ) + 1)) :=
      (isOpen_openSquare _ _).inter (isOpen_openSquare _ _)
    have h1 := IsH1.grad_unique hV ((hP n).mono hV inter_subset_left)
      ((hP m).mono hV inter_subset_right)
    filter_upwards [(ae_restrict_iff' hV.measurableSet).1 h1] with x hx h2 h3
    exact hx ⟨h2, h3⟩
  refine ⟨fun x => P (Nat.find (hex x)) x, fun z l _ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_square (isBounded_openSquare z l)
  refine ((hP n).mono (isOpen_openSquare z l) hn).congr_ae .rfl ?_
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (isOpen_openSquare z l).measurableSet]
    with x hx hxQ
  exact hx _ _ (hn hxQ) (Nat.find_spec (hex x))

/-- `∑ᵢ ∂ᵢ∂ᵢ χ`. -/
@[expose] noncomputable def lap2 (χ : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ χ y (EuclideanSpace.single i 1)) x
    (EuclideanSpace.single i 1)

theorem isTest_deriv {χ : Plane → ℝ} (hχ : IsTest univ χ) (i : Fin 2) :
    IsTest univ fun y => fderiv ℝ χ y (EuclideanSpace.single i 1) where
  contDiff := (hχ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
  compact := hχ.compact.fderiv_apply ℝ _
  support := subset_univ _

/-- Integration by parts: `∫ ∇h·∇χ = -∫ h Δχ`. -/
theorem integral_grad_grad {h χ : Plane → ℝ} (hh : ContDiff ℝ 1 h)
    (hc : HasCompactSupport h) (hχ : IsTest univ χ) :
    ∫ x, ⟪∇ h x, ∇ χ x⟫ = -∫ x, h x * lap2 χ x := by
  have cg (i : Fin 2) : Continuous fun x => fderiv ℝ h x (EuclideanSpace.single i 1) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ct (i : Fin 2) := isTest_deriv hχ i
  have i1 (i : Fin 2) : Integrable fun x => fderiv ℝ h x (EuclideanSpace.single i 1) *
      fderiv ℝ χ x (EuclideanSpace.single i 1) :=
    ((cg i).mul (ct i).continuous).integrable_of_hasCompactSupport (ct i).compact.mul_left
  have i2 (i : Fin 2) : Integrable fun x => h x *
      fderiv ℝ (fun y => fderiv ℝ χ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) :=
    (hh.continuous.mul ((ct i).continuous_fderiv_apply _)).integrable_of_hasCompactSupport
      hc.mul_right
  have i3 (i : Fin 2) : Integrable fun x => h x * fderiv ℝ χ x (EuclideanSpace.single i 1) :=
    (hh.continuous.mul (ct i).continuous).integrable_of_hasCompactSupport hc.mul_right
  have e1 (x : Plane) : ⟪∇ h x, ∇ χ x⟫ = ∑ i : Fin 2, fderiv ℝ h x (EuclideanSpace.single i 1) *
      fderiv ℝ χ x (EuclideanSpace.single i 1) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gradient_apply, gradient_apply]
    simp [mul_comm]
  simp only [e1, lap2, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 i) (i2 i) (i3 i)
    (fun x _ => hh.differentiable one_ne_zero x) (fun x _ => (ct i).differentiable x), neg_neg]

private theorem weak_cutoff {w f : Plane → ℝ} (hw : ContDiff ℝ 1 w) (hf : LocallyIntegrable f)
    (hweak : ∀ φ, IsTest univ φ → ∫ x, ⟪∇ w x, ∇ φ x⟫ = ∫ x, f x * φ x) {χ φ : Plane → ℝ}
    (hχ : IsTest univ χ) (hφ : IsTest univ φ) :
    ∫ x, ⟪χ x • ∇ w x + w x • ∇ χ x, ∇ φ x⟫ =
      ∫ x, (χ x * f x - 2 * ⟪∇ w x, ∇ χ x⟫ - w x * lap2 χ x) * φ x := by
  have dw := hw.differentiable one_ne_zero
  have cw := Basic.continuous_gradient hw
  have cχ := hχ.continuous_gradient
  have cφ := hφ.continuous_gradient
  have cl : Continuous (lap2 χ) := continuous_finsetSum _ fun i _ =>
    (isTest_deriv hχ i).continuous_fderiv_apply _
  have t1 := hφ.smooth_mul hχ.contDiff
  have e1 := hweak _ t1
  have hwφ : ContDiff ℝ 1 fun x => w x * φ x :=
    hw.mul (hφ.contDiff.of_le (by exact_mod_cast le_top))
  have e2 := integral_grad_grad hwφ hφ.compact.mul_left hχ
  have s0 : HasCompactSupport (∇ φ) := hφ.hasCompactSupport_gradient
  have i1 : Integrable fun x => χ x * ⟪∇ w x, ∇ φ x⟫ :=
    (hχ.continuous.mul (cw.inner cφ)).integrable_of_hasCompactSupport hχ.compact.mul_right
  have i2 : Integrable fun x => φ x * ⟪∇ w x, ∇ χ x⟫ :=
    (hφ.continuous.mul (cw.inner cχ)).integrable_of_hasCompactSupport hφ.compact.mul_right
  have i3 : Integrable fun x => w x * φ x * lap2 χ x :=
    ((hw.continuous.mul hφ.continuous).mul cl).integrable_of_hasCompactSupport
      hφ.compact.mul_left.mul_right
  have i4 : Integrable fun x => f x * (χ x * φ x) := by
    have := hf.integrable_smul_left_of_hasCompactSupport (hχ.continuous.mul hφ.continuous)
      hφ.compact.mul_left
    exact this.congr (.of_forall fun x => by simp [mul_comm])
  have i6 : Integrable fun x => w x * ⟪∇ χ x, ∇ φ x⟫ := by
    refine (hw.continuous.mul (cχ.inner cφ)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hχ.hasCompactSupport_gradient.mono' fun x hx => ?_))
    refine subset_tsupport _ fun h0 => hx ?_
    simp [h0]
  have g1 (x : Plane) : ⟪∇ w x, ∇ (fun y => χ y * φ y) x⟫ =
      χ x * ⟪∇ w x, ∇ φ x⟫ + φ x * ⟪∇ w x, ∇ χ x⟫ := by
    rw [gradient_mul (hχ.differentiable x) (hφ.differentiable x), inner_add_right,
      inner_smul_right, inner_smul_right]
  have g2 (x : Plane) : ⟪∇ (fun y => w y * φ y) x, ∇ χ x⟫ =
      w x * ⟪∇ χ x, ∇ φ x⟫ + φ x * ⟪∇ w x, ∇ χ x⟫ := by
    rw [gradient_mul (dw x) (hφ.differentiable x), inner_add_left, inner_smul_left,
      inner_smul_left, real_inner_comm]
    rfl
  simp only [g1] at e1
  simp only [g2] at e2
  rw [integral_add i1 i2] at e1
  rw [integral_add i6 i2] at e2
  have g3 (x : Plane) : ⟪χ x • ∇ w x + w x • ∇ χ x, ∇ φ x⟫ =
      χ x * ⟪∇ w x, ∇ φ x⟫ + w x * ⟪∇ χ x, ∇ φ x⟫ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    rfl
  have g4 (x : Plane) : (χ x * f x - 2 * ⟪∇ w x, ∇ χ x⟫ - w x * lap2 χ x) * φ x =
      f x * (χ x * φ x) - 2 * (φ x * ⟪∇ w x, ∇ χ x⟫) - w x * φ x * lap2 χ x := by ring
  simp only [g3, g4]
  have i7 : Integrable fun x => f x * (χ x * φ x) - 2 * (φ x * ⟪∇ w x, ∇ χ x⟫) :=
    i4.sub (i2.const_mul 2)
  rw [integral_add i1 i6, integral_sub i7 i3,
    integral_sub i4 (i2.const_mul 2), integral_const_mul]
  linarith

/-- The derivatives of a solution of `-Δw = f` of class `C¹`, `f` bounded, are in `H¹_loc`. -/
theorem exists_isH1Loc_deriv {w f : Plane → ℝ} {B : ℝ} (hw : ContDiff ℝ 1 w)
    (hf : AEStronglyMeasurable f volume) (hB : ∀ᵐ x, |f x| ≤ B)
    (hweak : ∀ φ, IsTest univ φ → ∫ x, ⟪∇ w x, ∇ φ x⟫ = ∫ x, f x * φ x) (i : Fin 2) :
    ∃ p, IsH1Loc univ (fun x => ∇ w x i) p := by
  refine exists_isH1Loc_of_squares fun n => ?_
  obtain ⟨C, hC⟩ := Bg.Cutoff.proof
  obtain ⟨χ, hχ, -, hχ1, -⟩ := hC 0 (n + 1) (n + 2) (by positivity) (by linarith)
  set Q := openSquare (0 : Plane) ((n : ℝ) + 2) with hQ
  have hQo : IsOpen Q := isOpen_openSquare _ _
  have := isFiniteMeasure_openSquare (0 : Plane) ((n : ℝ) + 2)
  have hχu : IsTest univ χ := hχ.mono (subset_univ _)
  have hloc : LocallyIntegrable f :=
    (memLp_top_of_bound hf B hB).locallyIntegrable le_top
  have hH10 := Bg.H1Cutoff.proof Q hQo w (∇ w) χ (LocalSpace.isH1_of_contDiff hw 0 _) hχ
  have cl : Continuous (lap2 χ) := continuous_finsetSum _ fun i _ =>
    (isTest_deriv hχu i).continuous_fderiv_apply _
  have hK : IsCompact (closure Q) := (isBounded_openSquare _ _).isCompact_closure
  have hF : MemLp (fun x => χ x * f x - 2 * ⟪∇ w x, ∇ χ x⟫ - w x * lap2 χ x) 2
      (volume.restrict Q) := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hχu.continuous.continuousOn
    obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn
      (((Basic.continuous_gradient hw).inner hχu.continuous_gradient).const_smul (2 : ℝ)
        |>.add (hw.continuous.mul cl)).continuousOn
    refine MemLp.of_bound ?_ (M * B + N) ?_
    · exact (((hχu.continuous.aestronglyMeasurable.mul hf).sub
        (((Basic.continuous_gradient hw).inner hχu.continuous_gradient).const_smul
          (2 : ℝ)).aestronglyMeasurable).sub
        (hw.continuous.mul cl).aestronglyMeasurable).restrict
    · filter_upwards [ae_restrict_of_ae hB, ae_restrict_mem hQo.measurableSet] with x h1 h2
      have h3 := hM x (subset_closure h2)
      have h4 := hN x (subset_closure h2)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h4
      rw [sub_sub]
      refine (norm_sub_le _ _).trans (add_le_add ?_ h4)
      rw [norm_mul]
      exact mul_le_mul h3 h1 (norm_nonneg _) ((norm_nonneg _).trans h3)
  obtain ⟨C', hC'⟩ := Bg.SquareH2.proof
  obtain ⟨H, hH, -⟩ := hC' 0 ((n : ℝ) + 2) (by positivity) _ _ _ hF hH10 fun φ hφ => by
    have hφu : IsTest univ φ := hφ.mono (subset_univ _)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφ.gradient_eq_zero_of_notMem hx, inner_zero_right],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hφ.eq_zero_of_notMem hx, mul_zero]]
    exact weak_cutoff hw hloc hweak hχu hφu
  have hQQ : openSquare (0 : Plane) ((n : ℝ) + 1) ⊆ Q := Hoelder.openSquare_mono 0 (by linarith)
  refine ⟨H i, ((hH.grad i).mono (isOpen_openSquare _ _) hQQ).congr_ae ?_ .rfl⟩
  refine (ae_restrict_mem (isOpen_openSquare _ _).measurableSet).mono fun x hx => ?_
  have h1 : χ =ᶠ[nhds x] fun _ => 1 := by
    filter_upwards [(isOpen_openSquare _ _).mem_nhds hx] with y hy using hχ1 y fun j => (hy j).le
  have h2 : ∇ χ x = 0 := by
    rw [gradient, h1.fderiv_eq]
    simp
  simp only [h1.eq_of_nhds, h2, one_smul, smul_zero, add_zero]

end PlanarDrift.GaugeLemmas
