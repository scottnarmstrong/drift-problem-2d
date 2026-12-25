module

public import PlanarDrift.Proofs.Bg.Products.Mul
public import PlanarDrift.Proofs.Bg.SpacesNew.ContDiff
public import PlanarDrift.Proofs.Excess.Transfer.Tools

/-! Integration by parts for the divergence and the curl of a field of class `C¹` near a closed
square, tested with a function in `H¹₀` (§12.3). -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift.TransferPf

open Spaces

variable {y : Plane} {t : ℝ} {V : Set Plane}

lemma memLp_of_continuousOn {E : Type*} [NormedAddCommGroup E] (hV : closure (openSquare y t) ⊆ V)
    {f : Plane → E} (hf : ContinuousOn f V) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (openSquare y t)) := by
  have hc : IsCompact (closure (openSquare y t)) := (isBounded_openSquare y t).isCompact_closure
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn (hf.mono hV)
  have := isFiniteMeasure_openSquare y t
  have hm := (isOpen_openSquare y t).measurableSet
  exact MemLp.of_bound ((hf.mono (subset_closure.trans hV)).aestronglyMeasurable hm) M
    ((ae_restrict_mem hm).mono fun x hx => hM x (subset_closure hx))

lemma isH1_component (hV : IsOpen V) (hc : closure (openSquare y t) ⊆ V) {G : Plane → Plane}
    (hG : ContDiffOn ℝ 1 G V) (i : Fin 2) :
    IsH1 (openSquare y t) (fun x => G x i) (∇ fun x => G x i) := by
  have h1 : ContDiffOn ℝ 1 (fun x => G x i) V :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hG
  have h2 : ContinuousOn (∇ fun x => G x i) V :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp_continuousOn
      (h1.continuousOn_fderiv_of_isOpen hV le_rfl)
  exact Bg.H1OfContDiff.proof _ (isOpen_openSquare y t) _ (h1.mono (subset_closure.trans hc))
    (memLp_of_continuousOn hc h1.continuousOn 2) (memLp_of_continuousOn hc h2 2)

/-- `∫ (∇·G) w = -∫ G·∇w` for `w ∈ H¹₀`. -/
theorem integral_divergence_mul (hV : IsOpen V) (hc : closure (openSquare y t) ⊆ V)
    {G : Plane → Plane} (hG : ContDiffOn ℝ 1 G V) {w : Plane → ℝ} {p : Plane → Plane}
    (hw : IsH10 (openSquare y t) w p) :
    ∫ x in openSquare y t, divergence G x * w x = -∫ x in openSquare y t, ⟪G x, p x⟫ := by
  have h := fun i => isH1_component hV hc hG i
  have hp := fun i => Bg.H1Parts.proof _ (isOpen_openSquare y t) _ w _ p (h i) hw i
  have hd : ∀ i, ∀ x ∈ openSquare y t, ∇ (fun x => G x i) x i =
      fderiv ℝ G x (EuclideanSpace.single i 1) i := fun i x hx => by
    rw [gradient_apply]
    have h1 : DifferentiableAt ℝ G x := (hG.contDiffAt
      (hV.mem_nhds (hc (subset_closure hx)))).differentiableAt one_ne_zero
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h1.hasFDerivAt).fderiv
    have e : (fun x => G x i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ G := rfl
    rw [e, h2]
    rfl
  have hm := (isOpen_openSquare y t).measurableSet
  have i1 (i : Fin 2) : Integrable (fun x => ∇ (fun x => G x i) x i * w x)
      (volume.restrict (openSquare y t)) :=
    (memLp_apply (h i).gradMemLp i).integrable_mul hw.memLp
  have i2 (i : Fin 2) : Integrable (fun x => G x i * p x i) (volume.restrict (openSquare y t)) :=
    (h i).memLp.integrable_mul (memLp_apply hw.gradMemLp i)
  have e1 : ∫ x in openSquare y t, divergence G x * w x =
      (∫ x in openSquare y t, ∇ (fun x => G x 0) x 0 * w x) +
        ∫ x in openSquare y t, ∇ (fun x => G x 1) x 1 * w x := by
    rw [← integral_add (i1 0) (i1 1)]
    refine setIntegral_congr_fun hm fun x hx => ?_
    simp only [hd 0 x hx, hd 1 x hx, divergence]
    ring
  have e2 : ∫ x in openSquare y t, ⟪G x, p x⟫ = (∫ x in openSquare y t, G x 0 * p x 0) +
      ∫ x in openSquare y t, G x 1 * p x 1 := by
    rw [← integral_add (i2 0) (i2 1)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring
  rw [e1, e2, hp 0, hp 1]
  ring

/-- The field whose divergence is the curl. -/
noncomputable def curlField (G : Plane → Plane) (x : Plane) : Plane := -rot (G x)

lemma norm_curlField (G : Plane → Plane) (x : Plane) : ‖curlField G x‖ = ‖G x‖ := by
  rw [curlField, norm_neg, norm_rot]

lemma norm_curlField_sub (G : Plane → Plane) (x x' : Plane) :
    ‖curlField G x - curlField G x'‖ = ‖G x - G x'‖ := by
  rw [curlField, curlField, ← norm_rot (G x - G x'), rot_sub, ← norm_neg]
  congr 1; abel

lemma contDiffOn_curlField {G : Plane → Plane} (hG : ContDiffOn ℝ 1 G V) :
    ContDiffOn ℝ 1 (curlField G) V := by
  have h := (rotL.contDiff.comp_contDiffOn hG).neg
  refine h.congr fun x _ => ?_
  simp [curlField, rotL_apply]

lemma divergence_curlField {G : Plane → Plane} {x : Plane} (hG : DifferentiableAt ℝ G x) :
    divergence (curlField G) x = curl G x := by
  have e : curlField G = fun x => -(rotL (G x)) := by
    funext x; rw [curlField, rotL_apply]
  have h : fderiv ℝ (curlField G) x = -(rotL.comp (fderiv ℝ G x)) := by
    rw [e]
    exact ((rotL.hasFDerivAt.comp x hG.hasFDerivAt).neg).fderiv
  simp only [divergence, curl, h, neg_apply, ContinuousLinearMap.comp_apply, rotL_apply,
    PiLp.neg_apply, rot_apply_zero, rot_apply_one]
  ring

end PlanarDrift.TransferPf
