module

public import PlanarDrift.Statements.Elliptic.Gauge
public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Proofs.Bg.Spaces.Affine

/-! `CG.Affine` (`x.BC.units`, §6.1): the coarse-grained form, the defect and the excess in
units of a length `S` with the origin at `a`. The competitor `φ` becomes `S⁻¹ φ(a + S·)`, so that
the values of `∇φ` and of `G` do not change. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace GaugeNorms

/-- The change of units is undone by the inverse map. -/
lemma rescale_inv {E : Type*} (a : Plane) {S : ℝ} (hS : 0 < S) (f : Plane → E) :
    rescale (-(S⁻¹ • a)) S⁻¹ (rescale a S f) = f := by
  funext x
  simp only [rescale, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hS.ne', one_smul,
    add_neg_cancel_left]

lemma preimage_square (a z : Plane) {S : ℝ} (l : ℝ) (hS : 0 < S) :
    (fun y => a + S • y) ⁻¹' openSquare (a + S • z) (S * l) = openSquare z l := by
  ext y; exact Norms.mem_openSquare_aff hS y

/-- A field orthogonal to the gradients stays so. -/
lemma isOrthGradients_rescale (a z : Plane) {S : ℝ} (l : ℝ) (hS : 0 < S) {G : Plane → Plane}
    (h : IsOrthGradients (openSquare (a + S • z) (S * l)) G) :
    IsOrthGradients (openSquare z l) (rescale a S G) := by
  have hp := preimage_square a z l hS
  refine ⟨hp ▸ Spaces.memLp_affine a hS.ne' h.1, fun v q hv => ?_⟩
  have hp' := preimage_square (-(S⁻¹ • a)) (a + S • z) (S * l) (inv_pos.2 hS)
  have e1 : -(S⁻¹ • a) + S⁻¹ • (a + S • z) = z := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hS.ne', one_smul, neg_add_cancel_left]
  rw [e1, inv_mul_cancel_left₀ hS.ne'] at hp'
  have h2 := h.2 _ _ (hp' ▸ hv.comp_affine (-(S⁻¹ • a)) (inv_ne_zero hS.ne'))
  have h3 := Spaces.setIntegral_affine a hS.ne' (openSquare (a + S • z) (S * l))
    (fun x => ⟪G x, S⁻¹ • q (-(S⁻¹ • a) + S⁻¹ • x)⟫)
  rw [h2, mul_zero, hp] at h3
  have e2 : ∀ y : Plane, -(S⁻¹ • a) + S⁻¹ • (a + S • y) = y := fun y => by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hS.ne', one_smul, neg_add_cancel_left]
  simp only [e2, inner_smul_right, integral_const_mul] at h3
  exact (mul_eq_zero.1 h3).resolve_left (inv_ne_zero hS.ne')

lemma coarseValues_subset (a z : Plane) {S : ℝ} (l : ℝ) (hS : 0 < S) (ρ k : Plane → ℝ)
    (p q : Plane) : coarseValues (openSquare (a + S • z) (S * l)) ρ k p q ⊆
      coarseValues (openSquare z l) (rescale a S ρ) (rescale a S k) p q := by
  rintro m ⟨φ, r, G, h1, h2, rfl⟩
  refine ⟨S⁻¹ • fun y => φ (a + S • y), rescale a S r, rescale a S G, ?_,
    isOrthGradients_rescale a z l hS h2, ?_⟩
  · have h := (h1.comp_affine a hS.ne').const_smul S⁻¹
    rw [preimage_square a z l hS] at h
    have e : (S⁻¹ • fun y => S • r (a + S • y)) = rescale a S r := by
      funext y; simp [rescale, smul_smul, inv_mul_cancel₀ hS.ne']
    rwa [e] at h
  · rw [Norms.average_aff z l hS]; rfl

lemma coarseForm_rescale (a z : Plane) {S : ℝ} (l : ℝ) (hS : 0 < S) (ρ k : Plane → ℝ)
    (p q : Plane) : coarseForm (openSquare z l) (rescale a S ρ) (rescale a S k) p q =
      coarseForm (openSquare (a + S • z) (S * l)) ρ k p q := by
  refine congrArg sInf (Subset.antisymm ?_ (coarseValues_subset a z l hS ρ k p q))
  have h := coarseValues_subset (-(S⁻¹ • a)) (a + S • z) (S * l) (inv_pos.2 hS)
    (rescale a S ρ) (rescale a S k) p q
  rwa [rescale_inv a hS, rescale_inv a hS, smul_add, smul_smul, inv_mul_cancel₀ hS.ne', one_smul,
    neg_add_cancel_left, inv_mul_cancel_left₀ hS.ne'] at h

lemma defect_rescale (a z : Plane) {S : ℝ} (l : ℝ) (hS : 0 < S) (ρ k : Plane → ℝ) (σ : ℝ) :
    defect (openSquare z l) (rescale a S ρ) (rescale a S k) σ =
      defect (openSquare (a + S • z) (S * l)) ρ k σ := by
  simp only [defect, coarseForm_rescale a z l hS]

lemma subCentre_affine (a z : Plane) (S l : ℝ) (N : ℕ) (K : Fin 2 → Fin N) :
    subCentre (a + S • z) (S * l) N K = a + S • subCentre z l N K := by
  ext j; simp [subCentre]; ring

end GaugeNorms

open GaugeNorms in
/-- `x.BC.units`: the excess in units of a length `S`. -/
theorem CG.Affine.proof : CG.Affine.Stmt := by
  intro a z S l σ ρ k hS _
  refine ⟨coarseForm_rescale a z l hS ρ k, defect_rescale a z l hS ρ k σ, ?_⟩
  refine iSup_congr fun i => iSup_congr fun K => ?_
  rw [cell, cell, defect_rescale a _ _ hS, subCentre_affine, mul_div_assoc]

end PlanarDrift
