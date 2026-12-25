module

public import PlanarDrift.Statements.Elliptic.Coarse
public import PlanarDrift.Statements.Excess.FluxDefect
public import PlanarDrift.Proofs.Excess.FluxDefect.Basic
public import PlanarDrift.Proofs.Elliptic.CoarseBasic

/-! The flux defect as a matrix: targets `Excess.FluxDefectForm` (12.2), §12.1, and
`Excess.FluxDefectTranspose` (12.3), §12.1, and the symmetries of the form (3.9). -/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace PlanarDrift

namespace FluxDefect

open Spaces

/-! ### Matrices -/

theorem matVec_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (p : Plane) (i : Fin 2) :
    matVec A p i = A i 0 * p 0 + A i 1 * p 1 := by
  simp [matVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matVec_rotMatrix (p : Plane) : matVec rotMatrix p = rot p := by
  ext i
  fin_cases i <;> simp [matVec_apply, rotMatrix, rot]

theorem matVec_add (A B : Matrix (Fin 2) (Fin 2) ℝ) (p : Plane) :
    matVec (A + B) p = matVec A p + matVec B p := by
  ext i; simp only [matVec_apply, PiLp.add_apply, Matrix.add_apply]; ring

theorem matVec_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) (p : Plane) :
    matVec (A - B) p = matVec A p - matVec B p := by
  ext i; simp only [matVec_apply, PiLp.sub_apply, Matrix.sub_apply]; ring

theorem matVec_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (p : Plane) :
    matVec (c • A) p = c • matVec A p := by
  ext i; simp only [matVec_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem matVec_one (p : Plane) : matVec 1 p = p := by
  ext i; fin_cases i <;> simp [matVec_apply]

theorem matVec_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin 2) (Fin 2) ℝ) (p : Plane) :
    matVec (∑ i ∈ s, A i) p = ∑ i ∈ s, matVec (A i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; simp [matVec_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, matVec_add, ih]

/-! ### Symmetries of the form -/

/-- The form (3.9) is even. No property of the field or the set is needed. -/
theorem coarseForm_even (V : Set Plane) (ρ k : Plane → ℝ) (p q : Plane) :
    coarseForm V ρ k (-p) (-q) = coarseForm V ρ k p q := by
  have key : ∀ p q : Plane, coarseValues V ρ k (-p) (-q) ⊆ coarseValues V ρ k p q := by
    rintro p q m ⟨φ, r, G, h1, h2, rfl⟩
    refine ⟨-φ, -r, -G, h1.neg, ⟨h2.1.neg, fun v t hv => ?_⟩, ?_⟩
    · simp only [Pi.neg_apply, inner_neg_left, integral_neg, h2.2 v t hv, neg_zero]
    · refine congrArg _ (funext fun x => ?_)
      have e1 : -p + r x = -(p + (-r) x) := by simp only [Pi.neg_apply]; abel
      have e2 : -q + G x + k x • rot (-p + r x) = -(q + (-G) x + k x • rot (p + (-r) x)) := by
        rw [e1, ← zero_sub (p + _), rot_sub, rot_zero, zero_sub, smul_neg]
        simp only [Pi.neg_apply]
        abel
      rw [e2, e1, norm_neg, norm_neg]
  refine congrArg sInf (Subset.antisymm (key p q) ?_)
  have := key (-p) (-q)
  rwa [neg_neg, neg_neg] at this

/-! ### The bilinear form -/

/-- If the form (3.9) is the quadratic form of `B`, then `q·𝖥(V)p = ½ B((p, σp), (q, -σq))`. -/
theorem inner_fluxDefect {V : Set Plane} {ρ k : Plane → ℝ}
    {B : Plane × Plane →ₗ[ℝ] Plane × Plane →ₗ[ℝ] ℝ} (hs : ∀ v w, B v w = B w v)
    (hB : ∀ p q, coarseForm V ρ k p q = B (p, q) (p, q)) (σ : ℝ) (p q : Plane) :
    ⟪q, matVec (fluxDefect V ρ k σ) p⟫ = B (p, σ • p) (q, -(σ • q)) / 2 ∧
    (coarseForm V ρ k (p + q) (σ • (p - q)) - coarseForm V ρ k (p - q) (σ • (p + q))) / 8 =
      B (p, σ • p) (q, -(σ • q)) / 2 := by
  have pol : ∀ p q : Plane,
      (coarseForm V ρ k (p + q) (σ • (p - q)) - coarseForm V ρ k (p - q) (σ • (p + q))) / 8 =
      B (p, σ • p) (q, -(σ • q)) / 2 := fun p q => by
    have e1 : (p + q, σ • (p - q)) = (p, σ • p) + (q, -(σ • q)) := by
      rw [Prod.mk_add_mk, smul_sub, sub_eq_add_neg]
    have e2 : (p - q, σ • (p + q)) = (p, σ • p) - (q, -(σ • q)) := by
      rw [Prod.mk_sub_mk, smul_add, sub_neg_eq_add]
    rw [hB, hB, e1, e2]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [hs (q, -(σ • q)) (p, σ • p)]
    ring
  refine ⟨?_, pol p q⟩
  have hF : ∀ i j : Fin 2, fluxDefect V ρ k σ i j =
      B (EuclideanSpace.single j 1, σ • EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1, -(σ • EuclideanSpace.single i 1)) / 2 :=
    fun i j => pol (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have dec : ∀ p : Plane, p = p 0 • (EuclideanSpace.single 0 1 : Plane) +
      p 1 • (EuclideanSpace.single 1 1 : Plane) := fun p => by
    ext i; fin_cases i <;> simp
  have dp : (p, σ • p) =
      p 0 • ((EuclideanSpace.single 0 1 : Plane), σ • (EuclideanSpace.single 0 1 : Plane)) +
      p 1 • ((EuclideanSpace.single 1 1 : Plane), σ • (EuclideanSpace.single 1 1 : Plane)) := by
    refine Prod.ext (dec p) ?_
    conv_lhs => rw [dec p]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_add, smul_comm σ]
  have dq : (q, -(σ • q)) =
      q 0 • ((EuclideanSpace.single 0 1 : Plane), -(σ • (EuclideanSpace.single 0 1 : Plane))) +
      q 1 • ((EuclideanSpace.single 1 1 : Plane), -(σ • (EuclideanSpace.single 1 1 : Plane))) := by
    refine Prod.ext (dec q) ?_
    conv_lhs => rw [dec q]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_add, smul_comm σ, smul_neg, neg_add]
  rw [dp, dq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [PiLp.inner_apply, Fin.sum_univ_two, matVec_apply, matVec_apply, hF, hF, hF, hF]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- `(p, σp)·𝐀(p, σp) ≤ (2 + E²) σ|p|²`, and the same for `(p, -σp)`, if the defect is at most
`E`: the definition of the defect and homogeneity. -/
theorem form_le_of_defect {V : Set Plane} {ρ k : Plane → ℝ}
    {B : Plane × Plane →ₗ[ℝ] Plane × Plane →ₗ[ℝ] ℝ}
    (hB : ∀ p q, coarseForm V ρ k p q = B (p, q) (p, q)) {σ E : ℝ} (hσ : 0 < σ) (hE : 0 ≤ E)
    (h : defect V ρ k σ ≤ ENNReal.ofReal E) {t : ℝ} (ht : t = 1 ∨ t = -1) (p : Plane) :
    coarseForm V ρ k p ((t * σ) • p) ≤ (2 + E ^ 2) * (σ * ‖p‖ ^ 2) := by
  have hs : 0 < √σ := Real.sqrt_pos.2 hσ
  have hs2 : √σ * √σ = σ := Real.mul_self_sqrt hσ.le
  rcases eq_or_ne p 0 with rfl | hp
  · rw [hB]
    simp [← Prod.zero_eq_mk]
  have hn : 0 < ‖p‖ := norm_pos_iff.2 hp
  have h1 : ENNReal.ofReal √(coarseForm V ρ k ((√σ)⁻¹ • ‖p‖⁻¹ • p) ((t * √σ) • ‖p‖⁻¹ • p) - 2) ≤
      ENNReal.ofReal E := by
    refine le_trans ?_ h
    refine le_iSup₂_of_le (‖p‖⁻¹ • p) ?_ (le_iSup₂ (f := fun (t : ℝ) (_ : t = 1 ∨ t = -1) =>
      ENNReal.ofReal √(coarseForm V ρ k ((√σ)⁻¹ • ‖p‖⁻¹ • p) ((t * √σ) • ‖p‖⁻¹ • p) - 2)) t ht)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h2 := (ENNReal.ofReal_le_ofReal_iff hE).1 h1
  have h3 := (Real.sqrt_le_left hE).1 h2
  have e : ((√σ)⁻¹ • ‖p‖⁻¹ • p, (t * √σ) • ‖p‖⁻¹ • p) =
      ((√σ)⁻¹ * ‖p‖⁻¹) • (p, (t * σ) • p) := by
    rw [Prod.smul_mk, smul_smul, smul_smul, smul_smul]
    have hi : (√σ)⁻¹ * σ = √σ := by rw [inv_mul_eq_iff_eq_mul₀ hs.ne', hs2]
    congr 2
    linear_combination (-t * ‖p‖⁻¹) * hi
  rw [hB, e] at h3
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
  rw [← hB] at h3
  have h4 : coarseForm V ρ k p ((t * σ) • p) = (σ * ‖p‖ ^ 2) *
      ((√σ)⁻¹ * ‖p‖⁻¹ * ((√σ)⁻¹ * ‖p‖⁻¹ * coarseForm V ρ k p ((t * σ) • p))) := by
    field_simp
    rw [sq, hs2]
    field_simp
  rw [h4, mul_comm (2 + E ^ 2)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end FluxDefect

open FluxDefect

/-- (12.2), §12.1, from the statement that the coarse-grained matrix is a matrix. -/
theorem Excess.FluxDefectForm.proof_of (hQ : CG.Quadratic.Stmt) : Excess.FluxDefectForm.Stmt := by
  intro z l hl ρ k σ hc p q
  obtain ⟨B, hs, hB⟩ := hQ z l ρ k hl hc
  have h := inner_fluxDefect hs hB σ p q
  rw [h.1, h.2]

/-- (12.3), second half, §12.1. -/
theorem Excess.FluxDefectTranspose.proof : Excess.FluxDefectTranspose.Stmt := by
  intro V ρ k σ
  ext i j
  rw [Matrix.transpose_apply]
  simp only [fluxDefect, Coarse.coarseForm_neg]
  rw [← coarseForm_even V ρ k (EuclideanSpace.single j 1 - EuclideanSpace.single i 1)]
  congr 2
  · congr 1
    · exact add_comm _ _
    · rw [← smul_neg, neg_sub]
  · congr 1
    · exact neg_sub _ _
    · rw [neg_neg, add_comm]

end PlanarDrift
