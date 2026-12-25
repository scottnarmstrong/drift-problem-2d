module

public import PlanarDrift.Proofs.Residual.Tests.WeakField

/-! The fields `S e_l + ∇∂_l W`, which are the rows of the kernel of `𝓑⁻¹`, §11.1: the operator
`𝓑` in terms of `S` and `W`, derivatives, sums and translations. -/

public section

open MeasureTheory Set Filter Topology Metric
open scoped Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift.ResidualTests

open Kernels

/-! ### Partial derivatives -/

theorem contDiff_lap {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (lap f) :=
  (contDiff_pd (contDiff_pd hf 0) 0).add (contDiff_pd (contDiff_pd hf 1) 1)

theorem lap_add {f g : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : Plane) : lap (fun x => f x + g x) x = lap f x + lap g x := by
  simp only [lap, funext (pd_add hf hg _), pd_add (contDiff_pd hf _) (contDiff_pd hg _)]
  ring

theorem lap_const_mul {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) (x : Plane) :
    lap (fun x => c * f x) x = c * lap f x := by
  simp only [lap, funext (pd_const_mul hf c _), pd_const_mul (contDiff_pd hf _) c]
  ring

theorem lap_pd {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) :
    lap (pd i f) = pd i (lap f) := by
  funext x
  have h (j : Fin 2) : pd j (pd j (pd i f)) x = pd i (pd j (pd j f)) x := by
    rw [funext (pd_comm hf j i), pd_comm (contDiff_pd hf j) j i]
  change pd 0 (pd 0 (pd i f)) x + pd 1 (pd 1 (pd i f)) x = _
  rw [h, h]
  exact (pd_add (contDiff_pd (contDiff_pd hf 0) 0) (contDiff_pd (contDiff_pd hf 1) 1) i x).symm

theorem pd_sum {ι : Type*} (s : Finset ι) {f : ι → Plane → ℝ}
    (hf : ∀ j ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f j)) (i : Fin 2) (x : Plane) :
    pd i (fun x => ∑ j ∈ s, f j x) x = ∑ j ∈ s, pd i (f j) x := by
  unfold pd
  rw [fderiv_fun_sum fun j hj => (hf j hj).differentiable (by simp) x]
  simp

theorem pd_sub_right (f : Plane → ℝ) (i : Fin 2) (x y : Plane) :
    pd i (fun y => f (y - x)) y = pd i f (y - x) := by
  unfold pd
  rw [fderiv_comp_sub]

theorem pd_smul (f : Plane → ℝ) (i : Fin 2) (s : ℝ) (y : Plane) :
    pd i (fun y => f (s • y)) y = s * pd i f (s • y) := by
  unfold pd
  rw [fderiv_comp_smul]
  rfl

theorem norm_iteratedFDeriv_pd_le {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) (n : ℕ)
    (x : Plane) : ‖iteratedFDeriv ℝ n (pd i f) x‖ ≤ ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  set L := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ) : Plane)
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
    have h : ‖A (EuclideanSpace.single i (1 : ℝ))‖ ≤ ‖A‖ := by
      simpa using A.le_opNorm (EuclideanSpace.single i (1 : ℝ) : Plane)
    exact h.trans_eq (one_mul _).symm
  have h1 : ContDiffAt ℝ n (fderiv ℝ f) x :=
    (hf.fderiv_right (m := (n : ℕ∞)) (by norm_cast; exact le_top)).contDiffAt
  refine (L.norm_iteratedFDeriv_comp_left h1 le_rfl).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_of_le_one_left (norm_nonneg _) hL

theorem norm_iteratedFDeriv_fieldOf_le {a b : Plane → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (n : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ n (fieldOf a b) x‖ ≤
      ‖iteratedFDeriv ℝ n a x‖ + ‖iteratedFDeriv ℝ n b x‖ := by
  let L (i : Fin 2) : ℝ →L[ℝ] Plane :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ) : Plane)
  have hL (i : Fin 2) : ‖L i‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
    simp [L, norm_smul]
  have e : fieldOf a b = fun y => (L 0 ∘ a) y + (L 1 ∘ b) y := by
    funext y
    ext i
    fin_cases i <;> simp [L, fieldOf]
  have h (i : Fin 2) {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
      ContDiffAt ℝ n (L i ∘ f) x ∧ ‖iteratedFDeriv ℝ n (L i ∘ f) x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ := by
    have h1 : ContDiffAt ℝ n f x := (hf.of_le (by exact_mod_cast le_top)).contDiffAt
    exact ⟨(L i).contDiff.contDiffAt.comp x h1,
      ((L i).norm_iteratedFDeriv_comp_left h1 le_rfl).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hL i))⟩
  have e2 := iteratedFDeriv_add_apply (h 0 ha).1 (h 1 hb).1
  rw [e]
  refine (congrArg norm e2).trans_le ((norm_add_le _ _).trans ?_)
  exact add_le_add (h 0 ha).2 (h 1 hb).2

/-! ### The rows -/

/-- The component `i` of `S e_l + ∇∂_l W`. -/
@[expose] noncomputable def row (l i : Fin 2) (S W : Plane → ℝ) (y : Plane) : ℝ :=
  (if l = i then 1 else 0) * S y + pd i (pd l W) y

/-- The field `S e_l + ∇∂_l W`. -/
@[expose] noncomputable def rowField (l : Fin 2) (S W : Plane → ℝ) : Plane → Plane :=
  fieldOf (row l 0 S W) (row l 1 S W)

variable {S W : Plane → ℝ}

theorem contDiff_row (hS : ContDiff ℝ (⊤ : ℕ∞) S) (hW : ContDiff ℝ (⊤ : ℕ∞) W) (l i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (row l i S W) :=
  (contDiff_const.mul hS).add (contDiff_pd (contDiff_pd hW l) i)

theorem contDiff_rowField (hS : ContDiff ℝ (⊤ : ℕ∞) S) (hW : ContDiff ℝ (⊤ : ℕ∞) W) (l : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (rowField l S W) :=
  contDiff_fieldOf (contDiff_row hS hW l 0) (contDiff_row hS hW l 1)

theorem uDecay_row {c : ℝ} (hS : UDecay c fun _ : Unit => S) (hW : UDecay c fun _ : Unit => W)
    (l i : Fin 2) : UDecay c fun _ : Unit => row l i S W :=
  (hS.const_mul _).add ((hW.pd l).pd i)

theorem norm_iteratedFDeriv_row_le (hS : ContDiff ℝ (⊤ : ℕ∞) S) (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (l i : Fin 2) (n : ℕ) (x : Plane) : ‖iteratedFDeriv ℝ n (row l i S W) x‖ ≤
      ‖iteratedFDeriv ℝ n S x‖ + ‖iteratedFDeriv ℝ (n + 2) W x‖ := by
  have h1 : ContDiffAt ℝ n S x := (hS.of_le (by exact_mod_cast le_top)).contDiffAt
  set δ : ℝ := if l = i then 1 else 0 with hδ
  have hδ1 : |δ| ≤ 1 := by rw [hδ]; split_ifs <;> simp
  have h2 : ContDiffAt ℝ n (fun y => δ * S y) x := contDiffAt_const.mul h1
  have h3 : ContDiffAt ℝ n (pd i (pd l W)) x :=
    ((contDiff_pd (contDiff_pd hW l) i).of_le (by exact_mod_cast le_top)).contDiffAt
  have e : iteratedFDeriv ℝ n (fun y => δ * S y) x = δ • iteratedFDeriv ℝ n S x :=
    iteratedFDeriv_const_smul_apply' (a := δ) h1
  refine (congrArg norm (iteratedFDeriv_add_apply h2 h3)).trans_le
    ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [e, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hδ1
  · exact (norm_iteratedFDeriv_pd_le (contDiff_pd hW l) i n x).trans
      (norm_iteratedFDeriv_pd_le hW l (n + 1) x)

theorem norm_iteratedFDeriv_rowField_le (hS : ContDiff ℝ (⊤ : ℕ∞) S)
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (l : Fin 2) (n : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ n (rowField l S W) x‖ ≤
      2 * (‖iteratedFDeriv ℝ n S x‖ + ‖iteratedFDeriv ℝ (n + 2) W x‖) :=
  (norm_iteratedFDeriv_fieldOf_le (contDiff_row hS hW l 0) (contDiff_row hS hW l 1) n x).trans
    (by linarith [norm_iteratedFDeriv_row_le hS hW l 0 n x,
      norm_iteratedFDeriv_row_le hS hW l 1 n x])

theorem rowField_sub_right (l : Fin 2) (x y : Plane) :
    rowField l S W (y - x) = rowField l (fun y => S (y - x)) (fun y => W (y - x)) y := by
  have e (i : Fin 2) : row l i (fun y => S (y - x)) (fun y => W (y - x)) y =
      row l i S W (y - x) := by
    simp only [row, funext (pd_sub_right W l x), pd_sub_right (pd l W) i x y]
  simp only [rowField, fieldOf, e]

theorem rowField_sum {ι : Type*} (s : Finset ι) {S W : ι → Plane → ℝ}
    (hW : ∀ j ∈ s, ContDiff ℝ (⊤ : ℕ∞) (W j)) (l : Fin 2) (y : Plane) :
    ∑ j ∈ s, rowField l (S j) (W j) y =
      rowField l (fun y => ∑ j ∈ s, S j y) (fun y => ∑ j ∈ s, W j y) y := by
  have e (i : Fin 2) : ∑ j ∈ s, row l i (S j) (W j) y =
      row l i (fun y => ∑ j ∈ s, S j y) (fun y => ∑ j ∈ s, W j y) y := by
    simp only [row, funext (pd_sum s hW l),
      pd_sum s (fun j hj => contDiff_pd (hW j hj) l) i, Finset.sum_add_distrib, Finset.mul_sum]
  ext i
  fin_cases i
  · simpa [rowField, fieldOf] using e 0
  · simpa [rowField, fieldOf] using e 1

/-- `𝓑` of a row. -/
theorem opComp_row (hS : ContDiff ℝ (⊤ : ℕ∞) S) (hW : ContDiff ℝ (⊤ : ℕ∞) W) (σ : ℝ) (l i : Fin 2)
    {h g : Plane → ℝ} (h1 : ∀ x, S x - lap S x = h x)
    (h2 : ∀ x, W x - σ * lap W x - (σ - 1) * S x = g x) (x : Plane) :
    opComp σ i (row l i S W) (row l 0 S W) (row l 1 S W) x =
      (if l = i then 1 else 0) * h x + pd i (pd l g) x := by
  have hLW := contDiff_lap hW
  have e1 : (fun y => pd 0 (row l 0 S W) y + pd 1 (row l 1 S W) y) =
      pd l (fun y => S y + lap W y) := by
    funext y
    have a (i : Fin 2) : pd i (row l i S W) y =
        (if l = i then 1 else 0) * pd i S y + pd i (pd i (pd l W)) y := by
      rw [← pd_const_mul hS]
      exact pd_add (contDiff_const.mul hS) (contDiff_pd (contDiff_pd hW l) i) i y
    have b : pd 0 (pd 0 (pd l W)) y + pd 1 (pd 1 (pd l W)) y = pd l (lap W) y :=
      congrFun (lap_pd hW l) y
    rw [a, a, pd_add hS hLW, ← b]
    fin_cases l <;> simp <;> ring
  have e2 : lap (row l i S W) x =
      (if l = i then 1 else 0) * lap S x + pd i (pd l (lap W)) x := by
    rw [← lap_pd hW l, ← lap_pd (contDiff_pd hW l) i, ← lap_const_mul hS]
    exact lap_add (contDiff_const.mul hS) (contDiff_pd (contDiff_pd hW l) i) x
  have e3 : g = fun x => (W x + -1 * lap W x) + -(σ - 1) * (S x + lap W x) := by
    funext x; rw [← h2]; ring
  have e4 : pd i (pd l g) x = pd i (pd l W) x + -1 * pd i (pd l (lap W)) x +
      -(σ - 1) * pd i (pd l (fun y => S y + lap W y)) x := by
    have c1 : ContDiff ℝ (⊤ : ℕ∞) fun y => -1 * lap W y := contDiff_const.mul hLW
    have c2 : ContDiff ℝ (⊤ : ℕ∞) fun y => S y + lap W y := hS.add hLW
    have c3 : ContDiff ℝ (⊤ : ℕ∞) fun y => -(σ - 1) * (S y + lap W y) := contDiff_const.mul c2
    rw [e3, funext (pd_add (hW.add c1) c3 l), funext (pd_add hW c1 l),
      funext (pd_const_mul hLW (-1) l), funext (pd_const_mul c2 (-(σ - 1)) l),
      pd_add ((contDiff_pd hW l).add (contDiff_const.mul (contDiff_pd hLW l)))
        (contDiff_const.mul (contDiff_pd c2 l)),
      pd_add (contDiff_pd hW l) (contDiff_const.mul (contDiff_pd hLW l)),
      pd_const_mul (contDiff_pd hLW l), pd_const_mul (contDiff_pd c2 l)]
  rw [opComp, e1, e2, e4, ← h1, row]
  ring

end PlanarDrift.ResidualTests
