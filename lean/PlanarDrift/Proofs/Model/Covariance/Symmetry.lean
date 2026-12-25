module

public import PlanarDrift.Proofs.Bg.Mean.Cells
public import PlanarDrift.Proofs.Model.Covariance.Pointwise
import PlanarDrift.Proofs.Bg.Basic.Vector

/-! The matrix `∫∫ cov[P_r b(y), P_r b(y+z)] dy dz` is a multiple of the identity, by (P3) and (P1)
(§1.4, for `Running.Stmt`): the reflection of the first axis changes the sign of the entries
outside the diagonal, and the exchange of the axes exchanges the entries of the diagonal. The
reflection maps the unit cell to a translate, up to null sets. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PlanarDrift.CovFields

variable {η r : ℝ}

/-! ### Two symmetries of the square -/

private theorem exists_involution (f : Plane → Plane) (ha : ∀ v w, f (v + w) = f v + f w)
    (hs : ∀ (c : ℝ) v, f (c • v) = c • f v) (hi : ∀ v, f (f v) = v) (hn : ∀ v, ‖f v‖ = ‖v‖) :
    ∃ O : Plane ≃ₗᵢ[ℝ] Plane, (∀ v, O v = f v) ∧ ∀ v, O.symm v = f v :=
  ⟨⟨⟨⟨⟨f, ha⟩, hs⟩, f, hi, hi⟩, hn⟩, fun _ => rfl, fun _ => rfl⟩

private theorem image_square {O : Plane ≃ₗᵢ[ℝ] Plane} (h : ∀ v, O.symm v = O v)
    (h1 : ∀ v ∈ openSquare 0 2, O v ∈ openSquare 0 2) : O '' openSquare 0 2 = openSquare 0 2 := by
  refine Subset.antisymm (image_subset_iff.2 h1) fun v hv => ⟨O v, h1 v hv, ?_⟩
  rw [← h, O.symm_apply_apply]

/-- The reflection of the first axis. -/
theorem exists_reflection : ∃ O : Plane ≃ₗᵢ[ℝ] Plane, (∀ v, O v 0 = -v 0 ∧ O v 1 = v 1) ∧
    (∀ v, O.symm v = O v) ∧ O '' openSquare 0 2 = openSquare 0 2 := by
  obtain ⟨O, h1, h2⟩ := exists_involution (fun v => WithLp.toLp 2 ![-v 0, v 1])
    (fun v w => by ext i; fin_cases i <;> simp [add_comm])
    (fun c v => by ext i; fin_cases i <;> simp)
    (fun v => by ext i; fin_cases i <;> simp)
    (fun v => by simp [EuclideanSpace.norm_eq])
  have h3 : ∀ v, O v 0 = -v 0 ∧ O v 1 = v 1 := fun v => by rw [h1]; simp
  have h4 : ∀ v, O.symm v = O v := fun v => by rw [h1, h2]
  refine ⟨O, h3, h4, image_square h4 fun v hv i => ?_⟩
  have h5 := hv i
  fin_cases i
  · simpa [(h3 v).1] using h5
  · simpa [(h3 v).2] using h5

/-- The exchange of the axes. -/
theorem exists_exchange : ∃ O : Plane ≃ₗᵢ[ℝ] Plane, (∀ v, O v 0 = v 1 ∧ O v 1 = v 0) ∧
    (∀ v, O.symm v = O v) ∧ O '' openSquare 0 2 = openSquare 0 2 := by
  obtain ⟨O, h1, h2⟩ := exists_involution (fun v => WithLp.toLp 2 ![v 1, v 0])
    (fun v w => by ext i; fin_cases i <;> simp)
    (fun c v => by ext i; fin_cases i <;> simp)
    (fun v => by ext i; fin_cases i <;> simp)
    (fun v => by simp [EuclideanSpace.norm_eq, add_comm])
  have h3 : ∀ v, O v 0 = v 1 ∧ O v 1 = v 0 := fun v => by rw [h1]; simp
  have h4 : ∀ v, O.symm v = O v := fun v => by rw [h1, h2]
  refine ⟨O, h3, h4, image_square h4 fun v hv i => ?_⟩
  fin_cases i
  · simpa [(h3 v).1] using hv 1
  · simpa [(h3 v).2] using hv 0

/-! ### Integrals over the cell -/

theorem ae_apply_ne (i : Fin 2) (c : ℝ) : ∀ᵐ y : Plane, y i ≠ c :=
  ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 2 => (volume : Measure ℝ)) i).comp
    (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving).ae (Measure.ae_ne volume c)

/-- The change of variables `y ↦ O y + k`, `z ↦ O z` in an integral over `[0,1)² × ℝ²`. -/
theorem integral_cell_comp (O : Plane ≃ₗᵢ[ℝ] Plane) (k : Fin 2 → ℤ)
    (h : (fun y => O y + latticePoint k) ⁻¹' unitCell =ᵐ[volume] unitCell) {W : Plane → Plane → ℝ}
    (hp : ∀ x x', W (x + latticePoint k) (x' + latticePoint k) = W x x') :
    ∫ z, ∫ y in unitCell, W (O y) (O (y + z)) = ∫ z, ∫ y in unitCell, W y (y + z) := by
  set T : Plane → Plane := fun y => O y + latticePoint k
  have hT : MeasurePreserving T volume volume :=
    (measurePreserving_add_right volume (latticePoint k)).comp O.measurePreserving
  have hTe : MeasurableEmbedding T :=
    (MeasurableEquiv.addRight (latticePoint k)).measurableEmbedding.comp
      O.toHomeomorph.measurableEmbedding
  have h1 (w : Plane) : ∫ y in unitCell, W (O y) (O y + w) = ∫ y in unitCell, W y (y + w) := by
    rw [← hT.setIntegral_preimage_emb hTe (fun y => W y (y + w)) unitCell,
      setIntegral_congr_set h]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [T]
    rw [← hp (O y) (O y + w), add_right_comm]
  simp only [map_add, h1]
  exact O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding
    fun w => ∫ y in unitCell, W y (y + w)

/-! ### The averaged drift under symmetries -/

theorem mean_conj (hA : Resolvent.Affine.Stmt) (hr : 0 < r) (O : Plane ≃ₗᵢ[ℝ] Plane) (b : Drift)
    (x : Plane) : resolventMean η (Drift.conj O b) r (Drift.conj O b) x =
      O.symm (resolventMean η b r b (O x)) := by
  have h := (hA η r 1 b (fun y => O.symm (b (O y))) O 0 hr one_pos b.measurable_coe
    b.norm_value_le (by simp)).2 x
  simp only [one_smul, one_mul, div_one, zero_add] at h
  have hc := Drift.conj_ae_eq b O
  rw [resolventMean, resolventMean, h, integral_map O.continuous.measurable.aemeasurable
    b.measurable_coe.aestronglyMeasurable, resolventLaw_congr hc]
  have e := O.symm.toContinuousLinearEquiv.integral_comp_comm
    (μ := resolventLaw η (fun y => O.symm (b (O y))) r x) fun y => b (O y)
  refine (integral_congr_ae ?_).trans e
  filter_upwards [(ac_law _ x).ae_le hc] with y hy
  exact hy

/-- (P3) for the covariances of a field which commutes with a symmetry of the square. -/
theorem cov_conj {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q)
    {F : Drift → Plane → Plane} (hF : Measurable fun q : Drift × Plane => F q.1 q.2)
    {O : Plane ≃ₗᵢ[ℝ] Plane} (hO : O '' openSquare 0 2 = openSquare 0 2)
    (hs : ∀ b x, F (Drift.conj O b) x = O.symm (F b (O x))) (i j : Fin 2) (x x' : Plane) :
    cov[fun b => O.symm (F b (O x)) i, fun b => O.symm (F b (O x')) j; μ] =
      cov[fun b => F b x i, fun b => F b x' j; μ] := by
  have hi (i : Fin 2) (x : Plane) : Measurable fun b : Drift => F b x i := by
    have h1 : Measurable fun b : Drift => (b, x) := by fun_prop
    have h2 := hF.comp h1
    simp only [Function.comp_def] at h2
    exact (Basic.measurable_coord i).comp h2
  have h := covariance_map_fun (μ := μ) (hi i x).aestronglyMeasurable
    (hi j x').aestronglyMeasurable (Drift.continuous_conj O).measurable.aemeasurable
  rw [hμ.isotropic O hO] at h
  simp only [hs] at h
  exact h.symm

/-- The matrix of the integrated covariances is a multiple of the identity. -/
theorem covIntegral_eq {μ : Measure Drift} {Q : ℝ} (hμ : IsDriftLaw μ Q)
    {F : Drift → Plane → Plane} (hF : Measurable fun q : Drift × Plane => F q.1 q.2)
    (hz : ∀ z b x, F (Drift.shift z b) x = F b (x + z))
    (hs : ∀ (O : Plane ≃ₗᵢ[ℝ] Plane) b x, F (Drift.conj O b) x = O.symm (F b (O x)))
    (i j : Fin 2) : covIntegral μ F i j = if i = j then covIntegral μ F 0 0 else 0 := by
  let W (i j : Fin 2) : Plane → Plane → ℝ := fun x x' => cov[fun b => F b x i, fun b => F b x' j; μ]
  have hW (i j : Fin 2) (k : Fin 2 → ℤ) (x x' : Plane) :
      W i j (x + latticePoint k) (x' + latticePoint k) = W i j x x' :=
    cov_add_latticePoint hμ hF hz i j k x x'
  have hc (i j : Fin 2) : covIntegral μ F i j = ∫ z, ∫ y in unitCell, W i j y (y + z) := rfl
  -- the exchange of the axes
  obtain ⟨P, hP, hP', hPO⟩ := exists_exchange
  have e1 : covIntegral μ F 1 1 = covIntegral μ F 0 0 := by
    have h0 : latticePoint (0 : Fin 2 → ℤ) = 0 := by ext i; simp [latticePoint]
    have hcell : (fun y => P y + latticePoint 0) ⁻¹' unitCell = unitCell := by
      ext y
      simp only [h0, add_zero, mem_preimage, unitCell, mem_ofPred_eq, Fin.forall_fin_two, hP]
      exact and_comm
    have h1 := integral_cell_comp P 0 (Filter.EventuallyEq.of_eq hcell) (hW 1 1 0)
    rw [hc, hc, ← h1]
    refine integral_congr_ae (.of_forall fun z => integral_congr_ae (.of_forall fun y => ?_))
    have h2 := cov_conj hμ hF hPO (hs P) 0 0 y (y + z)
    simp only [hP', hP] at h2
    exact h2
  -- the reflection
  obtain ⟨R, hR, hR', hRO⟩ := exists_reflection
  have hcell : (fun y => R y + latticePoint ![1, 0]) ⁻¹' unitCell =ᵐ[volume] unitCell := by
    filter_upwards [ae_apply_ne 0 0, ae_apply_ne 0 1] with y h0 h1
    refine propext ?_
    change (∀ i, 0 ≤ (R y + latticePoint ![1, 0]) i ∧ (R y + latticePoint ![1, 0]) i < 1) ↔
      ∀ i, 0 ≤ y i ∧ y i < 1
    simp only [Fin.forall_fin_two, PiLp.add_apply, hR, latticePoint]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero, add_zero]
    refine and_congr_left fun _ => ⟨fun h => ⟨by linarith, ?_⟩, fun h => ⟨by linarith, ?_⟩⟩
    · exact lt_of_le_of_ne (by linarith) h1
    · have := lt_of_le_of_ne h.1 h0.symm
      linarith
  have e2 (i j : Fin 2) (hij : ∀ x x', cov[fun b => R (F b x) i, fun b => R (F b x') j; μ] =
      -W i j x x') : covIntegral μ F i j = 0 := by
    have h1 := integral_cell_comp R ![1, 0] hcell (hW i j _)
    have h2 : covIntegral μ F i j = -covIntegral μ F i j := by
      conv_rhs => rw [hc, ← h1, ← integral_neg]
      rw [hc]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have h2 := cov_conj hμ hF hRO (hs R) i j y (y + z)
      simp only [hR'] at h2
      exact h2.symm.trans (hij _ _)
    linarith
  fin_cases i <;> fin_cases j
  · rfl
  · refine e2 0 1 fun x x' => ?_
    simp only [hR]
    exact covariance_fun_neg_left
  · refine e2 1 0 fun x x' => ?_
    simp only [hR]
    exact covariance_fun_neg_right
  · exact e1

end PlanarDrift.CovFields
