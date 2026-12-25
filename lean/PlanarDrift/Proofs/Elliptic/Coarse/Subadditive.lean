module

public import PlanarDrift.Proofs.Elliptic.Coarse.Square
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `CG.Subadditive`, §3.3: "the minimizers in the parts, glued together, are admissible".
Extension by zero maps `H¹₀` of a part into `H¹₀(V)`, and a field which is orthogonal to the
gradients in a part is, extended by zero, orthogonal to the gradients in `V`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Gradient

namespace PlanarDrift.CoarsePf

open Norms Spaces

variable {U V : Set Plane} {ρ k : Plane → ℝ} {z : Plane} {l : ℝ} {X : Pair}

/-- Extension by zero of a direction. -/
lemma Dir.extend (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (h : Dir U X) :
    Dir V (U.indicator X.1, U.indicator X.2) := by
  obtain ⟨⟨φ, hφ⟩, hG⟩ := h
  refine ⟨⟨_, hφ.extend hU hV hUV⟩, memLp_indicator_of_subset hU.measurableSet hUV hG.1,
    fun v q hv => ?_⟩
  have e : ∀ x, ⟪U.indicator X.2 x, q x⟫ = U.indicator (fun x => ⟪X.2 x, q x⟫) x := fun x => by
    by_cases hx : x ∈ U <;> simp [hx]
  simp only [e]
  rw [setIntegral_indicator hU.measurableSet, inter_eq_self_of_subset_right hUV]
  exact hG.2 v q (hv.mono hU hUV)

lemma dir_sum {ι : Type*} (s : Finset ι) {Y : ι → Pair} (h : ∀ i ∈ s, Dir V (Y i)) :
    Dir V (∑ i ∈ s, Y i) :=
  Finset.sum_induction Y (Dir V) (fun _ _ => Dir.add) (dir_zero V) h

end PlanarDrift.CoarsePf

namespace PlanarDrift

open CoarsePf

/-- `u.CG.subadditive`, §3.3. -/
theorem CG.Subadditive.proof : CG.Subadditive.Stmt := by
  intro z l ρ k hl hc ι _ y t ht hsub hdis hvol p q
  have ho : ∀ i, IsOpen (openSquare (y i) (t i)) := fun i => Norms.isOpen_openSquare _ _
  choose X hX using fun i => exists_isMin (ht i) (hc.mono (hsub i)) (p, q)
  set E : ι → Pair := fun i => ((openSquare (y i) (t i)).indicator (X i - cst (p, q)).1,
    (openSquare (y i) (t i)).indicator (X i - cst (p, q)).2) with hE
  set Y : Pair := cst (p, q) + ∑ i, E i with hY
  have hd : Dir (openSquare z l) (Y - cst (p, q)) := by
    rw [hY, add_sub_cancel_left]
    exact dir_sum _ fun i _ => (hX i).dir.extend (ho i) (Norms.isOpen_openSquare _ _) (hsub i)
  have hYm : Mem (openSquare z l) Y := by
    have := hd.mem.add (mem_cst z l (p, q))
    rwa [sub_add_cancel] at this
  have hYX : ∀ i, ∀ x ∈ openSquare (y i) (t i), Y.1 x = (X i).1 x ∧ Y.2 x = (X i).2 x := by
    intro i x hx
    have h0 : ∀ j ≠ i, x ∉ openSquare (y j) (t j) := fun j hj hx' =>
      Set.disjoint_left.1 (hdis hj) hx' hx
    have e1 : (∑ j, E j).1 x = (E i).1 x := by
      rw [Prod.fst_sum, Finset.sum_apply]
      exact Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (h0 j hj) _) (by simp)
    have e2 : (∑ j, E j).2 x = (E i).2 x := by
      rw [Prod.snd_sum, Finset.sum_apply]
      exact Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (h0 j hj) _) (by simp)
    constructor
    · rw [hY, Prod.fst_add, Pi.add_apply, e1]
      simp [hE, hx, cst]
    · rw [hY, Prod.snd_add, Pi.add_apply, e2]
      simp [hE, hx, cst]
  have hle : coarseForm (openSquare z l) ρ k p q ≤
      (volume.real (openSquare z l))⁻¹ * bil (openSquare z l) ρ k Y Y := by
    refine csInf_le ⟨0, ?_⟩ (mem_coarseValues.2 ⟨Y, hd, rfl⟩)
    intro m hm
    obtain ⟨W, -, rfl⟩ := mem_coarseValues.1 hm
    exact mul_nonneg (by positivity) (bil_self_nonneg hc W)
  refine hle.trans (le_of_eq ?_)
  have hm : ∀ i, MeasurableSet (openSquare (y i) (t i)) := fun i => (ho i).measurableSet
  have hcov : (⋃ i, openSquare (y i) (t i)) =ᵐ[volume] openSquare z l :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (iUnion_subset hsub), measure_empty], hvol⟩
  have hint := integrable_den hc hYm hYm
  have e : bil (openSquare z l) ρ k Y Y =
      ∑ i, bil (openSquare (y i) (t i)) ρ k (X i) (X i) := by
    rw [bil, ← setIntegral_congr_set hcov, integral_iUnion_fintype hm hdis fun i =>
      IntegrableOn.mono_set hint (hsub i)]
    refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (hm i) fun x hx => ?_
    simp only [den, (hYX i x hx).1, (hYX i x hx).2]
  rw [e, Finset.mul_sum, Hoelder.volume_real_openSquare z hl.le]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hX i).coarseForm_eq (hc.mono (hsub i)), Hoelder.volume_real_openSquare _ (ht i).le]
  have := (ht i).ne'
  field_simp

end PlanarDrift
