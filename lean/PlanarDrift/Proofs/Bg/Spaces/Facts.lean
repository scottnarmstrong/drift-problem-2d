module

public import PlanarDrift.Statements.Bg.Spaces
public import PlanarDrift.Proofs.Bg.Spaces.PositivePart
public import PlanarDrift.Proofs.Bg.Spaces.Skew
public import PlanarDrift.Proofs.Bg.Spaces.Isometry
public import PlanarDrift.Proofs.Bg.Spaces.Poincare

/-! Node `b.h1`: the targets `Bg.WeakGradUnique`, `Bg.H1Restrict`, `Bg.H10Extend`, `Bg.H1Cutoff`,
`Bg.H10OfCompact`, `Bg.PositivePart`, `Bg.H1Affine`, `Bg.Poincare`, `Bg.H10MeanGrad` and
`Bg.ConstantSkew` of `PlanarDrift.Statements.Bg.Spaces` (§3.1, §6.1, §8.3, §12.3). -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace

namespace PlanarDrift

open Spaces

/-- A function in `H¹(U)` which vanishes outside a compact subset of `U` is in `H¹₀(U)`; nothing is
assumed on the gradient, which vanishes almost everywhere outside the compact set. -/
theorem IsH1.isH10_of_compact_support {U K : Set Plane} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {w : Plane → ℝ} {r : Plane → Plane} (h : IsH1 U w r)
    (hw : ∀ x ∉ K, w x = 0) : IsH10 U w r := by
  have hVo : IsOpen (U \ K) := hU.sdiff hK.isClosed
  have h1 : IsH1 (U \ K) w r := h.mono hVo sdiff_subset
  have h0 : IsH1 (U \ K) w 0 := IsH1.zero.congr_ae
    ((ae_restrict_iff' hVo.measurableSet).2
      (Eventually.of_forall fun x hx => (hw x hx.2).symm)) (EventuallyEq.refl _ _)
  have hr := (ae_restrict_iff' hVo.measurableSet).1 (h1.grad_unique hVo h0)
  have e : K.indicator r =ᵐ[volume.restrict U] r := by
    refine (ae_restrict_iff' hU.measurableSet).2 ?_
    filter_upwards [hr] with x hx hxU
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK, hx ⟨hxU, hxK⟩, Pi.zero_apply]
  have h2 : IsH1 U w (K.indicator r) := h.congr_ae (EventuallyEq.refl _ _) e.symm
  have h3 : IsH10 U w (K.indicator r) :=
    h2.isH10_of_compact hU hK hKU hw fun x hx => indicator_of_notMem hx _
  exact h3.congr_ae (EventuallyEq.refl _ _) e

/-- `H¹` under a similarity `y ↦ z + s O y`. -/
theorem IsH1.comp_similarity {U : Set Plane} {u : Plane → ℝ} {p : Plane → Plane} (h : IsH1 U u p)
    (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) {s : ℝ} (hs : s ≠ 0) :
    IsH1 ((fun y => z + s • O y) ⁻¹' U) (fun y => u (z + s • O y))
      (fun y => s • O.symm (p (z + s • O y))) := by
  have h' := (h.comp_affine z hs).comp_isometry O
  simp only [map_smul] at h'
  exact h'

/-- `H¹₀` under a similarity `y ↦ z + s O y`. -/
theorem IsH10.comp_similarity {U : Set Plane} {u : Plane → ℝ} {p : Plane → Plane}
    (h : IsH10 U u p) (O : Plane ≃ₗᵢ[ℝ] Plane) (z : Plane) {s : ℝ} (hs : s ≠ 0) :
    IsH10 ((fun y => z + s • O y) ⁻¹' U) (fun y => u (z + s • O y))
      (fun y => s • O.symm (p (z + s • O y))) := by
  have h' := (h.comp_affine z hs).comp_isometry O
  simp only [map_smul] at h'
  exact h'

/-- The Poincaré inequality for `H¹₀` of an open subset of a square, from the inequality for the
square by extension by zero. -/
theorem IsH10.poincare_of_subset {C l : ℝ} {z : Plane} {U : Set Plane} (hU : IsOpen U)
    (hUz : U ⊆ openSquare z l)
    (H : ∀ (v : Plane → ℝ) (q : Plane → Plane), IsH10 (openSquare z l) v q →
      ∫ x in openSquare z l, v x ^ 2 ≤ C * l ^ 2 * ∫ x in openSquare z l, ‖q x‖ ^ 2)
    {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p) :
    ∫ x in U, u x ^ 2 ≤ C * l ^ 2 * ∫ x in U, ‖p x‖ ^ 2 := by
  have key := H _ _ (h.extend hU (isOpen_openSquare z l) hUz)
  have e : ∀ f : Plane → ℝ, ∫ x in openSquare z l, U.indicator f x = ∫ x in U, f x := fun f => by
    rw [setIntegral_indicator hU.measurableSet, inter_eq_self_of_subset_right hUz]
  have e1 : (fun x => U.indicator u x ^ 2) = U.indicator (fun x => u x ^ 2) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  have e2 : (fun x => ‖U.indicator p x‖ ^ 2) = U.indicator (fun x => ‖p x‖ ^ 2) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rwa [e1, e2, e, e] at key

/-- `b.h1`. The weak gradient is unique. -/
theorem Bg.WeakGradUnique.proof : Bg.WeakGradUnique.Stmt :=
  fun _ hU _ _ _ hp hq => hp.grad_unique hU hq

/-- `b.h1`. Restriction to a smaller open set. -/
theorem Bg.H1Restrict.proof : Bg.H1Restrict.Stmt :=
  fun _ _ hV hVU _ _ h => h.mono hV hVU

/-- `b.h1`. Extension by zero. -/
theorem Bg.H10Extend.proof : Bg.H10Extend.Stmt :=
  fun _ _ hU hV hUV _ _ h => h.extend hU hV hUV

/-- `b.h1`. Multiplication by a test function maps `H¹(U)` into `H¹₀(U)`. -/
theorem Bg.H1Cutoff.proof : Bg.H1Cutoff.Stmt :=
  fun _ hU _ _ _ h hχ => h.mul_cutoff hU hχ

/-- `b.h1`. A function in `H¹(U)` with compact support in `U` is in `H¹₀(U)`. -/
theorem Bg.H10OfCompact.proof : Bg.H10OfCompact.Stmt :=
  fun _ _ hU hK hKU _ _ h hw => h.isH10_of_compact_support hU hK hKU hw

/-- `b.h1`. The positive part. -/
theorem Bg.PositivePart.proof : Bg.PositivePart.Stmt :=
  fun _ hU _ _ => ⟨fun h => h.posPart hU, fun h => h.posPart hU⟩

/-- `b.h1`. Similarities. -/
theorem Bg.H1Affine.proof : Bg.H1Affine.Stmt :=
  fun O z _ hs _ _ _ _ =>
    ⟨fun h => h.comp_similarity O z hs.ne', fun h => h.comp_similarity O z hs.ne'⟩

/-- `b.h1`. The Poincaré inequalities. -/
theorem Bg.Poincare.proof : Bg.Poincare.Stmt := by
  obtain ⟨C, hC, H⟩ := exists_poincare
  refine ⟨C, hC, fun z l hl u p => ⟨fun U hU hUz h => ?_, (H z l hl u p).2⟩⟩
  exact h.poincare_of_subset hU hUz fun v q => (H z l hl v q).1

/-- `b.h1`. The gradient of a function in `H¹₀` has mean zero. -/
theorem Bg.H10MeanGrad.proof : Bg.H10MeanGrad.Stmt :=
  fun _ _ hb _ _ h => h.integral_grad hb

/-- `b.h1`. The field `J∇u` has no divergence, tested in `H¹₀`. -/
theorem Bg.ConstantSkew.proof : Bg.ConstantSkew.Stmt :=
  fun _ _ _ _ _ _ hu hw => hw.integral_inner_rot hu

end PlanarDrift
