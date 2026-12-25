-- Adapted from an unpublished Lean project of S. Armstrong.
module

public import PlanarDrift.Proofs.Bg.Spaces.Basic

/-! The Hilbert space `H¹₀(U)`: the closed subspace of `L²(U) × L²(U; ℝ²)` of the pairs `(u, ∇u)`
with `u ∈ H¹₀(U)`. It is used for the Lax-Milgram lemma of `Bg.LaxMilgram` (§8.3). -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.DirichletAux

variable {U : Set Plane}

/-- The Hilbert space of the pairs `(u, ∇u)` with `u ∈ H¹₀(U)`. -/
noncomputable def H10Space (U : Set Plane) :
    Submodule ℝ (WithLp 2 (Lp ℝ 2 (volume.restrict U) × Lp Plane 2 (volume.restrict U))) where
  carrier := {x | IsH10 U x.fst x.snd}
  add_mem' {x y} hx hy := (IsH10.add hx hy).congr_ae
    (Lp.coeFn_add x.fst y.fst).symm (Lp.coeFn_add x.snd y.snd).symm
  zero_mem' := IsH10.zero.congr_ae (Lp.coeFn_zero _ _ _).symm (Lp.coeFn_zero _ _ _).symm
  smul_mem' c x hx := (IsH10.const_smul hx c).congr_ae
    (Lp.coeFn_smul c x.fst).symm (Lp.coeFn_smul c x.snd).symm

theorem isClosed_H10Space : IsClosed (H10Space U : Set (WithLp 2 (Lp ℝ 2 (volume.restrict U) ×
    Lp Plane 2 (volume.restrict U)))) := by
  refine IsSeqClosed.isClosed fun x y hx hy => ?_
  have h1 : Tendsto (fun n => (x n).fst) atTop (𝓝 y.fst) :=
    ((WithLp.prod_continuous_ofLp 2 _ _).tendsto y |>.comp hy).fst_nhds
  have h2 : Tendsto (fun n => (x n).snd) atTop (𝓝 y.snd) :=
    ((WithLp.prod_continuous_ofLp 2 _ _).tendsto y |>.comp hy).snd_nhds
  exact IsH10.of_tendsto hx (Lp.memLp _) (Lp.memLp _)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h1) ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h2)

instance : CompleteSpace (H10Space U) := isClosed_H10Space.completeSpace_coe

namespace H10Space

/-- The element `(u, p)` of the Hilbert space. -/
noncomputable def mk {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p) :
    H10Space U :=
  ⟨WithLp.toLp 2 (h.memLp.toLp u, h.gradMemLp.toLp p), IsH10.congr_ae h h.memLp.coeFn_toLp.symm
    h.gradMemLp.coeFn_toLp.symm⟩

/-- The projection to the function. -/
noncomputable def fst (U : Set Plane) : H10Space U →L[ℝ] Lp ℝ 2 (volume.restrict U) :=
  (WithLp.fstL 2 ℝ _ _).comp (H10Space U).subtypeL

/-- The projection to the gradient. -/
noncomputable def snd (U : Set Plane) :
    H10Space U →L[ℝ] Lp Plane 2 (volume.restrict U) :=
  (WithLp.sndL 2 ℝ _ _).comp (H10Space U).subtypeL

theorem isH10 (x : H10Space U) : IsH10 U (fst U x) (snd U x) := x.2

theorem norm_sq (x : H10Space U) : ‖x‖ ^ 2 = ‖fst U x‖ ^ 2 + ‖snd U x‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 x.1

theorem fst_mk {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p) :
    fst U (mk h) = h.memLp.toLp u := (rfl)

theorem snd_mk {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p) :
    snd U (mk h) = h.gradMemLp.toLp p := (rfl)

theorem coeFn_fst_mk {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p) :
    fst U (mk h) =ᵐ[volume.restrict U] u := by
  rw [fst_mk]
  exact h.memLp.coeFn_toLp

theorem coeFn_snd_mk {u : Plane → ℝ} {p : Plane → Plane} (h : IsH10 U u p) :
    snd U (mk h) =ᵐ[volume.restrict U] p := by
  rw [snd_mk]
  exact h.gradMemLp.coeFn_toLp

/-- Every element of the Hilbert space is the element of its pair. -/
theorem mk_isH10 (x : H10Space U) : mk (isH10 x) = x :=
  Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (Lp.toLp_coeFn _ (Lp.memLp _))
    (Lp.toLp_coeFn _ (Lp.memLp _))))

/-- `L²` convergence of the functions and of the gradients is convergence in the Hilbert space. -/
theorem tendsto_mk {un : ℕ → Plane → ℝ} {pn : ℕ → Plane → Plane} {u : Plane → ℝ}
    {p : Plane → Plane} (hn : ∀ n, IsH10 U (un n) (pn n)) (h : IsH10 U u p)
    (h1 : Tendsto (fun n => eLpNorm (fun x => un n x - u x) 2 (volume.restrict U)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => pn n x - p x) 2 (volume.restrict U)) atTop (𝓝 0)) :
    Tendsto (fun n => mk (hn n)) atTop (𝓝 (mk h)) := by
  have a := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' un (fun n => (hn n).memLp) u h.memLp).2 h1
  have b := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' pn (fun n => (hn n).gradMemLp) p
    h.gradMemLp).2 h2
  exact tendsto_subtype_rng.2
    (((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (a.prodMk_nhds b))

end H10Space

end PlanarDrift.DirichletAux
