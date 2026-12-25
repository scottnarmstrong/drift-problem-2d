module

public import PlanarDrift.Proofs.Flow.Space.Basic

/-! For `Flow.Difference.Stmt` and `Flow.Close.Stmt` (§7.7): the functions of data and of
sources, linear almost everywhere, and sources which are given by a function in `H¹`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open PlanarDrift.FlowBonds (fn_outside source_fn_add source_fn_smul)
open PlanarDrift.FlowSpace (ae_square_iff fn_ae fn_ofH1 source_fn_ae)

namespace PlanarDrift.FlowClose

variable {l : ℝ}

theorem ae_of_square {f g : Plane → ℝ} (h : f =ᵐ[volume.restrict (openSquare 0 l)] g)
    (h0 : ∀ x ∉ openSquare 0 l, f x = g x) : f =ᵐ[volume] g := by
  filter_upwards [(ae_restrict_iff' (NormsGrid.measurableSet_openSquare 0 l)).1 h] with x hx
  by_cases hxU : x ∈ openSquare 0 l
  exacts [hx hxU, h0 x hxU]

/-- A function in `H¹` of the square of side three which vanishes outside `(-1,1)²` is a source. -/
theorem exists_source {f : Plane → ℝ} {p : Plane → Plane} (h : IsH1 (openSquare 0 3) f p)
    (h0 : ∀ x ∉ openSquare 0 2, f x = 0) :
    ∃ u : SourceSpace, u.fn =ᵐ[volume] f ∧ ‖u‖ = (funNorm (1 / 10) 0 3 f p).toReal := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have ho : outerPart (LocalSpace.ofH1 h) = 0 := by
    have h1 := LpToLpRestrictCLM_coeFn ℝ (openSquare 0 2)ᶜ (LocalSpace.toLp 3 (LocalSpace.ofH1 h))
    refine Lp.ext ((h1.trans ?_).trans (Lp.coeFn_zero _ _ _).symm)
    refine (ae_restrict_iff' (NormsGrid.measurableSet_openSquare 0 2).compl).2
      ((ae_square_iff h3).2 ?_)
    filter_upwards [fn_ae (LocalSpace.ofH1 h), fn_ofH1 h3 h] with x h2 h3 h4
    rw [← h2, h3, h0 x h4, Pi.zero_apply]
  refine ⟨SourceSpace.ofLocal _ ho,
    (source_fn_ae _).trans (ae_of_square (l := 3) ?_ fun x hx => ?_),
    LocalSpace.norm_ofH1 h⟩
  · exact fn_ofH1 h3 h
  · rw [fn_outside _ hx, h0 x fun h2 => hx fun i => (h2 i).trans (by norm_num)]

theorem source_fn_sub (u v : SourceSpace) : (u - v).fn =ᵐ[volume] fun x => u.fn x - v.fn x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
  filter_upwards [source_fn_add u ((-1 : ℝ) • v), source_fn_smul (-1) v] with x h1 h2
  rw [h1, h2]; ring

end PlanarDrift.FlowClose
