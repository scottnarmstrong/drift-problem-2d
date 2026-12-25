module

public import PlanarDrift.Proofs.Bg.Spaces.Facts
public import PlanarDrift.Proofs.Bg.SpacesNew.PosPartLimit

/-! Target `Bg.H10Sandwich`, node `b.h1` (§8.4): a function in `H¹(U)` between zero and a
function in `H¹₀(U)` is in `H¹₀(U)`. -/

public section

open MeasureTheory Filter Topology Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace PlanarDrift

open Spaces

/-- Convergence in `L²` is kept by subtraction from a fixed function. -/
theorem Spaces.tendsto_eLpNorm_const_sub {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (c : α → E) {f : ℕ → α → E} {g : α → E}
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => (c x - f n x) - (c x - g x)) 2 μ) atTop (𝓝 0) := by
  refine h.congr fun n => (eLpNorm_sub_comm (f n) g 2 μ).trans ?_
  congr 1
  funext x
  simp

theorem Bg.H10Sandwich.proof : Bg.H10Sandwich.Stmt := by
  intro U hU a b p q ha hb hab
  set a' : Plane → ℝ := fun x => max (a x) 0 with ha'
  have haa : a =ᵐ[volume.restrict U] a' := hab.mono fun x hx => (max_eq_left hx.1).symm
  have hA : IsH1 U a' p := ha.congr_ae haa (EventuallyEq.refl _ _)
  obtain ⟨φ, hφ, h1, h2⟩ := hb.approx
  have hφ1 : ∀ n, IsH1 U (φ n) (∇ (φ n)) := fun n => (hφ n).isH1 U Subset.rfl
  obtain ⟨ns, -, k1, k2⟩ := hb.toIsH1.exists_tendsto_posPart hU hφ1 h1 h2
  have hd := hA.sub (hb.toIsH1.posPart hU)
  obtain ⟨ms, -, l1, l2⟩ := hd.exists_tendsto_posPart hU
    (fun n => hA.sub ((hφ1 (ns n)).posPart hU)) (tendsto_eLpNorm_const_sub a' k1)
    (tendsto_eLpNorm_const_sub p k2)
  have hlim := hA.sub (hd.posPart hU)
  have h10 := IsH10.of_tendsto (fun n => ((hA.sub ((hA.sub
      ((hφ1 (ns (ms n))).posPart hU)).posPart hU)).isH10_of_compact_support hU
        (hφ (ns (ms n))).compact (hφ (ns (ms n))).support fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx, ha'])) hlim.memLp hlim.gradMemLp
    (tendsto_eLpNorm_const_sub a' l1) (tendsto_eLpNorm_const_sub p l2)
  have e : (a' - fun x => max ((a' - fun x => max (b x) 0) x) 0) =ᵐ[volume.restrict U] a := by
    filter_upwards [hab] with x hx
    have hx1 : a x ≤ max (b x) 0 := hx.2.trans (le_max_left _ _)
    simp only [Pi.sub_apply, ha', max_eq_left hx.1, max_eq_right (sub_nonpos.2 hx1), sub_zero]
  have h4 := h10.congr_ae e (EventuallyEq.refl _ _)
  exact h4.congr_ae (EventuallyEq.refl _ _) (h4.toIsH1.grad_unique hU ha)

end PlanarDrift
