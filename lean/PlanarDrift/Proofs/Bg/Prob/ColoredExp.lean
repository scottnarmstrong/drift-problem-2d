module

public import PlanarDrift.Statements.Bg.ProbExp
import PlanarDrift.Proofs.Bg.Prob.ExpHolder
import Mathlib.Probability.Independence.Integration

/-! Proof of `PlanarDrift.Bg.ColoredExp.Stmt`, node `b.holder.exp` (§9.2): Hölder's
inequality for the classes and independence in each of them. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PlanarDrift

/-- The integral of a product over a finite set of independent, a.e. measurable functions. -/
private theorem lintegral_finsetProd_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) (Y : ι → Ω → ℝ≥0∞) (hY : iIndepFun Y P)
    (hm : ∀ i, AEMeasurable (Y i) P) :
    ∫⁻ ω, ∏ i ∈ s, Y i ω ∂P = ∏ i ∈ s, ∫⁻ ω, Y i ω ∂P := by
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun s (fun i => (hm i).mk (Y i))
    (hY.congr fun i => (hm i).ae_eq_mk) (fun i => (hm i).measurable_mk)
  have h1 : ∀ᵐ ω ∂P, ∀ i ∈ s, Y i ω = (hm i).mk (Y i) ω :=
    (Filter.eventually_all_finset s).2 fun i _ => (hm i).ae_eq_mk
  have h2 : ∫⁻ ω, ∏ i ∈ s, Y i ω ∂P = ∫⁻ ω, ∏ i ∈ s, (hm i).mk (Y i) ω ∂P :=
    lintegral_congr_ae (h1.mono fun ω hω => Finset.prod_congr rfl hω)
  rw [h2, h]
  exact Finset.prod_congr rfl fun i _ => lintegral_congr_ae (hm i).ae_eq_mk.symm

theorem Bg.ColoredExp.proof : Bg.ColoredExp.Stmt := by
  intro Ω ι κ _ _ _ P _ s color X hX hind
  classical
  set K : ℝ := (Fintype.card κ : ℝ) with hK
  have hK0 : 0 < K := by
    rw [hK]
    exact_mod_cast Fintype.card_pos
  set m : ι → ℝ≥0∞ := fun i => ∫⁻ ω, ENNReal.ofReal (Real.exp (K * X i ω)) ∂P with hm
  set S : κ → Ω → ℝ := fun c ω => ∑ i ∈ s with color i = c, X i ω with hS
  have hsum : ∀ ω, ∑ i ∈ s, X i ω = ∑ c, S c ω := fun ω =>
    (Finset.sum_fiberwise s color fun i => X i ω).symm
  have hclass : ∀ c, ∫⁻ ω, ENNReal.ofReal (Real.exp (S c ω / (1 / K))) ∂P =
      ∏ i ∈ s with color i = c, m i := by
    intro c
    set t : Finset {i // color i = c} := s.subtype fun i => color i = c with ht
    set Y : {i // color i = c} → Ω → ℝ≥0∞ :=
      fun i ω => ENNReal.ofReal (Real.exp (K * X i ω)) with hY
    have hYm : ∀ i, AEMeasurable (Y i) P := fun i =>
      ((hX i).const_mul K).exp.ennreal_ofReal
    have hYi : iIndepFun Y P :=
      (hind c).comp (fun _ x => ENNReal.ofReal (Real.exp (K * x))) fun _ => by fun_prop
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (S c ω / (1 / K))) = ∏ i ∈ t, Y i ω := by
      intro ω
      rw [ht, Finset.prod_subtype_eq_prod_filter (f := fun i =>
          ENNReal.ofReal (Real.exp (K * X i ω))),
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
        ← Finset.mul_sum, div_div_eq_mul_div, div_one, mul_comm]
    rw [lintegral_congr hpt, lintegral_finsetProd_of_iIndepFun t Y hYi hYm, ht]
    exact Finset.prod_subtype_eq_prod_filter (f := m) (s := s) (p := fun i => color i = c)
  have hH := Bg.ExpHolder.proof Ω κ P Finset.univ S (fun _ => 1 / K)
    (fun c _ => Finset.aemeasurable_fun_sum _ fun i _ => hX i)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hK, mul_one_div_cancel hK0.ne'])
  rw [lintegral_congr fun ω => by rw [hsum ω]]
  refine hH.trans_eq ?_
  simp only [hclass]
  rw [← Finset.prod_fiberwise s color fun i => m i ^ (1 / K)]
  exact Finset.prod_congr rfl fun c _ =>
    (ENNReal.prod_rpow_of_nonneg (by positivity)).symm

end PlanarDrift
