module

public import PlanarDrift.Proofs.Bg.FracNorms.Embedding
public import PlanarDrift.Proofs.Bg.Hoelder.H1Lp
public import PlanarDrift.Proofs.Bg.Hoelder.InteriorHolder
public import PlanarDrift.Proofs.Elliptic.Interior.Tools
public import PlanarDrift.Proofs.Elliptic.Restrict
public import PlanarDrift.Statements.Elliptic.Interior

/-! `TK.ContinuousVersion`, §6.4: solutions of (6.5) have a continuous version. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

open Norms InteriorAux

/-- §6.4, from the interior Hölder estimate and the embeddings; `21/10 < 20/9`. -/
theorem TK.ContinuousVersion.proof : TK.ContinuousVersion.Stmt := by
  intro z l ρ k e c₁ c₂ c₃ g f p hl hc he hg hf hsol
  have ho := isOpen_openSquare z l
  obtain ⟨M, hM, hb⟩ := hc.bounds
  have hN : 0 < max M 1 := lt_max_of_lt_left hM
  obtain ⟨α, C, -, -, h⟩ := Bg.InteriorHolder.proof (max M 1)⁻¹ (21 / 10) (inv_pos.2 hN)
    (inv_le_one_of_one_le₀ (le_max_right _ _)) (by norm_num)
  obtain ⟨C₁, hF⟩ := Bg.FracLp.proof (1 / 10) (21 / 10) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hS⟩ := Bg.H1Lp.proof (21 / 10) (by norm_num)
  obtain ⟨hec, B, heB⟩ := holderNorm_regular hl (by norm_num) he
  -- `g` is in `L^P`
  have hg2 := NormsGrid.memLp_of_posNorm_ne_top hl hg
  have hgP : MemLp g (ENNReal.ofReal (21 / 10)) (volume.restrict (openSquare z l)) := by
    refine (memLp_squareMeasure_iff hl).1 ?_
    exact ((hF z l hl).1 (by norm_num) g hg2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.lt_top)
  -- the data are square integrable in the squares inside
  have hdata : ∀ z' l', closure (openSquare z' l') ⊆ openSquare z l →
      MemLp (fun x => (c₁ * f x) • e x + g x) (ENNReal.ofReal (21 / 10))
        (volume.restrict (openSquare z' l')) ∧
      MemLp (fun x => c₂ * ⟪e x, p x⟫ + c₃ * f x) 2 (volume.restrict (openSquare z' l')) := by
    intro z' l' hz
    rcases le_or_gt l' 0 with hl' | hl'
    · have : openSquare z' l' = ∅ := by
        ext x
        simp only [openSquare, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
        exact ⟨0, (by linarith : l' / 2 ≤ 0).trans (abs_nonneg _)⟩
      rw [this, Measure.restrict_empty]
      exact ⟨memLp_measure_zero, memLp_measure_zero⟩
    have hsub : openSquare z' l' ⊆ openSquare z l := subset_closure.trans hz
    have hm := (isOpen_openSquare z' l').measurableSet
    have hf' := hf z' l' hz
    have hem : AEStronglyMeasurable e (volume.restrict (openSquare z' l')) :=
      (hec.mono hsub).aestronglyMeasurable hm
    have hfP : MemLp f (ENNReal.ofReal (21 / 10)) (volume.restrict (openSquare z' l')) := by
      have h1 : MemLp (fun x => f x - ⨍ y in openSquare z' l', f y) (ENNReal.ofReal (21 / 10))
          (volume.restrict (openSquare z' l')) :=
        (hS z' l' f p hl' hf').trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf'.gradMemLp)
      have h2 := h1.add (memLp_const (⨍ y in openSquare z' l', f y))
      refine h2.congr_norm hf'.memLp.aestronglyMeasurable (.of_forall fun x => by simp)
    constructor
    · refine MemLp.add ?_ (hgP.mono_measure (Measure.restrict_mono hsub le_rfl))
      refine hfP.of_le_mul (c := |c₁| * B)
        ((hf'.memLp.aestronglyMeasurable.const_mul c₁).smul hem)
        (ae_restrict_of_forall_mem hm fun x hx => ?_)
      rw [norm_smul, norm_mul, Real.norm_eq_abs c₁]
      calc |c₁| * ‖f x‖ * ‖e x‖ ≤ |c₁| * ‖f x‖ * B := by gcongr; exact heB x (hsub hx)
        _ = _ := by ring
    · refine MemLp.add ?_ (hf'.memLp.const_mul c₃)
      refine hf'.gradMemLp.of_le_mul (c := |c₂| * B)
        ((hem.inner hf'.gradMemLp.aestronglyMeasurable).const_mul c₂)
        (ae_restrict_of_forall_mem hm fun x hx => ?_)
      rw [norm_mul, Real.norm_eq_abs c₂, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (heB x (hsub hx)) (norm_nonneg _)
  obtain ⟨v, hv, hvf, -⟩ := h (openSquare z l) ρ k f _ p _ ho hc (hb.mono fun x hx => by
      rw [inv_inv]
      exact ⟨(inv_anti₀ hM (le_max_left _ _)).trans hx.1, hx.2.1.trans (le_max_left _ _),
        hx.2.2.trans (le_max_left _ _)⟩) hf hdata hsol
  exact ⟨v, hv, hvf⟩

end PlanarDrift
