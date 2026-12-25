module

public import PlanarDrift.Statements.Residual.Leading
public import PlanarDrift.Statements.Residual.Params

/-! Assembly of Lemma 11.8, §11.4, from its three steps. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace PlanarDrift

/-- Lemma 11.8, §11.4. -/
theorem Residual.Variance.proof_of (h1 : Residual.VarLocal.Stmt) (h2 : Residual.SumCov.Stmt)
    (h3 : Residual.CovTail.Stmt) : Residual.Variance.Stmt := by
  intro ω hω μ _ Q hμ
  obtain ⟨A1, h1⟩ := h1 ω hω μ Q hμ
  obtain ⟨C, A2, h2⟩ := h2 ω hω μ Q hμ
  obtain ⟨A3, h3⟩ := h3 ω hω μ Q hμ
  refine ⟨max C 0 + 2, max A1 (max A2 A3), by positivity, fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  obtain ⟨P1, h1⟩ := h1 A hA.1
  obtain ⟨P2, h2⟩ := h2 A hA.2.1
  obtain ⟨P3, h3⟩ := h3 A hA.2.2
  refine ⟨max P1 (max P2 P3), fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨L1, e1, hL1, he1, h1⟩ := h1 Cst P hCst hP.1
  obtain ⟨L2, e2, hL2, he2, h2⟩ := h2 Cst P hCst hP.2.1
  obtain ⟨L3, e3, hL3, he3, h3⟩ := h3 Cst P hCst hP.2.2
  refine ⟨1, min e1 (min e2 e3), le_rfl, by positivity, ?_⟩
  intro η hη R hR hInd r hr a p hp
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  have h1 := h1 η ⟨hη0, hη.1⟩ R hR hInd r hr p hp
  have h2 := h2 η ⟨hη0, hη.2.1⟩ R hR hInd r hr p hp
  have h3 := h3 η ⟨hη0, hη.2.2⟩ R hR hInd r hr p hp
  refine (h1 h2.1.summable a).trans ?_
  rw [h2.1.tsum_eq]
  set S : Scales := ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩
  have hg : 0 ≤ S.g :=
    (tsum_nonneg fun z => indicator_nonneg (fun _ _ => abs_nonneg _) _).trans h3.2
  have h4 : C * S.g ≤ max C 0 * S.g := by gcongr; exact le_max_left _ _
  have h5 := h2.2.trans h4
  calc _ ≤ (S.n : ℝ) ^ 2 * (max C 0 * S.g + S.g + S.g) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add h5 h3.2) le_rfl) (by positivity)
    _ = _ := by ring

end PlanarDrift
