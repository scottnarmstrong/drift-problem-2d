module

public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Statements.Flow.Main
public import PlanarDrift.Statements.Good.Squares

/-! Section 8, assembly of Lemma 8.3: `ā_r ∈ [1/2, 2]` is Proposition 4.3, §8.1, and the
two bounds of Definition 3.5 are `Good.ProbabilityTail`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

/-- For small `g > 0` one has `g ≤ e⁻¹` and `C g^{3/5} ≤ 1/2`. -/
theorem eventually_small_coupling (C : ℝ) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), g ≤ Real.exp (-1) ∧ C * g ^ (3 / 5 : ℝ) ≤ 1 / 2 := by
  have h1 : ∀ᶠ g in 𝓝 (0 : ℝ), g ≤ Real.exp (-1) := eventually_le_nhds (Real.exp_pos _)
  have h2 : Tendsto (fun g : ℝ => C * g ^ (3 / 5 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (3 / 5 : ℝ) (Or.inr (by norm_num))).tendsto.const_mul
      C
    rwa [Real.zero_rpow (by norm_num), mul_zero] at h
  exact nhdsWithin_le_nhds (h1.and (h2.eventually_le_const (by norm_num)))

/-- Lemma 8.3, §8.1. -/
theorem Good.Probability.proof_of (h : Good.ProbabilityTail.Stmt) (hF : Flow.Running.Stmt) :
    Good.Probability.Stmt := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun μ _ Q hμ => ?_⟩
  have hQ := hμ.nondegenerate
  obtain ⟨CF, P₁, hF⟩ := hF μ Q hμ
  refine ⟨max P₁ 1, fun Cst P hCst hP => ?_⟩
  have hP1 : 1 ≤ P := (le_max_right _ _).trans hP
  obtain ⟨η₁, hη₁, hF⟩ := hF Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨η₂, hη₂, hs⟩ := exists_eta_of_eventually (eventually_small_coupling CF) hQ
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη R hR hI r S δ x hr hrS hδ hδ1 => ?_⟩
  have hη1 : η ∈ Ioc 0 η₁ := ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  have hη2 : η ∈ Ioc 0 η₂ := ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  have hg := coupling_pos hη.1 hQ r
  have hge := (hs η hη2 r).1
  have hr0 : 0 < r := one_pos.trans_le hr.1
  have hS0 : 0 < S := hr0.trans_le hrS
  -- `r ≤ R ≤ g_R^{-1/4} R`
  have hrR : r ≤ coupling η Q R ^ (-(1 / 4) : ℝ) * R := by
    have hgR : coupling η Q R ≤ 1 := (hs η hη2 R).1.trans (by simp)
    exact hr.2.trans (le_mul_of_one_le_left (by linarith)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (coupling_pos hη.1 hQ R) hgR (by norm_num)))
  have hσ : runningDiffusivity μ η r ∈ Icc (1 / 2 : ℝ) 2 := by
    have h1 := abs_le.1 ((hF η hη1 R hR hI r r hr.1 le_rfl hrR).2.2.2.trans (hs η hη2 1).2)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hδ0 : 0 < δ := by
    have : 0 < Real.log (coupling η Q r)⁻¹ := by
      rw [Real.log_inv, neg_pos]
      exact Real.log_neg hg (hge.trans_lt (by simp))
    have : 0 < Cst := by linarith
    have : 0 < P := by linarith
    rw [hδ]
    positivity
  have hsub : {b | ¬IsGoodSquare η (runningDiffusivity μ η r) r δ b x S} ⊆
      {b | ¬IsGoodAt μ η r δ x S b} := fun b hb hgood =>
    hb ⟨hη.1, hr0, hrS, hσ, ⟨hδ0, hδ1⟩, hgood⟩
  exact (measure_mono hsub).trans
    (h μ Q η Cst P R hQ hη.1 hCst hP1 hI r S δ x hr hrS hge hδ hδ1)

end PlanarDrift
