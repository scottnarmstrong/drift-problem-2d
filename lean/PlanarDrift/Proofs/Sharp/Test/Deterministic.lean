module

public import PlanarDrift.Statements.Sharp.TestFlux
import PlanarDrift.Proofs.Bg.Dirichlet.Dirichlet
import PlanarDrift.Proofs.Bg.Spaces.Local
import PlanarDrift.Proofs.Excess.FluxDefect.Form

/-! Section 13, Lemma 13.1: Steps 1 and 2 for one realization (`Sharp.Test.Deterministic`), from
(13.3), the sum over the tiles and the corrected flux defects, §13.1. -/

public section

open MeasureTheory Set
open scoped ENNReal Gradient Laplacian RealInnerProductSpace

namespace PlanarDrift

theorem Sharp.Test.Deterministic.proof_of (h1 : Sharp.Test.Split.Stmt)
    (h2 : Sharp.Test.TileFlux.Stmt) (h3 : Sharp.Test.CorrectedSum.Stmt) :
    Sharp.Test.Deterministic.Stmt := by
  intro V φ L₀ C₁ hV hL₀ hVL hC₁ hφ
  have hφ' : IsTest (openSquare 0 L₀) φ := ⟨hφ.contDiff, hφ.compact, hφ.support.trans hVL⟩
  obtain ⟨K₁, hK₁, h1⟩ := h1 V φ L₀ hV hL₀ hVL hφ
  obtain ⟨K₂, hK₂, h2⟩ := h2 φ L₀ C₁ hL₀ hC₁ hφ'
  obtain ⟨K₃, hK₃, h3⟩ := h3 φ L₀ C₁ hL₀ hC₁ hφ'
  refine ⟨K₁ + K₂ / C₁ ^ 2 + K₂ + K₃, by positivity, ?_⟩
  intro δ σ h d m β e ρ k hT hL hd hd1 u p hu hsol hun
  have hh0 := hT.h_mem.1
  have hδ0 := hT.δ_mem.1
  have hC₁δ : C₁ * δ ≤ d := by
    refine le_trans ?_ hd
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hh0.le hT.h_mem.2)
  have hd0 : 0 ≤ d := (by positivity : 0 ≤ C₁ * δ).trans hC₁δ
  set L : ℝ := (2 * m + 1) * h with hLd
  have hL0 : 0 < L := by positivity
  have hx : IsH1 (openSquare 0 L) (fun x => x 0) (fun _ => unitX) := by
    have := FluxDefect.isH1_affine 0 L unitX
    simpa [unitX, EuclideanSpace.inner_single_left] using this
  obtain ⟨w, q, hw, hw0, hws, -⟩ := Bg.Dirichlet.proof (openSquare 0 L) ρ k 0
    (Spaces.isOpen_openSquare _ _) (Spaces.isBounded_openSquare _ _) hT.gauge.isCoeff le_rfl _ _ hx
    0 0 MemLp.zero MemLp.zero
  have hws' : IsWeakSol (openSquare 0 L) ρ k 0 0 q := by
    intro ψ hψ
    simpa using hws ψ hψ
  have a1 := h1 L σ d ρ k e hL hT.gauge.isCoeff hT.σ_mem ⟨hd0, hd1⟩ hT.gauge.contDiffOn.continuousOn
    (hT.excess_le.trans (ENNReal.ofReal_le_ofReal hC₁δ))
    (hT.holder.trans (ENNReal.ofReal_le_ofReal hd)) u w p q hu hsol hun hw hws' hw0
  have a2 := h2 δ σ h m β e ρ k hT (hC₁δ.trans hd1) hL w q hw hws' hw0
  have a3 := h3 δ σ h m β e ρ k hT hL
  simp only [FluxDefect.matVec_sub, inner_sub_right, mul_sub, Finset.sum_sub_distrib] at a3
  have hδ2 : δ ^ 2 ≤ d ^ 2 / C₁ ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (by positivity) hC₁δ 2
  have b1 : K₂ * δ ^ 2 ≤ K₂ / C₁ ^ 2 * d ^ 2 := by
    calc _ ≤ K₂ * (d ^ 2 / C₁ ^ 2) := by gcongr
      _ = _ := by ring
  have b2 : 0 ≤ (K₁ + K₂ / C₁ ^ 2) * (h * δ) := by positivity
  have b3 : 0 ≤ (K₂ + K₃) * d ^ 2 := by positivity
  rw [abs_le] at a1 a2 a3 ⊢
  constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, b1, b2, b3]

end PlanarDrift
