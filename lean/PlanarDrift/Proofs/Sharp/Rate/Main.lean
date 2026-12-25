module

public import PlanarDrift.Proofs.Bg.Basic.Square
public import PlanarDrift.Proofs.Excess.Theorems.Rescale
public import PlanarDrift.Statements.Sharp.Rate

/-! Assembly of `Sharp.Rate`, Theorem C for a law on the space of drifts, §13.3, from the case
of a domain in the unit square, and of `Drift.MainTheorems`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

theorem Sharp.Rate.proof_of (hR : Sharp.RateUnit.Stmt) (hD : Sharp.RateDilate.Stmt)
    (hE : Bg.DilateEigenvalue.Stmt) (hF' : Bg.FirstEigenvalue.Stmt) : Sharp.Rate.Stmt := by
  intro μ hμ Q hQ
  obtain ⟨P₀, hR⟩ := hR μ Q hQ
  refine ⟨P₀, fun Cst P hC hP => ?_⟩
  obtain ⟨η₀, hη₀, hR⟩ := hR Cst P hC hP
  refine ⟨η₀, hη₀, fun η hη hind ahom hh hlim U hU l hl => ?_⟩
  obtain ⟨K, hK, hKU⟩ := Basic.exists_dilation hU.isBounded
  have hK0 : 0 < K := one_pos.trans_le hK
  have hl0 : 0 < l := by
    obtain ⟨F, q, hF, hF0, -⟩ := hl.1
    have hne : U.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      exact hF0 (by simp [h, Filter.EventuallyEq])
    obtain ⟨l', h1, h2, -⟩ := hF' U hU hne
    exact h1.trans_le (h2.2 l hl.1)
  filter_upwards [hR η hη hind ahom hh hlim _ ((Drift.Rescale.proof U K hU.isOpen hK).1 hU) hKU _
    (hE U K l hU.isOpen hK0 hl)] with b hb
  exact hD η b U K l hU.isOpen hK hl0 hb

theorem Drift.MainTheorems.proof_of (hC : Drift.Common.Stmt) (hR : Sharp.Rate.Stmt)
    (hF : Bg.FirstEigenvalue.Stmt) : Drift.MainTheorems.Stmt := by
  intro μ hμ Q hQ
  obtain ⟨Cst, P₁, hCst, hC⟩ := hC μ Q hQ
  obtain ⟨P₂, hR⟩ := hR μ Q hQ
  obtain ⟨η₁, C₀, C, hη₁, ahom, X, h1, h2, h3⟩ := hC (max P₁ P₂) (le_max_left _ _)
  obtain ⟨η₂, hη₂, hR⟩ := hR Cst (max P₁ P₂) hCst (le_max_right _ _)
  have hs : ∀ η ∈ Ioc 0 (min η₁ η₂), η ∈ Ioc 0 η₁ := fun η h =>
    ⟨h.1, h.2.trans (min_le_left _ _)⟩
  refine ⟨min η₁ η₂, C₀, C, lt_min hη₁ hη₂, ahom, X, ⟨fun η h => h1.1 η (hs η h), fun U hU => ?_⟩,
    ⟨fun η h => h2.1 η (hs η h), fun U hU ε hε => ?_⟩, fun η h => (h3 η (hs η h)).2,
    fun U hU hne => ?_⟩
  · exact (h1.2 U hU).imp fun C h η hη => h η (hs η hη)
  · exact (h2.2 U hU ε hε).imp fun C h η hη => h η (hs η hη)
  · obtain ⟨l, hl0, hl, -⟩ := hF U hU hne
    refine ⟨l, hl0, hl, fun η hη => ?_⟩
    obtain ⟨hind, hrun⟩ := h3 η (hs η hη)
    refine hR η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ hind (ahom η)
      (by linarith [(h1.1 η (hs η hη)).1.1]) ?_ U hU l hl
    have h4 := hrun.limit.div_atTop Real.tendsto_log_atTop
    have h5 := h4.add_const (ahom η)
    rw [zero_add] at h5
    refine h5.congr' ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with r hr
    field_simp
    ring

end PlanarDrift
