module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences

/-! Suprema over solutions as functions of the drift (`u.model.sup`; §1.8, §4.4). `X` is the
space of drifts, or its product with centers and parameters. A supremum over positive solutions is
upper semicontinuous, hence Borel, if solutions for converging drifts have converging subsequences
(`Model.PositiveCompact`). A supremum of quotients of continuous functions is lower semicontinuous
if it depends only on the data, and not on the drift, whether a denominator vanishes. -/

public section

open Filter Topology Set

namespace PlanarDrift

theorem upperSemicontinuous_sSup_of_compact {X W : Type*} [TopologicalSpace X] [SequentialSpace X]
    (S : X → Set W) (Φ : X → W → ℝ) (hne : ∀ x, (S x).Nonempty)
    (hbd : ∀ x, BddAbove (Φ x '' S x))
    (hc : ∀ x, ∀ u : ℕ → X, ∀ w : ℕ → W, (∀ n, w n ∈ S (u n)) → Tendsto u atTop (𝓝 x) →
      ∃ v ∈ S x, ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n => Φ (u (k n)) (w (k n))) atTop (𝓝 (Φ x v))) :
    UpperSemicontinuous fun x => sSup (Φ x '' S x) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro a
  refine IsSeqClosed.isClosed fun u x hu hx => ?_
  have h1 : ∀ n : ℕ, ∃ w ∈ S (u n), a - 1 / ((n : ℝ) + 1) < Φ (u n) w := fun n => by
    have h2 : a - 1 / ((n : ℝ) + 1) < sSup (Φ (u n) '' S (u n)) :=
      lt_of_lt_of_le (sub_lt_self _ (by positivity)) (hu n)
    obtain ⟨_, ⟨w, hw, rfl⟩, h3⟩ := exists_lt_of_lt_csSup ((hne (u n)).image _) h2
    exact ⟨w, hw, h3⟩
  choose w hw hwa using h1
  obtain ⟨v, hv, k, hk, hlim⟩ := hc x u w hw hx
  have t : Tendsto (fun n : ℕ => a - 1 / ((k n : ℝ) + 1)) atTop (𝓝 (a - 0)) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk.tendsto_atTop).const_sub a
  rw [sub_zero] at t
  exact (le_of_tendsto_of_tendsto' t hlim fun n => (hwa (k n)).le).trans
    (le_csSup (hbd x) ⟨v, hv, rfl⟩)

end PlanarDrift
