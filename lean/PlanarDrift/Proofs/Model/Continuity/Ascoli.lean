module

public import PlanarDrift.Defs.Basic

/-! The theorem of Arzelà and Ascoli for sequences of functions in an open set, with bounds and
moduli of continuity at each point. Tool for `Model.PositiveCompact` (`u.model.compact`). -/

public section

open Set Filter Topology

namespace PlanarDrift.ModelCont

theorem exists_subseq_locallyUniform {V : Set Plane} {w : ℕ → Plane → ℝ}
    (h1 : ∀ x ∈ V, ∃ C : ℝ, ∀ n, |w n x| ≤ C)
    (h2 : ∀ x ∈ V, ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ y, dist y x < δ → |w n y - w n x| < ε) :
    ∃ (w₀ : Plane → ℝ) (k : ℕ → ℕ), StrictMono k ∧
      TendstoLocallyUniformlyOn (fun n => w (k n)) w₀ atTop V := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · exact ⟨0, id, strictMono_id, fun _ _ x hx => hx.elim⟩
  have : Nonempty V := hV.to_subtype
  let D : ℕ → V := TopologicalSpace.denseSeq V
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq V
  choose C hC using fun i => h1 (D i) (D i).2
  obtain ⟨a, -, k, hk, ha⟩ := (isCompact_univ_pi fun i : ℕ => isCompact_Icc (a := -C i)
    (b := C i)).tendsto_subseq (x := fun n i => w n (D i)) fun n i _ => abs_le.1 (hC i n)
  have ha' (i : ℕ) : Tendsto (fun n => w (k n) (D i)) atTop (𝓝 (a i)) :=
    (tendsto_pi_nhds.1 ha) i
  have key (x : Plane) (hx : x ∈ V) : ∃ c, Tendsto (fun n => w (k n) x) atTop (𝓝 c) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, h3⟩ := h2 x hx (ε / 3) (by positivity)
    obtain ⟨i, hi⟩ := hD.exists_dist_lt ⟨x, hx⟩ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (ha' i).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h4 := h3 (k m) (D i) (by rwa [dist_comm] at hi)
    have h5 := h3 (k n) (D i) (by rwa [dist_comm] at hi)
    have h6 := hN m hm n hn
    rw [Real.dist_eq] at h6 ⊢
    rw [abs_lt] at *
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  choose! w₀ hw using key
  refine ⟨w₀, k, hk, Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x hx => ?_⟩
  obtain ⟨δ, hδ, h3⟩ := h2 x hx (ε / 4) (by positivity)
  refine ⟨Metric.ball x δ ∩ V,
    inter_comm V _ ▸ inter_mem_nhdsWithin V (Metric.ball_mem_nhds x hδ), ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 (hw x hx) (ε / 4) (by positivity)] with n hn y hy
  have h4 : |w₀ y - w₀ x| ≤ ε / 4 :=
    le_of_tendsto ((hw y hy.2).sub (hw x hx)).abs (.of_forall fun n => (h3 (k n) y hy.1).le)
  have h5 := h3 (k n) y hy.1
  rw [Real.dist_eq] at hn ⊢
  rw [abs_le] at h4
  rw [abs_lt] at *
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, hn.1, hn.2]

end PlanarDrift.ModelCont
