module

public import PlanarDrift.Proofs.Good.AssemblyBasic
public import Mathlib.Analysis.Normed.Module.Connected

/-! Target `Good.Chain.Stmt`, §8.4 (Step 3 of the proof of Theorem 8.9): chains of squares of one
side in a connected open set. `GoodHarnack.exists_chain` gives in addition a side which is as small
as one likes; Step 4 (§8.4) needs this. -/

public section

open Set Filter Metric Topology

namespace PlanarDrift.GoodHarnack

/-- A compact subset of a connected open set lies in a compact connected subset. -/
theorem exists_isCompact_isPreconnected {D K : Set Plane} (hD : IsOpen D) (hDc : IsPreconnected D)
    (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ L : Set Plane, IsCompact L ∧ IsPreconnected L ∧ K ⊆ L ∧ L ⊆ D := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, isCompact_empty, isPreconnected_empty, subset_rfl, empty_subset _⟩
  have hx₀D := hKD hx₀
  have hpath : IsPathConnected D := hD.isConnected_iff_isPathConnected.1 ⟨⟨x₀, hx₀D⟩, hDc⟩
  suffices h : ∃ L : Set Plane, IsCompact L ∧ IsPreconnected L ∧ x₀ ∈ L ∧ K ⊆ L ∧ L ⊆ D by
    obtain ⟨L, h1, h2, -, h3, h4⟩ := h
    exact ⟨L, h1, h2, h3, h4⟩
  refine hK.induction_on (p := fun s => ∃ L : Set Plane, IsCompact L ∧ IsPreconnected L ∧
    x₀ ∈ L ∧ s ⊆ L ∧ L ⊆ D) ?_ ?_ ?_ ?_
  · exact ⟨{x₀}, isCompact_singleton, isPreconnected_singleton, rfl, empty_subset _,
      singleton_subset_iff.2 hx₀D⟩
  · rintro s t hst ⟨L, h1, h2, h3, h4, h5⟩
    exact ⟨L, h1, h2, h3, hst.trans h4, h5⟩
  · rintro s t ⟨L, h1, h2, h3, h4, h5⟩ ⟨M, k1, k2, k3, k4, k5⟩
    exact ⟨L ∪ M, h1.union k1, h2.union x₀ h3 k3 k2, .inl h3, union_subset_union h4 k4,
      union_subset h5 k5⟩
  · intro x hx
    obtain ⟨ε, hε, hεD⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds (hKD hx))
    obtain ⟨γ, hγ⟩ := hpath.joinedIn x₀ hx₀D x (hKD hx)
    refine ⟨closedBall x ε, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hε),
      range γ ∪ closedBall x ε, (isCompact_range γ.continuous).union (isCompact_closedBall x ε),
      (isPreconnected_range γ.continuous).union x ⟨1, γ.target⟩ (mem_closedBall_self hε.le)
        isPreconnected_closedBall, .inl ⟨0, γ.source⟩, subset_union_right,
      union_subset (range_subset_iff.2 hγ) hεD⟩

/-- A square of side `t` lies in the closed ball of radius `t`. -/
theorem closure_openSquare_subset_closedBall (a : Plane) (t : ℝ) (ht : 0 ≤ t) :
    closure (openSquare a t) ⊆ closedBall a t := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨ht, ?_⟩
  have h : ∀ i, ‖(x - a) i‖ ^ 2 ≤ (t / 2) ^ 2 := fun i => by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (hx i).le 2
  nlinarith [h 0, h 1]

/-- A chain of a reflexive relation can be prolonged. -/
private theorem exists_seq_of_reflTransGen {X : Type*} {R : X → X → Prop} {a a' : X}
    (ha' : R a' a') (h : Relation.ReflTransGen R a a') :
    ∀ᶠ m in atTop, ∃ f : ℕ → X, f 0 = a ∧ f m = a' ∧ ∀ i < m, R (f i) (f (i + 1)) := by
  suffices h : ∃ n : ℕ, ∃ f : ℕ → X, f 0 = a ∧ f n = a' ∧ ∀ i < n, R (f i) (f (i + 1)) by
    obtain ⟨n, f, h0, hn, hf⟩ := h
    filter_upwards [eventually_ge_atTop n] with m hm
    refine ⟨fun i => f (min i n), by simpa using h0, by simpa [hm] using hn, fun i _ => ?_⟩
    rcases lt_or_ge i n with hi | hi
    · simpa [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] using hf i hi
    · simpa [min_eq_right hi, min_eq_right (hi.trans i.le_succ), hn] using ha'
  clear ha'
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail c d _ hcd ih =>
    obtain ⟨n, f, h0, hn, hf⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then f i else d, by simpa using h0, by simp, fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | rfl
    · simpa [h.le, Nat.succ_le_of_lt h] using hf i h
    · simpa [hn] using hcd

/-- `Good.Chain.Stmt` with squares of a side `t ≤ t₀`. -/
theorem exists_chain {D K : Set Plane} (hD : IsOpen D) (hDc : IsPreconnected D) (hK : IsCompact K)
    (hKD : K ⊆ D) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ (t : ℝ) (m : ℕ), 0 < t ∧ t ≤ t₀ ∧ ∀ y ∈ K, ∀ y' ∈ K, ∃ a : ℕ → Plane,
      y ∈ openSquare (a 0) (1 / 4 * t) ∧ y' ∈ openSquare (a m) (1 / 4 * t) ∧
      (∀ i ≤ m, closure (openSquare (a i) t) ⊆ D) ∧
      ∀ i < m, (openSquare (a i) (1 / 4 * t) ∩ openSquare (a (i + 1)) (1 / 4 * t)).Nonempty := by
  obtain ⟨L, hL, hLc, hKL, hLD⟩ := exists_isCompact_isPreconnected hD hDc hK hKD
  obtain ⟨ε, hε, hεD⟩ := hL.exists_cthickening_subset_open hD hLD
  set t := min ε t₀ with ht
  have ht0 : 0 < t := lt_min hε ht₀
  have hself : ∀ a : Plane, a ∈ openSquare a (1 / 4 * t) := fun a i => by
    rw [sub_self, abs_zero]
    positivity
  have hsub : ∀ a ∈ L, closure (openSquare a t) ⊆ D := fun a ha =>
    (closure_openSquare_subset_closedBall a t ht0.le).trans <|
      (closedBall_subset_closedBall (min_le_left _ _)).trans <|
        (closedBall_subset_cthickening ha ε).trans hεD
  have hopen : ∀ a, IsOpen (openSquare a (1 / 4 * t)) := fun a => Spaces.isOpen_openSquare _ _
  obtain ⟨F, hFL, hF⟩ := hL.elim_nhds_subcover (fun a => openSquare a (1 / 4 * t))
    fun a _ => (hopen a).mem_nhds (hself a)
  have hcov : ∀ x ∈ L, ∃ a ∈ F, x ∈ openSquare a (1 / 4 * t) := fun x hx => by
    simpa using hF hx
  let R : Plane → Plane → Prop := fun a a' =>
    a ∈ F ∧ a' ∈ F ∧ (openSquare a (1 / 4 * t) ∩ openSquare a' (1 / 4 * t)).Nonempty
  have hconn : ∀ x ∈ L, ∀ y ∈ L, ∀ a ∈ F, x ∈ openSquare a (1 / 4 * t) → ∀ a' ∈ F,
      y ∈ openSquare a' (1 / 4 * t) → Relation.ReflTransGen R a a' := by
    intro x hx y hy
    refine hLc.induction₂' (fun x y => ∀ a ∈ F, x ∈ openSquare a (1 / 4 * t) → ∀ a' ∈ F,
      y ∈ openSquare a' (1 / 4 * t) → Relation.ReflTransGen R a a') ?_ ?_ hx hy
    · intro x hx
      obtain ⟨a₀, ha₀, hxa₀⟩ := hcov x hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hopen a₀).mem_nhds hxa₀)] with y hy
      exact ⟨fun a ha hxa a' ha' hya' => (Relation.ReflTransGen.single ⟨ha, ha₀, x, hxa, hxa₀⟩).tail
          ⟨ha₀, ha', y, hy, hya'⟩,
        fun a ha hya a' ha' hxa' => (Relation.ReflTransGen.single ⟨ha, ha₀, y, hya, hy⟩).tail
          ⟨ha₀, ha', x, hxa₀, hxa'⟩⟩
    · intro x y z _ hy _ h1 h2 a ha hxa a' ha' hza'
      obtain ⟨a₀, ha₀, hya₀⟩ := hcov y hy
      exact (h1 a ha hxa a₀ ha₀ hya₀).trans (h2 a₀ ha₀ hya₀ a' ha' hza')
  have hm : ∀ᶠ m in atTop, ∀ a ∈ F, ∀ a' ∈ F, Relation.ReflTransGen R a a' →
      ∃ f : ℕ → Plane, f 0 = a ∧ f m = a' ∧ ∀ i < m, R (f i) (f (i + 1)) := by
    rw [Filter.eventually_all_finset]
    intro a _
    rw [Filter.eventually_all_finset]
    intro a' ha'
    by_cases h : Relation.ReflTransGen R a a'
    · filter_upwards [exists_seq_of_reflTransGen (R := R) ⟨ha', ha', a', hself a', hself a'⟩ h]
        with m hm _ using hm
    · exact .of_forall fun _ h' => absurd h' h
  obtain ⟨m, hm⟩ := hm.exists
  refine ⟨t, m, ht0, min_le_right _ _, fun y hy y' hy' => ?_⟩
  obtain ⟨a, ha, hya⟩ := hcov y (hKL hy)
  obtain ⟨a', ha', hya'⟩ := hcov y' (hKL hy')
  obtain ⟨f, h0, h1, hf⟩ := hm a ha a' ha' (hconn y (hKL hy) y' (hKL hy') a ha hya a' ha' hya')
  refine ⟨f, by rwa [h0], by rwa [h1], fun i hi => hsub _ (hFL _ ?_), fun i hi => (hf i hi).2.2⟩
  rcases hi.lt_or_eq with h | rfl
  · exact (hf i h).1
  · rwa [h1]

end PlanarDrift.GoodHarnack

namespace PlanarDrift

/-- `Good.Chain.Stmt`, §8.4. -/
theorem Good.Chain.proof : Good.Chain.Stmt := fun _ _ hD hDc hK hKD =>
  GoodHarnack.exists_chain hD hDc hK hKD one_pos

end PlanarDrift
