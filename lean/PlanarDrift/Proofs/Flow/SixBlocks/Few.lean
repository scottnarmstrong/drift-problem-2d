module

public import PlanarDrift.Proofs.Flow.SixBlocks.Summable

/-! For `Flow.FiveBlocks.Stmt` and `Flow.SixBlocks.Stmt` (§7.6): the sum of the weights over the
positions with few clusters. The first part uses the construction of `Flow/Clusters/Explore.lean`
and keeps that the roots of the clusters are not equivalent; so the number of the bonds in the tree
is bounded by the number of clusters, and not only by half of the number of points. -/

public section

open Set
open scoped ENNReal

namespace PlanarDrift.FlowClusters

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A spanning tree, where `E` is the set of the points whose edge to the parent is a bond: the root
and the points of `E` are in different clusters. -/
theorem exists_tree_roots (r : ι) (Cl Bd : ι → ι → Prop) (hCl : ∀ i j, Cl i j → Cl j i)
    (hBd : ∀ i j, Bd i j → Bd j i)
    (hconn : ∀ S : Finset ι, r ∈ S → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, Cl i j ∨ Bd i j) :
    ∃ (p : ι → ι) (E : Finset ι), IsTree r p ∧ r ∉ E ∧ (∀ i ≠ r, i ∉ E → Cl i (p i)) ∧
      (∀ i ∈ E, i ≠ r ∧ Bd i (p i)) ∧
      ∀ i ∈ insert r E, ∀ j ∈ insert r E, i ≠ j → ¬Relation.EqvGen Cl i j := by
  have h0 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨r⟩
  obtain ⟨S, E, p, d, -, hcard, -, hrE, hpr, hS, hE⟩ :=
    explore r Cl Bd hCl hBd hconn (Fintype.card ι - 1) (by omega)
  have hSu : S = Finset.univ := (Finset.card_eq_iff_eq_univ S).1 (by omega)
  subst hSu
  have hrne : ∀ i ∈ E, i ≠ r := fun i hi h => hrE (h ▸ hi)
  exact ⟨p, E, ⟨hpr, d, fun i hi => (hS i (Finset.mem_univ _) hi).2.1⟩, hrE,
    fun i hi hiE => (hS i (Finset.mem_univ _) hi).2.2.1 hiE,
    fun i hi => ⟨hrne i hi, (hS i (Finset.mem_univ _) (hrne i hi)).2.2.2 hi⟩, hE⟩

/-- The configuration `z` of a chain has at most `e + 1` clusters. -/
@[expose] def FewClusters {m : ℕ} (ℓ e : ℕ) (z : Fin (m + 1) → Fin 2 → ℤ) : Prop :=
  ∀ E : Finset (Fin (m + 1)), 0 ∉ E → (∀ i ∈ insert 0 E, ∀ j ∈ insert 0 E, i ≠ j →
    ¬Relation.EqvGen (fun i j => ‖z i - z j‖ ≤ ℓ) i j) → E.card ≤ e

/-- The sum of the weights over the positions with at most `e + 1` clusters. -/
theorem exists_sum_few (m e : ℕ) (hm : 1 ≤ m) : ∃ C : ℕ, ∀ (K : ℝ) (ℓ : ℕ), 1 ≤ K → 1 ≤ ℓ →
    ∑' p : Fin m → Fin 2 → ℤ,
      {p | FewClusters ℓ e (Fin.cons 0 p : Fin (m + 1) → Fin 2 → ℤ)}.indicator
        (fun p => ENNReal.ofReal (FlowDiff.chainWeight K ℓ p)) p ≤
      ENNReal.ofReal (C * (ℓ : ℝ) ^ C * K ^ (if e = 0 then 0 else e + 1)) := by
  have hκ : (0 : ℝ) < 1 / 10 := by norm_num
  obtain ⟨a, ha, H⟩ := exists_edge_sums (1 / 10) hκ
  obtain ⟨c, hc⟩ : ∃ c, Nat.card ((Fin (m + 1) → Fin (m + 1)) × Finset (Fin (m + 1))) = c :=
    ⟨_, rfl⟩
  refine ⟨c * (m + 1) * a ^ m + a * m, fun K ℓ hK hℓ => ?_⟩
  have hL : (0 : ℝ) ≤ a * (ℓ : ℝ) ^ a := by positivity
  have HE : EdgeSums (1 / 10) K ℓ (a * (ℓ : ℝ) ^ a) := H K ℓ hK hℓ
  have hw (p : Fin m → Fin 2 → ℤ) : ENNReal.ofReal (FlowDiff.chainWeight K ℓ p) =
      lengthWeight (oneZ p (Fin.last m)) *
        ∏ j : Fin m, bondWeight (1 / 10) K ℓ (oneZ p j.castSucc - oneZ p j.succ) :=
    ofReal_one _ _ _ _
  simp only [hw]
  refine (tsum_le_card_mul _ (fun (s : (Fin (m + 1) → Fin (m + 1)) × Finset (Fin (m + 1))) p =>
    lengthWeight (oneZ p (Fin.last m)) * ∏ i ∈ Finset.univ.erase 0,
      edge (1 / 10) K ℓ s.2 i (oneZ p i - oneZ p (s.1 i)))
    (fun s => IsTree 0 s.1 ∧ 0 ∉ s.2 ∧ s.2.card ≤ e) (fun q hq => ?_)
    (R := (m + 1 : ℕ) * ((a * (ℓ : ℝ) ^ a) ^ m * K ^ (if e = 0 then 0 else e + 1)))
    fun s hs => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have hqQ := Set.mem_of_indicator_ne_zero hq
    rw [Set.indicator_of_mem hqQ]
    obtain ⟨p, E, hp, h0, h1, h2, h3⟩ := exists_tree_roots (0 : Fin (m + 1))
      (fun i j => ‖oneZ q i - oneZ q j‖ ≤ ℓ) (Joined Fin.castSucc Fin.succ)
      (fun i j h => by rwa [norm_sub_rev])
      (fun i j ⟨b, h⟩ => ⟨b, h.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩⟩)
      (fun S hr hS => by
        by_contra hcon
        push Not at hcon
        refine hS (one_connected S hr fun i hi j hij => ?_)
        by_contra hj
        exact (hcon i hi j hj).2 hij)
    exact ⟨(p, E), ⟨hp, h0, hqQ E h0 h3⟩, mul_le_mul_right
      (prod_bondWeight_le hκ hK hp _ _ (oneZ q) h2 h1) _⟩
  · obtain ⟨h1, h2, h3⟩ := hs
    have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    have h4 := tsum_length_edges_le hL hK HE h1 oneZ oneZ_injective (fun _ => rfl) h2
      (Fin.last m) (exists_ne 0) (N := if e = 0 then 0 else e + 1) fun k hk => by
        have := Finset.card_pos.2 ⟨k, hk⟩
        split_ifs
        all_goals omega
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using h4
  · rw [← @Nat.card_eq_fintype_card ((_ → _) × _) _, hc, ← mul_assoc, ← Nat.cast_mul]
    exact absorb hℓ (by omega) (by omega) (by positivity)

end PlanarDrift.FlowClusters
