module

public import PlanarDrift.Proofs.Flow.Clusters.Trees

/-! The spanning tree of the clusters (§7.5): if no cluster has a single element, then the
configuration has a rooted spanning tree whose edges join close points or are bonds, and the number
of the latter plus one is at most half of the number of points. -/

public section

open Set

namespace PlanarDrift.FlowClusters

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem explore (r : ι) (Cl Bd : ι → ι → Prop) (hCl : ∀ i j, Cl i j → Cl j i)
    (hBd : ∀ i j, Bd i j → Bd j i)
    (hconn : ∀ S : Finset ι, r ∈ S → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, Cl i j ∨ Bd i j) :
    ∀ k, k + 1 ≤ Fintype.card ι → ∃ (S E : Finset ι) (p : ι → ι) (d : ι → ℕ), r ∈ S ∧
      S.card = k + 1 ∧ E ⊆ S ∧ r ∉ E ∧ p r = r ∧
      (∀ i ∈ S, i ≠ r → p i ∈ S ∧ d (p i) < d i ∧ (i ∉ E → Cl i (p i)) ∧ (i ∈ E → Bd i (p i))) ∧
      ∀ i ∈ insert r E, ∀ j ∈ insert r E, i ≠ j → ¬Relation.EqvGen Cl i j := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨{r}, ∅, id, fun _ => 0, by simp, by simp, by simp, by simp, rfl, ?_, ?_⟩
    · intro i hi hir; exact absurd (Finset.mem_singleton.1 hi) hir
    · intro i hi j hj hij
      simp only [insert_empty_eq, Finset.mem_singleton] at hi hj
      exact absurd (hi.trans hj.symm) hij
  | succ k ih =>
    intro hk
    obtain ⟨S, E, p, d, hrS, hcard, hES, hrE, hpr, hS, hE⟩ := ih (by omega)
    have hne : S ≠ Finset.univ := fun h => by
      rw [h, Finset.card_univ] at hcard; omega
    have step : ∀ i ∈ S, ∀ j ∉ S, ∀ E' : Finset ι, E' ⊆ insert j E → (∀ i ∈ E, i ∈ E') →
        (j ∉ E' → Cl j i) → (j ∈ E' → Bd j i) →
        ∀ a ∈ insert j S, a ≠ r → Function.update p j i a ∈ insert j S ∧
          Function.update d j (d i + 1) (Function.update p j i a) <
            Function.update d j (d i + 1) a ∧
          (a ∉ E' → Cl a (Function.update p j i a)) ∧
          (a ∈ E' → Bd a (Function.update p j i a)) := by
      intro i hi j hj E' hE1 hE2 h1 h2 a ha har
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      by_cases haj : a = j
      · subst haj
        simp only [Function.update_self, Function.update_of_ne hij]
        exact ⟨Finset.mem_insert_of_mem hi, Nat.lt_succ_self _, h1, h2⟩
      · have haS : a ∈ S := (Finset.mem_insert.1 ha).resolve_left haj
        obtain ⟨q1, q2, q3, q4⟩ := hS a haS har
        have hpj : p a ≠ j := fun h => hj (h ▸ q1)
        simp only [Function.update_of_ne haj, Function.update_of_ne hpj]
        exact ⟨Finset.mem_insert_of_mem q1, q2, fun h => q3 fun h' => h (hE2 a h'),
          fun h => q4 ((Finset.mem_insert.1 (hE1 h)).resolve_left haj)⟩
    by_cases hc : ∃ i ∈ S, ∃ j ∉ S, Cl i j
    · obtain ⟨i, hi, j, hj, hij⟩ := hc
      have hjr : j ≠ r := fun h => hj (h ▸ hrS)
      have hjE : j ∉ E := fun h => hj (hES h)
      refine ⟨insert j S, E, Function.update p j i, Function.update d j (d i + 1),
        Finset.mem_insert_of_mem hrS, by rw [Finset.card_insert_of_notMem hj, hcard],
        hES.trans (Finset.subset_insert _ _), hrE, by rw [Function.update_of_ne hjr.symm, hpr],
        step i hi j hj E (Finset.subset_insert _ _) (fun _ h => h) (fun _ => hCl _ _ hij)
          (fun h => absurd h hjE), hE⟩
    · push Not at hc
      obtain ⟨i, hi, j, hj, hij⟩ := hconn S hrS hne
      have hij := hij.resolve_left (hc i hi j hj)
      have hjr : j ≠ r := fun h => hj (h ▸ hrS)
      have hclosed : ∀ a b, Relation.EqvGen Cl a b → (a ∈ S ↔ b ∈ S) := by
        intro a b h
        induction h with
        | rel a b h =>
          exact ⟨fun ha => by_contra fun hb => hc a ha b hb h,
            fun hb => by_contra fun ha => hc b hb a ha (hCl _ _ h)⟩
        | refl a => exact Iff.rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ h1 h2 => exact h1.trans h2
      have hold : ∀ a ∈ insert r E, a ∈ S := fun a ha => by
        rcases Finset.mem_insert.1 ha with rfl | h
        · exact hrS
        · exact hES h
      refine ⟨insert j S, insert j E, Function.update p j i, Function.update d j (d i + 1),
        Finset.mem_insert_of_mem hrS, by rw [Finset.card_insert_of_notMem hj, hcard],
        Finset.insert_subset_insert _ hES, ?_, by rw [Function.update_of_ne hjr.symm, hpr],
        step i hi j hj _ subset_rfl (fun _ h => Finset.mem_insert_of_mem h)
          (fun h => absurd (Finset.mem_insert_self _ _) h) (fun _ => hBd _ _ hij), ?_⟩
      · rw [Finset.mem_insert, not_or]; exact ⟨hjr.symm, hrE⟩
      · intro a ha b hb hab h
        rw [Finset.insert_comm, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact hab rfl
        · exact hj ((hclosed _ _ h).2 (hold b hb))
        · exact hj ((hclosed _ _ h).1 (hold a ha))
        · exact hE a ha b hb hab h

/-- The spanning tree: `E` is the set of the points whose edge to the parent is a bond. -/
theorem exists_tree (r : ι) (Cl Bd : ι → ι → Prop) (hCl : ∀ i j, Cl i j → Cl j i)
    (hBd : ∀ i j, Bd i j → Bd j i)
    (hconn : ∀ S : Finset ι, r ∈ S → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, Cl i j ∨ Bd i j)
    (hiso : ∀ i, ∃ j ≠ i, Cl i j) : ∃ (p : ι → ι) (E : Finset ι), IsTree r p ∧
      2 * (E.card + 1) ≤ Fintype.card ι ∧ (∀ i ≠ r, i ∉ E → Cl i (p i)) ∧
      ∀ i ∈ E, i ≠ r ∧ Bd i (p i) := by
  have h0 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨r⟩
  obtain ⟨S, E, p, d, -, hcard, -, hrE, hpr, hS, hE⟩ :=
    explore r Cl Bd hCl hBd hconn (Fintype.card ι - 1) (by omega)
  have hSu : S = Finset.univ := (Finset.card_eq_iff_eq_univ S).1 (by omega)
  subst hSu
  have hrne : ∀ i ∈ E, i ≠ r := fun i hi h => hrE (h ▸ hi)
  refine ⟨p, E, ⟨hpr, d, fun i hi => (hS i (Finset.mem_univ _) hi).2.1⟩, ?_,
    fun i hi hiE => (hS i (Finset.mem_univ _) hi).2.2.1 hiE,
    fun i hi => ⟨hrne i hi, (hS i (Finset.mem_univ _) (hrne i hi)).2.2.2 hi⟩⟩
  choose σ hσ1 hσ2 using hiso
  have hinj : Set.InjOn σ (insert r E : Finset ι) := by
    intro i hi j hj hij
    by_contra hne
    refine hE i hi j hj hne ((Relation.EqvGen.rel _ _ (hσ2 i)).trans _ _ _ ?_)
    rw [hij]
    exact (Relation.EqvGen.rel _ _ (hσ2 j)).symm
  have hdis : Disjoint (insert r E) ((insert r E).image σ) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    exact hE i hi _ ha (hσ1 i).symm (Relation.EqvGen.rel _ _ (hσ2 i))
  have h1 := Finset.card_le_univ (insert r E ∪ (insert r E).image σ)
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj,
    Finset.card_insert_of_notMem hrE] at h1
  omega

end PlanarDrift.FlowClusters
