module

public import PlanarDrift.Defs.FlowChain

/-! Sums over the positions along a tree (§7.5), for Lemma 7.8: the sum over all
configurations with a fixed root of a product over the edges of a rooted tree is at most the
product of the sums over the edges. -/

public section

open Set
open scoped ENNReal

namespace PlanarDrift.FlowClusters

/-- The sum over a finite power of a product of functions of the coordinates. -/
theorem tsum_pi_prod {X : Type*} (ι : Type*) [Fintype ι] : ∀ f : ι → X → ℝ≥0∞,
    ∑' y : ι → X, ∏ i, f i (y i) = ∏ i, ∑' x, f i x := by
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ f : ι → X → ℝ≥0∞,
    ∑' y : ι → X, ∏ i, f i (y i) = ∏ i, ∑' x, f i x) ?_ ?_ ?_ ι
  · intro α β _ e ih f
    let _ := Fintype.ofEquiv β e.symm
    rw [← (Equiv.arrowCongr e (Equiv.refl X)).tsum_eq, ← e.prod_comp, ← ih]
    refine tsum_congr fun y => ?_
    rw [← e.prod_comp]
    simp
  · intro f; simp
  · intro α _ ih f
    rw [← (Equiv.piOptionEquivProd (β := fun _ : Option α => X)).symm.tsum_eq,
      ENNReal.tsum_prod', Fintype.prod_option, ← ih, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [Fintype.prod_option]
    rfl

/-- The function `p` gives the parent of every vertex other than the root `r` of a rooted tree. -/
@[expose] def IsTree {ι : Type*} (r : ι) (p : ι → ι) : Prop :=
  p r = r ∧ ∃ d : ι → ℕ, ∀ i ≠ r, d (p i) < d i

/-- The sum over the configurations `Z q`, with the root at `0`, of a product over the edges. -/
theorem tsum_tree_le {P ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι} {p : ι → ι}
    (hp : IsTree r p) (Z : P → ι → Fin 2 → ℤ) (hZ : Function.Injective Z) (h0 : ∀ q, Z q r = 0)
    (f : ι → (Fin 2 → ℤ) → ℝ≥0∞) :
    ∑' q, ∏ i ∈ Finset.univ.erase r, f i (Z q i - Z q (p i)) ≤
      ∏ i ∈ Finset.univ.erase r, ∑' x, f i x := by
  obtain ⟨hr, d, hd⟩ := hp
  set g : ι → (Fin 2 → ℤ) → ℝ≥0∞ := Function.update f r (Pi.single 0 1) with hg
  have hinj : Function.Injective fun q i => Z q i - Z q (p i) := by
    intro q q' h
    refine hZ (funext fun i => ?_)
    have key : ∀ n i, d i ≤ n → Z q i = Z q' i := by
      intro n
      induction n with
      | zero =>
        intro i hi
        by_cases hir : i = r
        · rw [hir, h0, h0]
        · exact absurd (hd i hir) (by omega)
      | succ n ih =>
        intro i hi
        by_cases hir : i = r
        · rw [hir, h0, h0]
        · have h1 := congrFun h i
          simp only [ih (p i) (by have := hd i hir; omega)] at h1
          exact sub_left_injective h1
    exact key _ i le_rfl
  have e1 : ∀ q, ∏ i ∈ Finset.univ.erase r, f i (Z q i - Z q (p i)) =
      ∏ i, g i (Z q i - Z q (p i)) := fun q => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), hr]
    simp only [hg, Function.update_self, sub_self, Pi.single_eq_same, one_mul]
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  calc ∑' q, ∏ i ∈ Finset.univ.erase r, f i (Z q i - Z q (p i))
      = ∑' q, (fun y : ι → Fin 2 → ℤ => ∏ i, g i (y i)) fun i => Z q i - Z q (p i) :=
        tsum_congr e1
    _ ≤ ∑' y : ι → Fin 2 → ℤ, ∏ i, g i (y i) := 
        ENNReal.tsum_comp_le_tsum_of_injective hinj fun y => ∏ i, g i (y i)
    _ = ∏ i, ∑' x, g i x := tsum_pi_prod ι g
    _ = _ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      have : ∑' x, g r x = 1 := by
        simp only [hg, Function.update_self]
        exact tsum_pi_single 0 1
      rw [this, one_mul]
      exact Finset.prod_congr rfl fun i hi => by
        simp only [hg, Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- A product over the bonds of a graph is at most the product over some edges of a rooted tree, if
the factors are at most one. The bond number `b` joins `u b` and `v b`. -/
theorem prod_bonds_le {B ι : Type*} [Fintype B] {r : ι} {p : ι → ι} (hp : IsTree r p)
    (u v : B → ι) (W : ι → ι → ℝ≥0∞) (hs : ∀ i j, W i j = W j i) (h1 : ∀ i j, W i j ≤ 1)
    (E : Finset ι) (hE : ∀ i ∈ E, i ≠ r ∧
      ∃ b, (u b = i ∧ v b = p i) ∨ (v b = i ∧ u b = p i)) :
    ∏ b, W (u b) (v b) ≤ ∏ i ∈ E, W i (p i) := by
  classical
  obtain ⟨-, d, hd⟩ := hp
  rcases isEmpty_or_nonempty B with hB | hB
  · have : E = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => hB.elim (hE i hi).2.choose
    simp [this]
  choose! hr φ hφ using hE
  have hinj : Set.InjOn φ (E : Set ι) := by
    intro i hi j hj hij
    have h2 := hφ i hi
    have h3 := hφ j hj
    rw [← hij] at h3
    have h4 := hd i (hr i hi)
    have h5 := hd j (hr j hj)
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h3 with ⟨a', b'⟩ | ⟨a', b'⟩
    · exact a.symm.trans a'
    · rw [← (a'.symm.trans b : j = p i)] at h4
      rw [← (a.symm.trans b' : i = p j)] at h5
      omega
    · rw [← (a'.symm.trans b : j = p i)] at h4
      rw [← (a.symm.trans b' : i = p j)] at h5
      omega
    · exact a.symm.trans a'
  calc ∏ b, W (u b) (v b) ≤ ∏ b ∈ E.image φ, W (u b) (v b) :=
        Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _) fun _ _ _ => h1 _ _
    _ = ∏ i ∈ E, W (u (φ i)) (v (φ i)) := Finset.prod_image hinj
    _ = ∏ i ∈ E, W i (p i) := Finset.prod_congr rfl fun i hi => by
        rcases hφ i hi with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
        · rw [a, b, hs]

end PlanarDrift.FlowClusters
