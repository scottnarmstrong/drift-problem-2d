module

public import PlanarDrift.Proofs.Flow.Clusters.Sums
public import PlanarDrift.Proofs.Flow.BlocksMixed.Combi

/-! For `Flow.BlocksMixed.Stmt` (§7.6): the sums over the positions if the points of every block
are close to each other. One point of every block is on a tree of bonds, the others are close to
it (§7.5). -/

public section

open Set
open scoped ENNReal

namespace PlanarDrift.FlowMixed

open FlowClusters

variable {m n : ℕ}

/-- The positions for which the points of every block have distances at most `2ℓ`. -/
@[expose] def closeSet (ℓ : ℕ) (c : Fin (m + 1) → Fin (n + 1)) : Set (Fin m → Fin 2 → ℤ) :=
  {p | ∀ i j, c i = c j → ‖oneZ p i - oneZ p j‖ ≤ 2 * ℓ}

/-- The tree in which the points of a block are joined to its representative. -/
@[expose] def starTree (c : Fin (m + 1) → Fin (n + 1)) (r : Fin (n + 1) → Fin (m + 1))
    (π : Fin (n + 1) → Fin (n + 1)) (i : Fin (m + 1)) : Fin (m + 1) :=
  if i = r (c i) then r (π (c i)) else r (c i)

variable {c : Fin (m + 1) → Fin (n + 1)} {r : Fin (n + 1) → Fin (m + 1)}
  {π : Fin (n + 1) → Fin (n + 1)}

theorem isTree_star (h0 : r 0 = 0) (hr : ∀ k, c (r k) = k) (hπ : IsTree 0 π) :
    IsTree 0 (starTree c r π) := by
  obtain ⟨h1, d, hd⟩ := hπ
  have hc0 : c 0 = 0 := by simpa [h0] using hr 0
  refine ⟨by simp [starTree, hc0, h0, h1],
    fun i => 2 * d (c i) + if i = r (c i) then 0 else 1, fun i hi => ?_⟩
  by_cases h : i = r (c i)
  · have h2 : c i ≠ 0 := fun h3 => hi (by rw [h, h3, h0])
    have h4 := hd _ h2
    rw [starTree, ite_eq_left h]
    beta_reduce
    rw [hr, ite_eq_left rfl, ite_eq_left h]
    omega
  · rw [starTree, ite_eq_right h]
    beta_reduce
    rw [hr, ite_eq_left rfl, ite_eq_right h]
    omega

/-- A product over the representatives. -/
theorem prod_rep (h0 : r 0 = 0) (hr : ∀ k, c (r k) = k) {M : Type*} [CommMonoid M]
    (g : Fin (n + 1) → M) :
    ∏ i ∈ Finset.univ.erase 0, (if i = r (c i) then g (c i) else 1) =
      ∏ k ∈ Finset.univ.erase 0, g k := by
  have hinj : Function.Injective r := Function.LeftInverse.injective hr
  have h1 : (Finset.univ.erase 0).filter (fun i => i = r (c i)) =
      (Finset.univ.erase (0 : Fin (n + 1))).image r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨c i, fun h4 => h2 (by rw [h3, h4, h0]), h3.symm⟩
    · rintro ⟨k, h2, rfl⟩
      exact ⟨fun h3 => h2 (hinj (h3.trans h0.symm)), by rw [hr]⟩
  rw [← Finset.prod_filter, h1, Finset.prod_image fun _ _ _ _ h => hinj h]
  exact Finset.prod_congr rfl fun k _ => by rw [hr]

/-- The sum over the positions with close blocks of a product over a tree of blocks. -/
theorem tsum_star_le {ℓ : ℕ} {N : ℝ≥0∞} (hN : 1 ≤ N) (hnear : ∑' x, near (2 * ℓ) x ≤ N)
    (h0 : r 0 = 0) (hr : ∀ k, c (r k) = k) (hπ : IsTree 0 π)
    (F : Fin (n + 1) → (Fin 2 → ℤ) → ℝ≥0∞) :
    ∑' p : Fin m → Fin 2 → ℤ, (closeSet ℓ c).indicator (fun p =>
        ∏ k ∈ Finset.univ.erase 0, F k (oneZ p (r k) - oneZ p (r (π k)))) p ≤
      N ^ m * ∏ k ∈ Finset.univ.erase 0, ∑' x, F k x := by
  set f : Fin (m + 1) → (Fin 2 → ℤ) → ℝ≥0∞ := fun i =>
    if i = r (c i) then F (c i) else near (2 * ℓ) with hf
  calc _ ≤ ∑' p : Fin m → Fin 2 → ℤ, ∏ i ∈ Finset.univ.erase 0,
        f i (oneZ p i - oneZ p (starTree c r π i)) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        by_cases hp : p ∈ closeSet ℓ c
        · rw [indicator_of_mem hp, ← prod_rep h0 hr]
          refine Finset.prod_le_prod fun i _ => ?_
          by_cases hi : i = r (c i)
          · simp only [hf, starTree]
            rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, ← hi]
          · simp only [hf, starTree]
            rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, near_eq]
            push_cast
            exact hp _ _ (hr _).symm
        · rw [indicator_of_notMem hp]; exact zero_le
    _ ≤ ∏ i ∈ Finset.univ.erase 0, ∑' x, f i x :=
        tsum_tree_le (isTree_star h0 hr hπ) oneZ oneZ_injective (fun _ => rfl) f
    _ ≤ ∏ i ∈ Finset.univ.erase 0, N * (if i = r (c i) then ∑' x, F (c i) x else 1) := by
        refine Finset.prod_le_prod fun i _ => ?_
        by_cases hi : i = r (c i)
        · simp only [hf]
          rw [ite_eq_left hi, ite_eq_left hi]
          exact le_mul_of_one_le_left' hN
        · simp only [hf]
          rw [ite_eq_right hi, ite_eq_right hi, mul_one]
          exact hnear
    _ = _ := by
        rw [Finset.prod_mul_distrib, prod_rep h0 hr fun k => ∑' x, F k x, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel]

end PlanarDrift.FlowMixed
