module

public import PlanarDrift.Proofs.Excess.Contraction.Weights
public import PlanarDrift.Proofs.Bg.Elementary.Cutoff

/-! The cells far from the boundary, in Step 3 of the proof of Lemma 12.2, §12.2: the cutoff
function is one at their centres, and the other cells have a total area of at
most `C t`. For `t ≥ 1/4` all cells are in the second family. Used for `Excess.Block`. -/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.Contraction

/-- The indices of the intervals close to an end. -/
private lemma card_ends_le (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ((Finset.univ.filter fun j : Fin N =>
      (j : ℝ) + 1 / 2 < 2 * x ∨ (N : ℝ) - ((j : ℝ) + 1 / 2) < 2 * x).card : ℝ) ≤ 6 * x := by
  classical
  set M := ⌈2 * x⌉₊ with hM
  have hM1 : 2 * x ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < 2 * x + 1 := Nat.ceil_lt_add_one (by linarith)
  have c1 : (Finset.univ.filter fun j : Fin N => (j : ℕ) < M).card ≤ M := by
    rw [← Finset.card_range M]
    refine Finset.card_le_card_of_injOn (fun j => (j : ℕ)) (fun j hj => ?_)
      fun a _ b _ hab => Fin.ext hab
    simpa using hj
  have c2 : (Finset.univ.filter fun j : Fin N => N - 1 - (j : ℕ) < M).card ≤ M := by
    rw [← Finset.card_range M]
    refine Finset.card_le_card_of_injOn (fun j => N - 1 - (j : ℕ)) (fun j hj => ?_)
      fun a _ b _ hab => ?_
    · simpa using hj
    · have h1 := a.2
      have h2 := b.2
      have h3 : N - 1 - (a : ℕ) = N - 1 - (b : ℕ) := hab
      exact Fin.ext (by omega)
  have hsub : (Finset.univ.filter fun j : Fin N =>
      (j : ℝ) + 1 / 2 < 2 * x ∨ (N : ℝ) - ((j : ℝ) + 1 / 2) < 2 * x) ⊆
      (Finset.univ.filter fun j : Fin N => (j : ℕ) < M) ∪
        Finset.univ.filter fun j : Fin N => N - 1 - (j : ℕ) < M := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
    rcases hj with h | h
    · left
      have : (j : ℝ) < M := by linarith
      exact_mod_cast this
    · right
      have h1 : (N : ℝ) < M + j + 1 := by linarith
      have h2 : N < M + j + 1 := by exact_mod_cast h1
      have := j.2
      omega
  have h := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add c1 c2))
  have h' : ((Finset.univ.filter fun j : Fin N =>
      (j : ℝ) + 1 / 2 < 2 * x ∨ (N : ℝ) - ((j : ℝ) + 1 / 2) < 2 * x).card : ℝ) ≤ M + M := by
    exact_mod_cast h
  linarith

/-- A family of cells whose complement is small, and a cutoff function which is one at the centres
of the cells of the family, unless the family is empty. -/
theorem exists_good_cells : ∃ A : ℝ, ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (m : ℕ) (t : ℝ),
    t ∈ Ioc (0 : ℝ) 1 → ((3 : ℝ) ^ m)⁻¹ ≤ t →
    ∃ G : Finset (Fin 2 → Fin (3 ^ m)), ((Gᶜ).card : ℝ) ≤ 12 * t * 9 ^ m ∧
      (G = ∅ ∨ ∃ θ, IsCellCutoff z l t A θ ∧ ∀ K ∈ G, θ (subCentre z l (3 ^ m) K) = 1) := by
  classical
  obtain ⟨C, HC⟩ := Bg.Cutoff.proof
  refine ⟨|C 1| + |C 2|, fun z l hl m t ht hm => ?_⟩
  have ht0 := ht.1
  rcases le_or_gt (1 / 4) t with h4 | h4
  · refine ⟨∅, ?_, Or.inl rfl⟩
    rw [Finset.compl_empty, Finset.card_univ, card_cells]
    have : (0 : ℝ) < 9 ^ m := by positivity
    nlinarith
  obtain ⟨θ, h1, h2, h3, h5⟩ := HC z ((1 - 4 * t) * l) ((1 - 2 * t) * l)
    (mul_nonneg (by linarith) hl.le) (mul_lt_mul_of_pos_right (by linarith) hl)
  have hba : (1 - 2 * t) * l - (1 - 4 * t) * l = 2 * (t * l) := by ring
  rw [hba] at h5
  have hsub : openSquare z ((1 - 2 * t) * l) ⊆ openSquare z l := fun x hx i =>
    (hx i).trans_le (by nlinarith)
  have hθ : IsCellCutoff z l t (|C 1| + |C 2|) θ := by
    refine ⟨h1.mono hsub, h2, fun x hx => ?_, fun x => (h5 1 x).trans ?_, fun x =>
      (h5 2 x).trans ?_⟩
    · by_contra h; exact hx (h1.eq_zero_of_notMem h)
    · rw [pow_one]
      have : 0 < t * l := by positivity
      exact div_le_div₀ (by positivity) (by linarith [le_abs_self (C 1), abs_nonneg (C 2)]) this
        (by linarith)
    · have : 0 < t * l := by positivity
      exact div_le_div₀ (by positivity) (by linarith [le_abs_self (C 2), abs_nonneg (C 1)])
        (by positivity) (pow_le_pow_left₀ this.le (by linarith) 2)
  set N : ℕ := 3 ^ m with hN
  have hN0 : (0 : ℝ) < N := by rw [hN]; positivity
  have hNt : 1 ≤ t * N := by
    have : ((N : ℕ) : ℝ) = (3 : ℝ) ^ m := by rw [hN]; push_cast; ring
    rw [← this] at hm
    calc (1 : ℝ) = (N : ℝ)⁻¹ * N := (inv_mul_cancel₀ hN0.ne').symm
      _ ≤ t * N := by gcongr
  set S : Finset (Fin N) := Finset.univ.filter fun j : Fin N =>
    (j : ℝ) + 1 / 2 < 2 * (t * N) ∨ (N : ℝ) - ((j : ℝ) + 1 / 2) < 2 * (t * N) with hS
  have hScard : (S.card : ℝ) ≤ 6 * (t * N) := card_ends_le N hNt
  refine ⟨Finset.univ.filter fun K => ∀ i, K i ∉ S, ?_, Or.inr ⟨θ, hθ, fun K hK => ?_⟩⟩
  · have hcov : (Finset.univ.filter fun K : Fin 2 → Fin N => ∀ i, K i ∉ S)ᶜ ⊆
        Fintype.piFinset ![S, Finset.univ] ∪ Fintype.piFinset ![Finset.univ, S] := by
      intro K hK
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        not_not] at hK
      obtain ⟨i, hi⟩ := hK
      simp only [Finset.mem_union, Fintype.mem_piFinset, Fin.forall_fin_two]
      fin_cases i
      · left; simpa using hi
      · right; simpa using hi
    have h := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [Fintype.card_piFinset, Fintype.card_piFinset] at h
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.card_univ,
      Fintype.card_fin] at h
    have h' : (((Finset.univ.filter fun K : Fin 2 → Fin N => ∀ i, K i ∉ S)ᶜ).card : ℝ) ≤
        S.card * N + N * S.card := by exact_mod_cast h
    have e : (9 : ℝ) ^ m = N * N := by
      rw [hN]; push_cast; rw [← mul_pow]; norm_num
    rw [e]
    have := mul_le_mul_of_nonneg_right hScard hN0.le
    refine h'.trans ?_
    linarith
  · refine h3 _ fun i => ?_
    have hKi := (Finset.mem_filter.1 hK).2 i
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hKi
    have e : subCentre z l N K i - z i = l / N * ((K i : ℝ) + 1 / 2 - N / 2) := by
      simp only [subCentre]; field_simp; ring
    have e2 : (1 - 4 * t) * l / 2 = l / N * ((1 - 4 * t) * N / 2) := by field_simp
    rw [e, e2, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by positivity) <;> linarith [hKi.1, hKi.2]

end PlanarDrift.Contraction
