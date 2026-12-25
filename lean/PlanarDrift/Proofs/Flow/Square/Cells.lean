module

public import PlanarDrift.Defs.Flow
public import PlanarDrift.Proofs.Bg.Triadic.Cells
public import PlanarDrift.Proofs.Bg.FracNorms.Divergence

/-! Squares of unit cells (`x.s7.cells`, §7.1): integrals over the cells, and the passage from
Hölder bounds in the cells to a Hölder bound in the large square. The segment between two points is
replaced by a path along the axes with one stop on each line between two cells. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift.FlowSquare

variable {z : Plane} {ℓ : ℕ} {e : Plane → Plane} {δ : ℝ}

/-- One coordinate: two points at distance less than one are in one interval of the partition, or in
two intervals with a common end point between them. -/
private lemma exists_stop {ℓ : ℕ} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) ℓ) (ht : t ∈ Ioo (0 : ℝ) ℓ)
    (h : |s - t| < 1) : ∃ (m : ℝ) (n n' : Fin ℓ),
      s ∈ Icc (n : ℝ) (n + 1) ∧ m ∈ Icc (n : ℝ) (n + 1) ∧
      m ∈ Icc (n' : ℝ) (n' + 1) ∧ t ∈ Icc (n' : ℝ) (n' + 1) ∧ |s - m| ≤ |s - t| ∧
      |m - t| ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · obtain ⟨m, n, n', h1, h2, h3, h4, h5, h6⟩ := this ht hs (by rwa [abs_sub_comm])
      (le_of_not_ge hst)
    refine ⟨m, n', n, h4, h3, h2, h1, ?_, ?_⟩
    · rw [abs_sub_comm s m, abs_sub_comm s t]; exact h6
    · rw [abs_sub_comm m t, abs_sub_comm s t]; exact h5
  have hfl : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs.1.le
  have hfl' : s < ⌊s⌋₊ + 1 := Nat.lt_floor_add_one s
  have hn : ⌊s⌋₊ < ℓ := by exact_mod_cast hfl.trans_lt hs.2
  rw [abs_of_nonpos (by linarith : s - t ≤ 0)] at h ⊢
  by_cases htn : t ≤ ⌊s⌋₊ + 1
  · refine ⟨t, ⟨_, hn⟩, ⟨_, hn⟩, ⟨hfl, hfl'.le⟩, ⟨by simpa using hfl.trans hst, htn⟩,
      ⟨by simpa using hfl.trans hst, htn⟩, ⟨by simpa using hfl.trans hst, htn⟩, ?_, ?_⟩
    · rw [abs_of_nonpos (by linarith)]
    · simpa using hst
  · rw [not_le] at htn
    have hn' : ⌊s⌋₊ + 1 < ℓ := by exact_mod_cast htn.trans ht.2
    refine ⟨⌊s⌋₊ + 1, ⟨_, hn⟩, ⟨_, hn'⟩, ⟨hfl, hfl'.le⟩, ⟨by simp, by simp⟩,
      ⟨by simp, by simp⟩, ⟨by push_cast; exact htn.le, by push_cast; linarith⟩, ?_, ?_⟩
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith

/-- The closed cell with index `k`. -/
private lemma mem_closure_cell {k : Fin 2 → Fin ℓ} {x : Plane}
    (hx : ∀ i, x i - (z i - ℓ / 2) ∈ Icc (k i : ℝ) (k i + 1)) :
    x ∈ closure (openSquare (subCentre z ℓ ℓ k) 1) := by
  refine FracNorms.mem_closure_openSquare one_pos fun i => ?_
  have hℓ : (ℓ : ℝ) ≠ 0 := by
    have : 0 < ℓ := lt_of_le_of_lt (Nat.zero_le _) (k i).2
    positivity
  have := hx i
  simp only [subCentre, div_self hℓ]
  rw [abs_le]
  constructor <;> linarith [this.1, this.2]

private lemma closed_cell_bound (he : Continuous e) (hδ : 0 ≤ δ)
    (h : ∀ k : Fin 2 → Fin ℓ, holderNorm (1 / 8) (subCentre z ℓ ℓ k) 1 e ≤ ENNReal.ofReal δ)
    {k : Fin 2 → Fin ℓ} {x y : Plane}
    (hx : ∀ i, x i - (z i - ℓ / 2) ∈ Icc (k i : ℝ) (k i + 1))
    (hy : ∀ i, y i - (z i - ℓ / 2) ∈ Icc (k i : ℝ) (k i + 1)) :
    ‖e x‖ ≤ δ ∧ ‖e x - e y‖ ≤ δ * ‖x - y‖ ^ (1 / 8 : ℝ) := by
  obtain ⟨h1, h2⟩ := Norms.holderNorm_bounds one_pos hδ (h k)
  constructor
  · have hc : IsClosed {x : Plane | ‖e x‖ ≤ δ} := isClosed_le he.norm continuous_const
    exact hc.closure_subset_iff.2 h1 (mem_closure_cell hx)
  · have hc : Continuous (Function.uncurry fun a b : Plane =>
        δ * ‖a - b‖ ^ (1 / 8 : ℝ) - ‖e a - e b‖) := by
      refine Continuous.sub (continuous_const.mul ?_) ?_
      · exact (continuous_fst.sub continuous_snd).norm.rpow_const fun _ => .inr (by norm_num)
      · exact ((he.comp continuous_fst).sub (he.comp continuous_snd)).norm
    have := map_mem_closure₂ hc (mem_closure_cell hx) (mem_closure_cell hy) (u := Ici (0 : ℝ))
      fun a ha b hb => sub_nonneg.2 (by simpa using h2 a ha b hb)
    rw [isClosed_Ici.closure_eq] at this
    exact sub_nonneg.1 this

private lemma mem_Ioo_of_mem {x : Plane} (hx : x ∈ openSquare z ℓ) (i : Fin 2) :
    x i - (z i - ℓ / 2) ∈ Ioo (0 : ℝ) ℓ := by
  have := abs_lt.1 (hx i)
  constructor <;> linarith [this.1, this.2]

/-- `x.s7.cells`: Hölder bounds in the cells give a Hölder bound in the square, with a constant
which does not depend on the number of the cells. -/
theorem holder_of_cells (he : Continuous e) (hδ : 0 ≤ δ)
    (h : ∀ k : Fin 2 → Fin ℓ, holderNorm (1 / 8) (subCentre z ℓ ℓ k) 1 e ≤ ENNReal.ofReal δ) :
    (∀ x ∈ openSquare z ℓ, ‖e x‖ ≤ δ) ∧ ∀ x ∈ openSquare z ℓ, ∀ y ∈ openSquare z ℓ,
      ‖e x - e y‖ ≤ 4 * δ * ‖x - y‖ ^ (1 / 8 : ℝ) := by
  have hsup : ∀ x ∈ openSquare z ℓ, ‖e x‖ ≤ δ := by
    intro x hx
    have h0 := fun i => exists_stop (mem_Ioo_of_mem hx i) (mem_Ioo_of_mem hx i) (by simp)
    choose m n n' h1 _ _ _ _ _ using h0
    exact (closed_cell_bound he hδ h h1 h1).1
  refine ⟨hsup, fun x hx y hy => ?_⟩
  have hco : ∀ i, |x i - y i| ≤ ‖x - y‖ := fun i => by
    simpa using PiLp.norm_apply_le (x - y) i
  by_cases hb : ∀ i, |x i - y i| < 1
  · have h0 := fun i => exists_stop (mem_Ioo_of_mem hx i) (mem_Ioo_of_mem hy i)
      (by simpa using hb i)
    choose m n n' h1 h2 h3 h4 h5 h6 using h0
    simp only [sub_sub_sub_cancel_right] at h5 h6
    set c : Fin 2 → ℝ := fun i => z i - ℓ / 2 with hc
    -- the four steps
    have step : ∀ (k : Fin 2 → Fin ℓ) (a b a' b' : ℝ), a - c 0 ∈ Icc (k 0 : ℝ) (k 0 + 1) →
        a' - c 0 ∈ Icc (k 0 : ℝ) (k 0 + 1) → b - c 1 ∈ Icc (k 1 : ℝ) (k 1 + 1) →
        b' - c 1 ∈ Icc (k 1 : ℝ) (k 1 + 1) → ‖(!₂[a, b] : Plane) - !₂[a', b']‖ ≤ ‖x - y‖ →
        ‖e !₂[a, b] - e !₂[a', b']‖ ≤ δ * ‖x - y‖ ^ (1 / 8 : ℝ) := by
      intro k a b a' b' ha ha' hb hb' hn
      refine (closed_cell_bound he hδ h (k := k) (Fin.forall_fin_two.2 ⟨ha, hb⟩)
        (Fin.forall_fin_two.2 ⟨ha', hb'⟩)).2.trans ?_
      gcongr
    have n0 : ∀ a a' b : ℝ, ‖(!₂[a, b] : Plane) - !₂[a', b]‖ = |a - a'| := by
      intro a a' b
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
    have n1 : ∀ a b b' : ℝ, ‖(!₂[a, b] : Plane) - !₂[a, b']‖ = |b - b'| := by
      intro a b b'
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
    have hxe : x = !₂[x 0, x 1] := by ext i; fin_cases i <;> rfl
    have hye : y = !₂[y 0, y 1] := by ext i; fin_cases i <;> rfl
    have s1 := step ![n 0, n 1] (x 0) (x 1) (m 0 + c 0) (x 1) (by simpa using h1 0)
      (by simpa using h2 0) (by simpa using h1 1) (by simpa using h1 1)
      (by rw [n0]; exact (by simpa [hc, sub_sub_eq_add_sub, sub_add_eq_sub_sub_swap] using h5 0 :
        |x 0 - (m 0 + c 0)| ≤ |x 0 - y 0|).trans (hco 0))
    have s2 := step ![n' 0, n 1] (m 0 + c 0) (x 1) (y 0) (x 1) (by simpa using h3 0)
      (by simpa using h4 0) (by simpa using h1 1) (by simpa using h1 1)
      (by rw [n0]; exact ((congrArg abs (by simp only [hc]; ring)).le.trans (h6 0)).trans (hco 0))
    have s3 := step ![n' 0, n 1] (y 0) (x 1) (y 0) (m 1 + c 1) (by simpa using h4 0)
      (by simpa using h4 0) (by simpa using h1 1) (by simpa using h2 1)
      (by rw [n1]; exact ((congrArg abs (by simp only [hc]; ring)).le.trans (h5 1)).trans (hco 1))
    have s4 := step ![n' 0, n' 1] (y 0) (m 1 + c 1) (y 0) (y 1) (by simpa using h4 0)
      (by simpa using h4 0) (by simpa using h3 1) (by simpa using h4 1)
      (by rw [n1]; exact ((congrArg abs (by simp only [hc]; ring)).le.trans (h6 1)).trans (hco 1))
    rw [← hxe] at s1
    rw [← hye] at s4
    have := norm_sub_le_norm_sub_add_norm_sub (e x) (e !₂[m 0 + c 0, x 1]) (e y)
    have := norm_sub_le_norm_sub_add_norm_sub (e !₂[m 0 + c 0, x 1]) (e !₂[y 0, x 1]) (e y)
    have := norm_sub_le_norm_sub_add_norm_sub (e !₂[y 0, x 1]) (e !₂[y 0, m 1 + c 1]) (e y)
    linarith
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    have h1 : 1 ≤ ‖x - y‖ ^ (1 / 8 : ℝ) := Real.one_le_rpow (hi.trans (hco i)) (by norm_num)
    calc ‖e x - e y‖ ≤ ‖e x‖ + ‖e y‖ := norm_sub_le _ _
      _ ≤ 4 * δ * 1 := by linarith [hsup x hx, hsup y hy]
      _ ≤ _ := by gcongr

/-- The integral over a square with side `N` is the sum of the integrals over the unit cells. -/
theorem setIntegral_eq_sum_cells {N : ℕ} (hN : 0 < N) {f : Plane → ℝ}
    (hf : IntegrableOn f (openSquare z N)) :
    ∫ x in openSquare z N, f x =
      ∑ k : Fin 2 → Fin N, ∫ x in openSquare (subCentre z N N k) 1, f x := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : (N : ℝ) / N = 1 := div_self hN'.ne'
  have h0 := Triadic.volume_subSquares_compl z hN' hN
  have hs := fun k : Fin 2 → Fin N => Triadic.subSquare_subset z hN'.le k
  have hd := Triadic.pairwise_disjoint_subSquare z hN'.le N
  simp only [e1] at h0 hs hd
  have hae : (⋃ k : Fin 2 → Fin N, openSquare (subCentre z N N k) 1 : Set Plane) =ᵐ[volume]
      openSquare z N :=
    Filter.EventuallyLE.antisymm (iUnion_subset hs).eventuallyLE (ae_le_set.2 h0)
  rw [← setIntegral_congr_set hae, integral_iUnion_fintype
    (fun k => (Norms.isOpen_openSquare _ _).measurableSet) hd fun k => hf.mono_set (hs k)]

end PlanarDrift.FlowSquare

end
