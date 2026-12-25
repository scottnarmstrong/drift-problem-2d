module

public import PlanarDrift.Proofs.Excess.FluxDefect.Form
import PlanarDrift.Proofs.Elliptic.NormsGrid.Cells

/-! Additivity of the flux defect: target `Excess.FluxDefectSum`, Lemma 12.1 (iv),
§12.1, and the partition of a square into its cells up to a null set. -/

public section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

namespace PlanarDrift

namespace FluxDefect

open Spaces

variable {z : Plane} {l : ℝ} {j : ℕ}

/-! ### The cells -/

theorem mem_cell {K : Fin 2 → Fin (3 ^ j)} {x : Plane} :
    x ∈ cell z l j K ↔ ∀ d, z d - l / 2 + l / 3 ^ j * (K d : ℕ) < x d ∧
      x d < z d - l / 2 + l / 3 ^ j * ((K d : ℕ) + 1) := by
  refine forall_congr' fun d => ?_
  have h : x d - subCentre z l (3 ^ j) K d =
      x d - (z d - l / 2 + l / 3 ^ j * (K d : ℕ)) - l / 3 ^ j / 2 := by
    simp only [subCentre, Nat.cast_pow, Nat.cast_ofNat]; ring
  rw [h, abs_lt, mul_add, mul_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem cell_subset_square (hl : 0 < l) (K : Fin 2 → Fin (3 ^ j)) :
    cell z l j K ⊆ openSquare z l := by
  intro x hx d
  obtain ⟨h1, h2⟩ := mem_cell.1 hx d
  have hs : 0 < l / 3 ^ j := by positivity
  have h3 : ((K d : ℕ) : ℝ) + 1 ≤ 3 ^ j := by exact_mod_cast (K d).2
  have h4 : l / 3 ^ j * 3 ^ j = l := by field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 hs.le
  have h6 : 0 ≤ l / 3 ^ j * (K d : ℕ) := by positivity
  rw [abs_lt]
  constructor <;> linarith

theorem disjoint_cells (hl : 0 < l) {K K' : Fin 2 → Fin (3 ^ j)} (h : K ≠ K') :
    Disjoint (cell z l j K) (cell z l j K') := by
  refine Set.disjoint_left.2 fun x hx hx' => h (funext fun d => Fin.ext ?_)
  have hs : 0 < l / 3 ^ j := by positivity
  have key : ∀ {m n : ℕ}, z d - l / 2 + l / 3 ^ j * m < x d →
      x d < z d - l / 2 + l / 3 ^ j * (n + 1) → m ≤ n := by
    intro m n h1 h2
    have h3 : l / 3 ^ j * m < l / 3 ^ j * (n + 1) := by linarith
    have h4 := lt_of_mul_lt_mul_left h3 hs.le
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)
  exact le_antisymm (key (mem_cell.1 hx d).1 (mem_cell.1 hx' d).2)
    (key (mem_cell.1 hx' d).1 (mem_cell.1 hx d).2)

/-- The lines `x_d = c` are null sets. -/
theorem volume_line (d : Fin 2) (c : ℝ) : volume {x : Plane | x d = c} = 0 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (s := {y : Fin 2 → ℝ | y d = c})
    (measurableSet_eq_fun (measurable_pi_apply d) measurable_const).nullMeasurableSet
  refine h.trans ?_
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) d c

end FluxDefect

open FluxDefect

/-- Lemma 12.1 (iv), §12.1, §12.1. -/
theorem Excess.FluxDefectSum.proof_of (hQ : CG.Quadratic.Stmt) (hSq : CG.Square.Stmt)
    (hSub : CG.Subadditive.Stmt) : Excess.FluxDefectSum.Stmt := by
  intro z l hl ρ k σ hc hσ j E hE
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hs : 0 < l / 3 ^ j := by positivity
  have hcK : ∀ K : Fin 2 → Fin (3 ^ j), IsCoeff (cell z l j K) ρ k :=
    fun K => isCoeff_mono (cell_subset_square hl K) hc
  obtain ⟨B, hBs, hB⟩ := hQ z l ρ k hl hc
  choose A hAs hA using fun K : Fin 2 → Fin (3 ^ j) =>
    hQ (subCentre z l (3 ^ j) K) (l / 3 ^ j) ρ k hs (hcK K)
  set c : ℝ := (9 ^ j : ℝ)⁻¹ with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hcard : c * (Fintype.card (Fin 2 → Fin (3 ^ j)) : ℝ) = 1 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm j, pow_mul,
      hcdef]
    push_cast
    norm_num
  have hc2 : (l / 3 ^ j / l) ^ 2 = c := by
    rw [hcdef, div_div, mul_comm, ← div_div, div_self hl.ne', one_div, inv_pow, ← pow_mul,
      mul_comm j, pow_mul]
    norm_num
  set M : ℝ := c * ∑ K, E K ^ 2 with hM
  have hM0 : 0 ≤ M := mul_nonneg hc0 (Finset.sum_nonneg fun K _ => sq_nonneg _)
  let D : LinearMap.BilinForm ℝ (Plane × Plane) := c • ∑ K, A K - B
  have hD : ∀ v w, D v w = c * ∑ K, A K v w - B v w := fun v w => by
    simp [D, LinearMap.sum_apply]
  have hDs : LinearMap.IsSymm D := ⟨fun v w => by
    simp only [RingHom.id_apply, hD, hBs v w, fun K => hAs K v w]⟩
  have hD0 : ∀ v, 0 ≤ D v v := by
    rintro ⟨p, q⟩
    have h := hSub z l ρ k hl hc _ (subCentre z l (3 ^ j)) (fun _ => l / 3 ^ j) (fun _ => hs)
      (fun K => cell_subset_square hl K) (fun K K' h => disjoint_cells hl h)
      (NormsGrid.volume_diff_cells hl j) p q
    simp only [hc2, ← Finset.mul_sum, hB, hA] at h
    rw [hD]
    linarith
  -- the values of the form at the two vectors
  have hval : ∀ t : ℝ, t = 1 ∨ t = -1 → ∀ p : Plane,
      D (p, (t * σ) • p) (p, (t * σ) • p) ≤ σ * ‖p‖ ^ 2 * M := by
    intro t ht p
    have h1 : 2 * (σ * ‖p‖ ^ 2) ≤ B (p, (t * σ) • p) (p, (t * σ) • p) := by
      have h := (hSq z l ρ k hl hc p ((t * σ) • p)).2
      rw [hB, real_inner_smul_right, real_inner_self_eq_norm_sq, abs_mul, abs_mul,
        abs_of_pos hσ0, abs_of_nonneg (sq_nonneg ‖p‖)] at h
      have : |t| = 1 := by rcases ht with rfl | rfl <;> simp
      rwa [this, one_mul] at h
    have h2 : ∑ K, A K (p, (t * σ) • p) (p, (t * σ) • p) ≤
        ∑ K, (2 + E K ^ 2) * (σ * ‖p‖ ^ 2) := Finset.sum_le_sum fun K _ => by
      rw [← hA]
      exact form_le_of_defect (hA K) hσ0 (hE K).1 (hE K).2 ht p
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    rw [hD]
    have h4 : c * (((Fintype.card (Fin 2 → Fin (3 ^ j)) : ℝ) * 2 + ∑ K, E K ^ 2) *
        (σ * ‖p‖ ^ 2)) = 2 * (σ * ‖p‖ ^ 2) + σ * ‖p‖ ^ 2 * M := by
      rw [hM]
      linear_combination 2 * (σ * ‖p‖ ^ 2) * hcard
    linarith
  intro p
  set r := matVec (fluxDefect (openSquare z l) ρ k σ - c • ∑ K, fluxDefect (cell z l j K) ρ k σ) p
    with hr
  have h1 : ‖r‖ ^ 2 = -(D (p, σ • p) (r, -(σ • r)) / 2) := by
    have e : ⟪r, r⟫ = ⟪r, matVec (fluxDefect (openSquare z l) ρ k σ) p⟫ -
        c * ∑ K, ⟪r, matVec (fluxDefect (cell z l j K) ρ k σ) p⟫ := by
      rw [← inner_sum, ← real_inner_smul_right, ← inner_sub_right, ← matVec_sum, ← matVec_smul,
        ← matVec_sub]
    have e' : ∀ K, ⟪r, matVec (fluxDefect (cell z l j K) ρ k σ) p⟫ =
        A K (p, σ • p) (r, -(σ • r)) / 2 := fun K => (inner_fluxDefect (hAs K) (hA K) σ p r).1
    rw [← real_inner_self_eq_norm_sq, e, (inner_fluxDefect hBs hB σ p r).1, hD,
      Finset.sum_congr rfl fun K _ => e' K,
      ← Finset.sum_div]
    ring
  have h2 := D.apply_sq_le_of_symm hD0 hDs (p, σ • p) (r, -(σ • r))
  have h3 := hval 1 (Or.inl rfl) p
  have h4 := hval (-1) (Or.inr rfl) r
  rw [one_mul] at h3
  rw [neg_one_mul, neg_smul] at h4
  have h5 := h2.trans (mul_le_mul h3 h4 (hD0 _) (by positivity))
  have h6 : |D (p, σ • p) (r, -(σ • r))| ≤ σ * M * ‖p‖ * ‖r‖ :=
    abs_le_of_sq_le_sq (h5.trans_eq (by ring)) (by positivity)
  have h7 := (neg_le_abs _).trans h6
  have h8 : σ * (M * ‖p‖ * ‖r‖) ≤ 2 * (M * ‖p‖ * ‖r‖) := by
    have := hσ.2
    gcongr
  rcases (norm_nonneg r).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  refine le_of_mul_le_mul_right ?_ h0
  nlinarith

end PlanarDrift
