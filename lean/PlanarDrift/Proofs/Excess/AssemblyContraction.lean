module

public import PlanarDrift.Proofs.Elliptic.CoeffMono
public import PlanarDrift.Statements.Excess.Contraction
public import PlanarDrift.Statements.Bg.Triadic

/-! Assembly of Lemma 12.2 from (12.6) by iteration over the generations `0, m, 2m, …`
(§12.2). -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PlanarDrift

/-! ### Cells of cells -/

lemma cell_subset (hB : Bg.Cells.Stmt) {z : Plane} {l : ℝ} (hl : 0 < l) (i : ℕ)
    (K : Fin 2 → Fin (3 ^ i)) : cell z l i K ⊆ openSquare z l := by
  have := (((hB z l hl).1 (3 ^ i) (by positivity)).2.1 K).1
  simpa [cell] using this

lemma cell_zero (z : Plane) (l : ℝ) (K : Fin 2 → Fin (3 ^ 0)) : cell z l 0 K = openSquare z l := by
  have h : subCentre z l (3 ^ 0) K = z := by
    ext i
    simp [subCentre]; ring
  simp only [cell, h, pow_zero, div_one]

/-- The excess of a cell of generation `i` is at most `3^{i/96}` times that of the square. -/
lemma excess_cell_le (hB : Bg.Cells.Stmt) {z : Plane} {l : ℝ} (hl : 0 < l) (ρ k : Plane → ℝ) (σ : ℝ)
    (i : ℕ) (K : Fin 2 → Fin (3 ^ i)) :
    excess (subCentre z l (3 ^ i) K) (l / 3 ^ i) ρ k σ ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((i : ℝ) / 96)) * excess z l ρ k σ := by
  refine iSup₂_le fun j K' => ?_
  obtain ⟨K'', hK⟩ := ((hB z l hl).2 i j).1 K K'
  rw [hK]
  have h1 : ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℝ) / 96)) = ENNReal.ofReal ((3 : ℝ) ^ ((i : ℝ) / 96)) *
      ENNReal.ofReal ((3 : ℝ) ^ (-((i + j : ℕ) : ℝ) / 96)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
    congr 2; push_cast; ring
  rw [h1, mul_assoc]
  gcongr
  exact le_iSup₂ (f := fun (i : ℕ) (K : Fin 2 → Fin (3 ^ i)) =>
    ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 96)) * defect (cell z l i K) ρ k σ) (i + j) K''

/-! ### The iteration -/

/-- The iteration, for one `m` with `C 3^{-m/20} ≤ 3^{-m/30}`; `q = 3^{-m/30+m/96} < 1`. -/
lemma contraction_iterate (hB : Bg.Cells.Stmt) {C : ℝ} {m : ℕ}
    (hblock : ∀ (z : Plane) (l : ℝ), 0 < l → ∀ (ρ k : Plane → ℝ) (σ : ℝ),
      IsCoeff (openSquare z l) ρ k → σ ∈ Icc (1 / 2 : ℝ) 2 →
      excess z l ρ k σ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(3 * m : ℝ))) →
      ∀ E M : ℝ, 0 ≤ E → 0 ≤ M →
        (∀ K, defect (cell z l m K) ρ k σ ≤ ENNReal.ofReal E) →
        (∀ K, OpNormLE (fluxDefect (cell z l m K) ρ k σ) M) →
        defect (openSquare z l) ρ k σ ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(m : ℝ) / 20) * E + C * M))
    (hm : C * (3 : ℝ) ^ (-(m : ℝ) / 20) ≤ (3 : ℝ) ^ (-(m : ℝ) / 30)) {A : ℝ} (hA : 0 ≤ A)
    (hAq : (3 : ℝ) ^ (-(m : ℝ) / 30) * (A * (3 : ℝ) ^ ((m : ℝ) / 96)) +
      C * (3 : ℝ) ^ ((m : ℝ) / 96) ≤ A)
    (ρ k : Plane → ℝ) (σ : ℝ) (hσ : σ ∈ Icc (1 / 2 : ℝ) 2) (N : ℕ) :
    ∀ (z : Plane) (l : ℝ), 0 < l → IsCoeff (openSquare z l) ρ k → ∀ E M : ℝ, 0 ≤ E → 0 ≤ M →
      ENNReal.ofReal ((3 : ℝ) ^ (((m * N : ℕ) : ℝ) / 96)) * excess z l ρ k σ ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-(3 * m : ℝ))) →
      (∀ j ≤ m * N, ∀ K,
        OpNormLE (fluxDefect (cell z l j K) ρ k σ) ((3 : ℝ) ^ ((j : ℝ) / 96) * M)) →
      (∀ K, defect (cell z l (m * N) K) ρ k σ ≤ ENNReal.ofReal E) →
      defect (openSquare z l) ρ k σ ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-((m * N : ℕ) : ℝ) / 30) * E + A * M) := by
  induction N with
  | zero =>
    intro z l _ _ E M _ hM _ _ hE
    have h := hE fun _ => ⟨0, by simp⟩
    change defect (cell z l 0 _) ρ k σ ≤ _ at h
    rw [cell_zero] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    simpa using mul_nonneg hA hM
  | succ N ih =>
    intro z l hl hco E M hE hM hex hflux hdef
    have h3 : (0 : ℝ) < 3 := by norm_num
    have hex1 : excess z l ρ k σ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(3 * m : ℝ))) := by
      refine le_trans ?_ hex
      refine le_mul_of_one_le_left' ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by norm_num) (by positivity))
    set E' := (3 : ℝ) ^ (-((m * N : ℕ) : ℝ) / 30) * E + A * ((3 : ℝ) ^ ((m : ℝ) / 96) * M) with hE'
    have hcell : ∀ K, defect (cell z l m K) ρ k σ ≤ ENNReal.ofReal E' := by
      intro K
      refine ih (subCentre z l (3 ^ m) K) (l / 3 ^ m) (by positivity)
        (hco.mono (cell_subset hB hl m K))
        E _ hE (by positivity) ?_ ?_ ?_
      · refine le_trans (mul_le_mul_right (excess_cell_le hB hl ρ k σ m K) _)
          (le_trans (le_of_eq ?_) hex)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h3]
        congr 3; push_cast; ring
      · intro j hj K'
        obtain ⟨K'', hK⟩ := ((hB z l hl).2 m j).1 K K'
        rw [hK]
        have := hflux (m + j) (by rw [mul_add, mul_one]; omega) K''
        rw [← mul_assoc, ← Real.rpow_add h3]
        convert this using 3; push_cast; ring
      · intro K'
        obtain ⟨K'', hK⟩ := ((hB z l hl).2 m (m * N)).1 K K'
        have e : m + m * N = m * (N + 1) := by ring
        rw [hK]
        revert K''
        rw [e]
        exact fun K'' _ => hdef K''
    refine (hblock z l hl ρ k σ hco hσ hex1 E' _ (by positivity) (by positivity) hcell
      (hflux m (by rw [mul_add, mul_one]; omega))).trans (ENNReal.ofReal_le_ofReal ?_)
    have hE'0 : 0 ≤ E' := by positivity
    calc C * (3 : ℝ) ^ (-(m : ℝ) / 20) * E' + C * ((3 : ℝ) ^ ((m : ℝ) / 96) * M)
        ≤ (3 : ℝ) ^ (-(m : ℝ) / 30) * E' + C * ((3 : ℝ) ^ ((m : ℝ) / 96) * M) := by gcongr
      _ = ((3 : ℝ) ^ (-(m : ℝ) / 30) * (3 : ℝ) ^ (-((m * N : ℕ) : ℝ) / 30)) * E +
          ((3 : ℝ) ^ (-(m : ℝ) / 30) * (A * (3 : ℝ) ^ ((m : ℝ) / 96)) +
            C * (3 : ℝ) ^ ((m : ℝ) / 96)) * M := by rw [hE']; ring
      _ ≤ (3 : ℝ) ^ (-((m * (N + 1) : ℕ) : ℝ) / 30) * E + A * M := by
        gcongr
        rw [← Real.rpow_add h3]
        apply le_of_eq; congr 1; push_cast; ring

/-- **Lemma 12.2** from (12.6). -/
theorem Excess.Contraction.proof_of (hB : Bg.Cells.Stmt) (h : Excess.Block.Stmt) :
    Excess.Contraction.Stmt := by
  obtain ⟨C, hC, h⟩ := h
  have h3 : (0 : ℝ) < 3 := by norm_num
  have ht : Tendsto (fun m : ℕ => (3 : ℝ) ^ ((m : ℝ) * (1 / 60))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num))
  obtain ⟨m, hm0, hmC⟩ := ((eventually_gt_atTop 0).and (ht.eventually_ge_atTop C)).exists
  have hm : C * (3 : ℝ) ^ (-(m : ℝ) / 20) ≤ (3 : ℝ) ^ (-(m : ℝ) / 30) := by
    calc C * (3 : ℝ) ^ (-(m : ℝ) / 20) ≤
          (3 : ℝ) ^ ((m : ℝ) * (1 / 60)) * (3 : ℝ) ^ (-(m : ℝ) / 20) := by
          gcongr
      _ = _ := by rw [← Real.rpow_add h3]; congr 1; ring
  set a := (3 : ℝ) ^ ((m : ℝ) / 96) with ha
  set q := (3 : ℝ) ^ (-(m : ℝ) / 30) * a with hq
  have hq1 : q < 1 := by
    rw [hq, ha, ← Real.rpow_add h3]
    refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
    have : (0 : ℝ) < m := by exact_mod_cast hm0
    linarith
  have ha0 : 0 < a := by positivity
  have hq2 : 0 < 1 - q := by linarith
  set A := C * a / (1 - q) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨m, hm0, (3 : ℝ) ^ (-(3 * m : ℝ)), A, by positivity, hA0, ?_⟩
  rintro z l hl ρ k σ hco hσ n E M ⟨N, rfl⟩ hE hM hex hflux hdef
  refine contraction_iterate hB (fun z l hl ρ k σ hco hσ hex => h z l hl ρ k σ m hco hσ hex) hm
    hA0.le (le_of_eq ?_) ρ k σ hσ N z l hl hco E M hE hM hex hflux hdef
  have : A * (1 - q) = C * a := by rw [hA]; field_simp
  rw [← ha]
  calc _ = A * q + C * a := by rw [hq]; ring
    _ = _ := by rw [← this]; ring

end PlanarDrift
