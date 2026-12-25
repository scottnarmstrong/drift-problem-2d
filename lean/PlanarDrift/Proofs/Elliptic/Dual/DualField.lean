module

public import PlanarDrift.Proofs.Bg.Spaces.Local
public import PlanarDrift.Proofs.Elliptic.Dual.Tools
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Averages
public import PlanarDrift.Statements.Elliptic.Dual
public import PlanarDrift.Proofs.Elliptic.Norms.Product

/-! `TK.DualField`, Step 3 of Proposition 6.4, §6.3: the estimates of `TK.OneScale` in all cells
give the estimates in the weak norm, by (6.17). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient RealInnerProductSpace

namespace PlanarDrift

namespace DualAux

open Norms NormsGrid

variable {z : Plane} {l σ E : ℝ} {ρ k : Plane → ℝ}

/-- A solution in a set is a solution in a smaller one. -/
lemma isWeakSol_mono {U V : Set Plane} (hU : MeasurableSet U) (hVU : V ⊆ U) {q : Plane → ℝ}
    {g p : Plane → Plane} (h : IsWeakSol U ρ k g q p) : IsWeakSol V ρ k g q p := fun φ hφ => by
  have h0 : ∀ x ∈ U \ V, φ x = 0 ∧ ∇ φ x = 0 := fun x hx =>
    ⟨hφ.eq_zero_of_notMem hx.2, hφ.gradient_eq_zero_of_notMem hx.2⟩
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hVU fun x hx => by
      simp [(h0 x hx).2],
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hVU fun x hx => by simp [h0 x hx]]
  exact h φ (hφ.mono hVU)

/-- The excess of a cell of generation `i` is at most `3^{i/96}` times that of the square. -/
lemma excess_cell_le (hE : excess z l ρ k σ ≤ ENNReal.ofReal E) (i : ℕ) (K : Idx i) :
    excess (subCentre z l (3 ^ i) K) (l / 3 ^ i) ρ k σ ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((i : ℝ) / 96) * E) := by
  refine iSup₂_le fun j r => ?_
  rw [cell_comb]
  have h := (le_iSup₂ (f := fun (i : ℕ) (K : Fin 2 → Fin (3 ^ i)) =>
    ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 96)) * defect (cell z l i K) ρ k σ) (i + j)
      (comb i j (K, r))).trans hE
  have e : (3 : ℝ) ^ (-(j : ℝ) / 96) =
      (3 : ℝ) ^ ((i : ℝ) / 96) * (3 : ℝ) ^ (-((i + j : ℕ) : ℝ) / 96) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact mul_le_mul_right h _

/-- The energies of the cells. -/
lemma sum_energyNorm_sq (hl : 0 < l) (hc : IsCoeff (openSquare z l) ρ k) {p : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict (openSquare z l))) (i : ℕ) :
    ∑ K : Idx i, energyNorm (cell z l i K) ρ p ^ 2 = energyNorm (openSquare z l) ρ p ^ 2 := by
  rw [energyNorm_sq hc, setIntegral_eq_sum hl i (integrable_inner (hc.memLp_flux hp) hp)]
  exact Finset.sum_congr rfl fun K _ => energyNorm_sq (hc.mono (NormsGrid.cell_subset hl K)) p

/-- The sum over the cells of one generation, §6.3. -/
theorem cell_sum_le (hl : 0 < l) (hc : IsCoeff (openSquare z l) ρ k) {p g H : Plane → Plane}
    (hp : MemLp p 2 (volume.restrict (openSquare z l))) (i : ℕ) {α β Y : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hY : 0 ≤ Y) (hg : ENNReal.ofReal l * fracSemi (1 / 10) z l g ≤ ENNReal.ofReal Y)
    (h : ∀ K : Idx i, ENNReal.ofReal (l / 3 ^ i * ‖⨍ x in cell z l i K, H x‖) ≤
      ENNReal.ofReal (α * energyNorm (cell z l i K) ρ p) + ENNReal.ofReal (β * (l / 3 ^ i)) *
        fracSemi (1 / 10) (subCentre z l (3 ^ i) K) (l / 3 ^ i) g) :
    ENNReal.ofReal l * avgNorm 2 z l (cellMean z l i H) ≤ ENNReal.ofReal
      (2 * (α * energyNorm (openSquare z l) ρ p + β * (3 : ℝ) ^ (-(1 / 10 * i : ℝ)) * Y)) := by
  set ℓ := l / 3 ^ i with hℓ
  have hℓ0 : 0 < ℓ := side_pos hl i
  set Z := energyNorm (openSquare z l) ρ p
  have hZ : 0 ≤ Z := energyNorm_nonneg _ _ _
  set y : ℝ := (3 : ℝ) ^ (-(1 / 10 * i : ℝ))
  have hy : 0 < y := by positivity
  refine le_of_sq_le ?_
  have e1 : ENNReal.ofReal l ^ 2 * ENNReal.ofReal ((9 : ℝ) ^ i)⁻¹ = ENNReal.ofReal ℓ ^ 2 := by
    rw [← ENNReal.ofReal_pow hl.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow hℓ0.le]
    congr 1
    rw [hℓ, div_pow, ← pow_mul, mul_comm i 2, pow_mul]
    norm_num [div_eq_mul_inv]
  rw [mul_pow, TK.CellMeanNorm.proof Plane z l hl i H, ← mul_assoc, e1, Finset.mul_sum]
  have h1 : ∀ K : Idx i, ENNReal.ofReal ℓ ^ 2 * ‖⨍ x in cell z l i K, H x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * α ^ 2) * ENNReal.ofReal (energyNorm (cell z l i K) ρ p ^ 2) +
        ENNReal.ofReal (2 * (β * ℓ) ^ 2) *
          fracSq (1 / 10) (subCentre z l (3 ^ i) K) ℓ g := fun K => by
    have h2 := pow_le_pow_left' (h K) 2
    rw [ENNReal.ofReal_mul hℓ0.le, ofReal_norm, mul_pow] at h2
    refine h2.trans ((NormsPf.add_sq_le_two _ _).trans (le_of_eq ?_))
    rw [mul_pow, fracSemi_sq, mul_add, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hα,
      ENNReal.ofReal_pow (mul_nonneg hβ hℓ0.le), ENNReal.ofReal_pow (energyNorm_nonneg _ _ _),
      ENNReal.ofReal_mul hα]
    ring
  refine (Finset.sum_le_sum fun K _ => h1 K).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg fun K _ => sq_nonneg _, sum_energyNorm_sq hl hc hp,
    ← ENNReal.ofReal_mul (by positivity)]
  have h3 : ENNReal.ofReal (2 * (β * ℓ) ^ 2) *
      ∑ K : Idx i, fracSq (1 / 10) (subCentre z l (3 ^ i) K) ℓ g ≤
        ENNReal.ofReal (2 * (β * y * Y) ^ 2) := by
    refine (mul_le_mul_right (TK.CellSum.proof Plane (1 / 10) z l hl i g) _).trans ?_
    have h4 := pow_le_pow_left' hg 2
    rw [mul_pow, fracSemi_sq, ← ENNReal.ofReal_pow hl.le, ← ENNReal.ofReal_pow hY] at h4
    have e2 : 2 * (β * ℓ) ^ 2 * (9 : ℝ) ^ ((1 - 1 / 10) * i : ℝ) = 2 * (β * y) ^ 2 * l ^ 2 := by
      have e3 : (9 : ℝ) ^ ((1 - 1 / 10) * i : ℝ) = y ^ 2 * (3 ^ i) ^ 2 := by
        rw [← Real.rpow_natCast 3 i, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num), show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [e3, hℓ]; field_simp
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), e2, ENNReal.ofReal_mul (by positivity),
      mul_assoc]
    refine (mul_le_mul_right h4 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine (add_le_add le_rfl h3).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : 0 ≤ α * Z := by positivity
  have h6 : 0 ≤ β * y * Y := by positivity
  nlinarith [mul_nonneg h5 h6]

/-- The ratio of the two series, `3^{-(1/10-1/96)}`. -/
@[expose] noncomputable def ratio : ℝ := (3 : ℝ) ^ (-(1 / 10 - 1 / 96) : ℝ)

lemma ratio_pos : 0 < ratio := by unfold ratio; positivity

lemma ratio_lt_one : ratio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- The sum over the generations. -/
theorem exists_series_le : ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (l D : ℝ) (H : Plane → Plane), 0 < l →
    0 ≤ D → MemLp H 2 (volume.restrict (openSquare z l)) →
    (∀ i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 10 * i : ℝ))) *
      (ENNReal.ofReal l * avgNorm 2 z l (cellMean z l i H)) ≤ ENNReal.ofReal (D * ratio ^ i)) →
    ENNReal.ofReal l * negNorm (1 / 10) z l H ≤ ENNReal.ofReal (C * D) := by
  obtain ⟨C, hC, h⟩ := TK.Averages.proof (1 / 10) (by norm_num)
  have hr : 0 < 1 - ratio := sub_pos.2 ratio_lt_one
  refine ⟨C * (1 - ratio)⁻¹, by positivity, fun z l D H hl hD hH hi => ?_⟩
  refine (mul_le_mul_right (h Plane z l hl H hH) _).trans ?_
  rw [mul_left_comm, ← ENNReal.tsum_mul_left, mul_assoc, ENNReal.ofReal_mul hC.le]
  refine mul_le_mul_right ?_ _
  have hs := (hasSum_geometric_of_lt_one ratio_pos.le ratio_lt_one).mul_left D
  rw [mul_comm (1 - ratio)⁻¹, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg hD (pow_nonneg ratio_pos.le i)) hs.summable]
  exact ENNReal.tsum_le_tsum fun i => by rw [mul_left_comm]; exact hi i

end DualAux

open Norms NormsGrid DualAux

/-- Step 3 of Proposition 6.4, §6.3. -/
theorem TK.DualField.proof_of (h : TK.OneScale.Stmt) : TK.DualField.Stmt := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', hS⟩ := exists_series_le
  refine ⟨C' * (2 * C), by positivity, ?_⟩
  intro z l σ E ρ k hl hc hσ hE hex v p g Y hv hY hg hsol hgY
  have hp := hv.gradMemLp
  set Z := energyNorm (openSquare z l) ρ p
  have hZ : 0 ≤ Z := energyNorm_nonneg _ _ _
  have hx : ∀ i : ℕ, 1 ≤ (3 : ℝ) ^ ((i : ℝ) / 96) := fun i =>
    Real.one_le_rpow (by norm_num) (by positivity)
  have hy : ∀ i : ℕ, (3 : ℝ) ^ (-(1 / 10 * i : ℝ)) ≤ 1 := fun i =>
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  have hxy : ∀ i : ℕ, (3 : ℝ) ^ ((i : ℝ) / 96) * (3 : ℝ) ^ (-(1 / 10 * i : ℝ)) = ratio ^ i :=
    fun i => by
      rw [ratio, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
  have hcell := fun (i : ℕ) (K : Idx i) =>
    h (subCentre z l (3 ^ i) K) (l / 3 ^ i) σ ((3 : ℝ) ^ ((i : ℝ) / 96) * E) ρ k (side_pos hl i)
      (hc.mono (NormsGrid.cell_subset hl K)) hσ (by positivity) (excess_cell_le hex i K) v p g
      (hv.mono (isOpen_openSquare _ _) (NormsGrid.cell_subset hl K))
      (hg.mono_measure (Measure.restrict_mono (NormsGrid.cell_subset hl K) le_rfl))
      (isWeakSol_mono (measurableSet_openSquare z l) (NormsGrid.cell_subset hl K) hsol)
  constructor
  · refine (hS z l (2 * C * E * (Z + (1 + E) * Y)) _ hl (by positivity)
      ((hc.memLp_flux hp).sub (hp.const_smul σ)) fun i => ?_).trans (le_of_eq (by congr 1; ring))
    have h1 := cell_sum_le hl hc hp i (H := fun x => flux ρ k p x - σ • p x)
      (by positivity) (by positivity) hY hgY fun K => (hcell i K).1
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hxy i]
    have hx' := hx i
    have hy' := hy i
    have hy0 : 0 < (3 : ℝ) ^ (-(1 / 10 * i : ℝ)) := by positivity
    have hxy' : (3 : ℝ) ^ ((i : ℝ) / 96) * (3 : ℝ) ^ (-(1 / 10 * i : ℝ)) ≤ 1 := by
      rw [hxy i]; exact pow_le_one₀ ratio_pos.le ratio_lt_one.le
    generalize (3 : ℝ) ^ ((i : ℝ) / 96) = x at *
    generalize (3 : ℝ) ^ (-(1 / 10 * i : ℝ)) = y at *
    have hx0 : 0 < x := by linarith
    have e : (1 + x * E) * y ≤ 1 + E := by nlinarith
    calc _ = 2 * C * E * (x * y) * (Z + (1 + x * E) * y * Y) := by ring
      _ ≤ 2 * C * E * (x * y) * (Z + (1 + E) * Y) := by gcongr
      _ = _ := by ring
  · refine (hS z l (2 * C * (1 + E) * (Z + E * Y)) _ hl (by positivity)
      hp fun i => ?_).trans (le_of_eq (by congr 1; ring))
    have h1 := cell_sum_le hl hc hp i (H := p)
      (by positivity) (by positivity) hY hgY fun K => (hcell i K).2
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hxy i]
    have hx' := hx i
    have hy' := hy i
    have hy0 : 0 < (3 : ℝ) ^ (-(1 / 10 * i : ℝ)) := by positivity
    have hxy' : (3 : ℝ) ^ ((i : ℝ) / 96) * (3 : ℝ) ^ (-(1 / 10 * i : ℝ)) ≤ 1 := by
      rw [hxy i]; exact pow_le_one₀ ratio_pos.le ratio_lt_one.le
    generalize (3 : ℝ) ^ ((i : ℝ) / 96) = x at *
    generalize (3 : ℝ) ^ (-(1 / 10 * i : ℝ)) = y at *
    have hx0 : 0 < x := by linarith
    have e : (1 + x * E) * y ≤ 1 + E := by nlinarith
    have e' : 1 + x * E ≤ x * (1 + E) := by nlinarith
    calc _ = 2 * C * ((1 + x * E) * y * Z + x * E * y * ((1 + x * E) * y) * Y) := by ring
      _ ≤ 2 * C * (x * (1 + E) * y * Z + x * E * y * (1 + E) * Y) := by gcongr
      _ = _ := by ring

end PlanarDrift
