module

public import PlanarDrift.Proofs.Bg.FracNorms.Embedding
public import PlanarDrift.Proofs.Bg.FracNorms.Rate
public import PlanarDrift.Proofs.Elliptic.NormsApi

/-! Target `Bg.FracMul`, node `b.frac.products`, the second bound of (12.11), §12.3: the
product of two functions of order `9/10` is of order `1/10`. Both factors are in `L⁴`, with the rate
`3^{-2i/5}` for the distances from the averages. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace FracNorms

variable {z : Plane} {l : ℝ}

/-- The product of two functions which are constant on the cells of generation `i`. -/
lemma cellMean_mul_cellMean (hC : Bg.Cells.Stmt) (hl : 0 < l) (i : ℕ) (f g : Plane → ℝ) :
    cellMean z l i (fun x => cellMean z l i f x * cellMean z l i g x) =
      fun x => cellMean z l i f x * cellMean z l i g x := by
  funext x
  by_cases hx : ∃ K, x ∈ cell z l i K
  · obtain ⟨K, hK⟩ := hx
    rw [cellMean_of_mem hC hl hK, setAverage_eq, setIntegral_congr_fun (measurableSet_cell i K)
      (g := fun _ => cellMean z l i f x * cellMean z l i g x) fun y hy => by
        simp only [cellMean_of_mem hC hl hK, cellMean_of_mem hC hl hy], ← setAverage_eq]
    exact setAverage_const (Spaces.volume_openSquare_ne_zero _ (by positivity))
      (Spaces.volume_openSquare_ne_top _ _) _
  · have h0 : ∀ H : Plane → ℝ, cellMean z l i H x = 0 := fun H =>
      Finset.sum_eq_zero fun K _ => indicator_of_notMem (fun h => hx ⟨K, h⟩) _
    simp [h0]

/-- The averages are the best approximation by fields which are constant on the cells. -/
lemma avgNorm_sub_cellMean_le_sub (hC : Bg.Cells.Stmt) (hM : Bg.CellMean.Stmt) (hl : 0 < l) (i : ℕ)
    {H c : Plane → ℝ} (hH : MemLp H 2 (volume.restrict (openSquare z l)))
    (hc : MemLp c 2 (volume.restrict (openSquare z l))) (hcc : cellMean z l i c = c) :
    avgNorm 2 z l (fun x => H x - cellMean z l i H x) ≤ avgNorm 2 z l fun x => H x - c x := by
  refine le_trans (le_of_eq ?_) (avgNorm_sub_cellMean_le hM hl (hH.sub hc) i)
  congr 1
  funext x
  have h := congrFun (cellMean_sub hC hl i hH hc) x
  change _ = (H x - c x) - cellMean z l i (fun x => H x - c x) x
  rw [h, hcc]
  ring

lemma avgNorm_mul_le {f g : Plane → ℝ} (hf : AEStronglyMeasurable f (squareMeasure z l))
    (hg : AEStronglyMeasurable g (squareMeasure z l)) :
    avgNorm 2 z l (fun x => f x * g x) ≤ avgNorm 4 z l f * avgNorm 4 z l g := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  exact eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hf hg

/-- The bounds in `L⁴` for a function of order `9/10`. -/
lemma exists_L4_bounds (hC : Bg.Cells.Stmt) (hM : Bg.CellMean.Stmt)
    (hP : Bg.MultiscalePoincare.Stmt) : ∃ K : ℝ, 0 < K ∧ ∀ (z : Plane) (l : ℝ) (f : Plane → ℝ)
      (p : Plane → Plane), 0 < l → IsH1 (openSquare z l) f p →
      avgNorm 4 z l f ≤ ENNReal.ofReal K * funNorm (1 / 10) z l f p ∧ ∀ i : ℕ,
        avgNorm 4 z l (cellMean z l i f) ≤ ENNReal.ofReal K * funNorm (1 / 10) z l f p ∧
        avgNorm 4 z l (fun x => f x - cellMean z l i f x) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (-(2 / 5 * i : ℝ))) *
            (ENNReal.ofReal K * funNorm (1 / 10) z l f p) := by
  obtain ⟨A, hA⟩ := Bg.FracLp.proof_of hC hM hP (1 / 10) 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B, hB0, hB⟩ := exists_funNorm_rate hM hP (s := 1 / 10) (by norm_num) (by norm_num)
  obtain ⟨D, hD0, hD⟩ := exists_avgNorm_tail hC hM (q := 4) (t := 1 - 1 / 10) (by norm_num)
    (by norm_num)
  refine ⟨|A| + D * B, by positivity, fun z l f p hl hf => ?_⟩
  set N := funNorm (1 / 10) z l f p
  have h1 : avgNorm 4 z l f ≤ ENNReal.ofReal |A| * N := by
    have h := (hA z l hl).2 (by norm_num) f p hf
    rw [ENNReal.ofReal_ofNat] at h
    exact h.trans (by gcongr; exact le_abs_self A)
  have h2 : ∀ i : ℕ, avgNorm 4 z l (fun x => f x - cellMean z l i f x) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(2 / 5 * i : ℝ))) * (ENNReal.ofReal (D * B) * N) := by
    intro i
    have h := hD ℝ z l f _ hl hf.memLp (hB z l f p hl hf) i
    rw [ENNReal.ofReal_ofNat] at h
    refine h.trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    norm_num
    ring
  have h3 : ENNReal.ofReal (|A| + D * B) * N =
      ENNReal.ofReal |A| * N + ENNReal.ofReal (D * B) * N := by
    rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity), add_mul]
  refine ⟨h1.trans (h3 ▸ le_self_add), fun i => ⟨?_, (h2 i).trans ?_⟩⟩
  · have e : cellMean z l i f = f - fun x => f x - cellMean z l i f x := by funext x; simp
    rw [e, avgNorm, h3]
    refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add h1 ((h2 i).trans ?_))
    refine mul_le_of_le_one_left' ?_
    rw [ENNReal.ofReal_le_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  · rw [h3]
    gcongr
    exact le_add_self

end FracNorms

open FracNorms in
/-- `b.frac.products`, the product. -/
theorem Bg.FracMul.proof_of (hC : Bg.Cells.Stmt) (hM : Bg.CellMean.Stmt)
    (hP : Bg.MultiscalePoincare.Stmt) : Bg.FracMul.Stmt := by
  obtain ⟨K, hK0, hK⟩ := exists_L4_bounds hC hM hP
  obtain ⟨R, hR0, hR⟩ := exists_posNorm_le_of_rate (s := 1 / 10) (t := 2 / 5) (by norm_num)
  refine ⟨R * (2 * K ^ 2), fun z l f₁ f₂ p₁ p₂ hl h₁ h₂ => ?_⟩
  obtain ⟨a1, b1⟩ := hK z l f₁ p₁ hl h₁
  obtain ⟨a2, b2⟩ := hK z l f₂ p₂ hl h₂
  have t1 := Norms.funNorm_ne_top hl (1 / 10) h₁
  have t2 := Norms.funNorm_ne_top hl (1 / 10) h₂
  set N₁ := funNorm (1 / 10) z l f₁ p₁
  set N₂ := funNorm (1 / 10) z l f₂ p₂
  have hL : ∀ {f : Plane → ℝ}, MemLp f 2 (volume.restrict (openSquare z l)) →
      AEStronglyMeasurable f (squareMeasure z l) := fun h =>
    ((Norms.memLp_squareMeasure_iff hl).2 h).aestronglyMeasurable
  have m1 := hL h₁.memLp
  have m2 := hL h₂.memLp
  have c1 := fun i => hL ((hM ℝ z l f₁ f₁ hl h₁.memLp h₁.memLp).2.1 i).1
  have c2 := fun i => hL ((hM ℝ z l f₂ f₂ hl h₂.memLp h₂.memLp).2.1 i).1
  set T := ENNReal.ofReal K * N₁ * (ENNReal.ofReal K * N₂) with hT
  have hTt : T ≠ ∞ := by finiteness
  have hH : avgNorm 2 z l (fun x => f₁ x * f₂ x) ≤ T :=
    (avgNorm_mul_le m1 m2).trans (mul_le_mul' a1 a2)
  have hc : ∀ i, avgNorm 2 z l (fun x => cellMean z l i f₁ x * cellMean z l i f₂ x) ≤ T :=
    fun i => (avgNorm_mul_le (c1 i) (c2 i)).trans (mul_le_mul' (b1 i).1 (b2 i).1)
  have hMem : ∀ {f : Plane → ℝ}, avgNorm 2 z l f ≤ T →
      MemLp f 2 (volume.restrict (openSquare z l)) := fun h =>
    (Norms.memLp_squareMeasure_iff hl).1 (h.trans_lt hTt.lt_top)
  refine (hR ℝ z l _ (2 * T) (hH.trans (by rw [two_mul]; exact le_self_add)) fun i => ?_).trans
    (le_of_eq ?_)
  · refine (avgNorm_sub_cellMean_le_sub hC hM hl i (hMem hH) (hMem (hc i))
      (cellMean_mul_cellMean hC hl i f₁ f₂)).trans ?_
    have e : (fun x => f₁ x * f₂ x - cellMean z l i f₁ x * cellMean z l i f₂ x) =
        (fun x => (f₁ x - cellMean z l i f₁ x) * f₂ x) +
          fun x => cellMean z l i f₁ x * (f₂ x - cellMean z l i f₂ x) := by
      funext x; simp only [Pi.add_apply]; ring
    rw [e, avgNorm]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add
      ((avgNorm_mul_le (m1.sub (c1 i)) m2).trans (mul_le_mul' (b1 i).2 a2))
      ((avgNorm_mul_le (c1 i) (m2.sub (c2 i))).trans (mul_le_mul' (b1 i).1 (b2 i).2))).trans
      (le_of_eq ?_))
    rw [hT]
    ring
  · rw [hT, ENNReal.ofReal_mul hR0.le, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow hK0.le,
      ENNReal.ofReal_ofNat]
    ring

/-- `b.frac.products`, the product. -/
theorem Bg.FracMul.proof : Bg.FracMul.Stmt :=
  Bg.FracMul.proof_of Bg.Cells.proof Bg.CellMean.proof Bg.MultiscalePoincare.proof

end PlanarDrift
