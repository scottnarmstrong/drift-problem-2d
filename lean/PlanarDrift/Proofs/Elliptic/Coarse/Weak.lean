module

public import PlanarDrift.Proofs.Elliptic.Coarse.Cover
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Averages
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Target `TK.WeakNorm`, (3.12), §3.3, proof §6.3: the inequality (3.11)
in all cells and `TK.Averages`; the series is `∑ 3^{-i/10+i/96}`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift.CoarsePf

open NormsGrid

variable {z : Plane} {l σ : ℝ} {ρ k : Plane → ℝ}

/-- The norm of the averages over the cells of one generation, §6.3. -/
theorem avgNorm_cellMean_flux (hl : 0 < l) (hσ : 0 < σ) (hc : IsCoeff (openSquare z l) ρ k)
    {v : Plane → ℝ} {p : Plane → Plane} (hv : IsH1 (openSquare z l) v p)
    (hsol : IsWeakSol (openSquare z l) ρ k 0 0 p) (i : ℕ) :
    avgNorm 2 z l (cellMean z l i fun x => flux ρ k p x - σ • p x) ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((i : ℝ) / 96)) * (ENNReal.ofReal √σ * excess z l ρ k σ *
        ENNReal.ofReal (avgEnergy (openSquare z l) ρ p)) := by
  have hs : 0 < l / 3 ^ i := by positivity
  have hm := (Norms.isOpen_openSquare z l).measurableSet
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [TK.CellMeanNorm.proof Plane z l hl i]
  set D := ENNReal.ofReal ((3 : ℝ) ^ ((i : ℝ) / 96)) * (ENNReal.ofReal √σ * excess z l ρ k σ)
    with hD
  have h1 : ∀ K : Idx i, ‖⨍ x in cell z l i K, (flux ρ k p x - σ • p x)‖ₑ ^ 2 ≤
      D ^ 2 * ENNReal.ofReal (avgEnergy (cell z l i K) ρ p) ^ 2 := fun K => by
    have hsub := NormsGrid.cell_subset (z := z) hl K
    have h := TK.FluxGradient.proof (subCentre z l (3 ^ i) K) (l / 3 ^ i) σ ρ k hs hσ
      (hc.mono hsub) v p (hv.mono (Norms.isOpen_openSquare _ _) hsub) (weakSol_mono hm hsub hsol)
    rw [← mul_pow]
    refine pow_le_pow_left' (h.trans (mul_le_mul' ?_ le_rfl)) 2
    refine (mul_le_mul' le_rfl (defect_cell_le z l ρ k σ i K)).trans (le_of_eq ?_)
    rw [hD]; ring
  have hcov : (⋃ K : Idx i, cell z l i K) =ᵐ[volume] openSquare z l :=
    ae_eq_set.2 ⟨by
      rw [sdiff_eq_empty.2 (iUnion_subset fun K => NormsGrid.cell_subset (z := z) hl K),
        measure_empty], volume_diff_cells hl i⟩
  have h2 := tsum_energy (y := fun K : Idx i => subCentre z l (3 ^ i) K)
    (t := fun _ => l / 3 ^ i) hl (fun _ => hs) (fun K => NormsGrid.cell_subset (z := z) hl K)
    (fun K K' h => cell_disjoint hl h) hcov hc hv.gradMemLp
  rw [tsum_fintype, ← Finset.mul_sum] at h2
  have h3 : (l / 3 ^ i / l) ^ 2 = ((9 : ℝ) ^ i)⁻¹ := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, mul_comm 2 i, pow_mul]
    field_simp
  rw [h3] at h2
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun K _ => h1 K)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, mul_left_comm]
  refine (congrArg (D ^ 2 * ·) h2).trans ?_
  rw [hD]; ring

end PlanarDrift.CoarsePf

namespace PlanarDrift

open CoarsePf NormsGrid

/-- (3.12), §3.3. -/
theorem TK.WeakNorm.proof : TK.WeakNorm.Stmt := by
  obtain ⟨C, hC, hav⟩ := TK.Averages.proof (1 / 10) (by norm_num)
  set q : ℝ := (3 : ℝ) ^ (-(1 / 10) + 1 / 96 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq2 : 0 < (1 - q)⁻¹ := inv_pos.2 (sub_pos.2 hq1)
  refine ⟨C * (1 - q)⁻¹, by positivity, fun z l σ ρ k hl hσ hc v p hv hsol => ?_⟩
  have hG : MemLp (fun x => flux ρ k p x - σ • p x) 2 (volume.restrict (openSquare z l)) :=
    (hc.memLp_flux hv.gradMemLp).sub (hv.gradMemLp.const_smul σ)
  set T := ENNReal.ofReal √σ * excess z l ρ k σ *
    ENNReal.ofReal (avgEnergy (openSquare z l) ρ p) with hT
  have h1 : ∑' i : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 10 * (i : ℝ)))) *
      avgNorm 2 z l (cellMean z l i fun x => flux ρ k p x - σ • p x) ≤
      ENNReal.ofReal (1 - q)⁻¹ * T := by
    have hs := hasSum_geometric_of_lt_one hq0.le hq1
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs.summable,
      ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => (mul_le_mul' le_rfl
      (avgNorm_cellMean_flux hl hσ hc hv hsol i)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num), hq,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 3
    ring
  have h2 : l * avgEnergy (openSquare z l) ρ p = energyNorm (openSquare z l) ρ p := by
    rw [avgEnergy, energyNorm, setAverage_eq, smul_eq_mul, Hoelder.volume_real_openSquare z hl.le,
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hl.le,
      mul_inv_cancel_left₀ hl.ne']
  refine (mul_le_mul' le_rfl ((hav Plane z l hl _ hG).trans (mul_le_mul' le_rfl h1))).trans
    (le_of_eq ?_)
  rw [← h2, hT, ENNReal.ofReal_mul (p := C * _) (by positivity), ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_mul hl.le]
  ring

end PlanarDrift
