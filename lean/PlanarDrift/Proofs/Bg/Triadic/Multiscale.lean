module

public import PlanarDrift.Proofs.Bg.Triadic.Poincare
public import PlanarDrift.Proofs.Bg.Triadic.CellMean
public import PlanarDrift.Proofs.Bg.Spaces.Local
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! `Bg.MultiscalePoincare.Stmt` (`b.poincare.multiscale`, Lemma 6.3 (i), §6.3): the
oscillation in the cells of generation `i` is bounded by the averages of the gradient on the
generations `i, i+1, …`. The case `i = 0` is the port of an earlier project in
`Triadic.Poincare`; a general `i` is that case in each cell and Minkowski's inequality. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PlanarDrift.Triadic

variable {z : Plane} {l : ℝ} {u : Plane → ℝ} {p : Plane → Plane}

/-- The `L²` norm on the square, not normalized, of the averages of generation `j` of `p`. -/
noncomputable def gnorm (z : Plane) (l : ℝ) (p : Plane → Plane) (j : ℕ) : ℝ :=
  √(∫ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2)

lemma gnorm_nonneg (j : ℕ) : 0 ≤ gnorm z l p j := Real.sqrt_nonneg _

/-- The averages of a field are the averages of its coordinates. -/
lemma integral_sq_cellMean (hl : 0 < l) (hp : MemLp p 2 (volume.restrict (openSquare z l)))
    (j : ℕ) :
    ∫ x in openSquare z l, ‖cellMean z l j p x‖ ^ 2 =
      scl (z 0 - l / 2) (z 1 - l / 2) l j (fun q => p (pt q) 0) ^ 2 +
        scl (z 0 - l / 2) (z 1 - l / 2) l j (fun q => p (pt q) 1) ^ 2 := by
  have hpi : ∀ k : Fin 2 → Fin (3 ^ j), IntegrableOn p (cell z l j k) := fun k =>
    IntegrableOn.mono_set (hp.integrable (by norm_num)) (cell_subset hl.le k)
  have hcoord : ∀ (i : Fin 2) (x : Plane),
      cellMean z l j p x i = cellMean z l j (fun y => p y i) x := by
    intro i x
    have e : ∀ v : Plane, v i = EuclideanSpace.proj (𝕜 := ℝ) i v := fun v => rfl
    rw [e, cellMean, cellMean, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (EuclideanSpace.proj (𝕜 := ℝ) i) (⨍ y in cell z l j k, p y) =
        ⨍ y in cell z l j k, p y i := by
      rw [setAverage_eq, setAverage_eq, map_smul,
        ← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hpi k)]
      rfl
    by_cases hx : x ∈ cell z l j k
    · rw [indicator_of_mem hx, indicator_of_mem hx, this]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]
  set α := z 0 - l / 2 with hα
  set β := z 1 - l / 2 with hβ
  have hnorm : ∀ q : ℝ × ℝ, ‖cellMean z l j p (pt q)‖ ^ 2 =
      cm α β l j (fun q => p (pt q) 0) q ^ 2 + cm α β l j (fun q => p (pt q) 1) q ^ 2 := by
    intro q
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, hcoord, hcoord, cellMean_pt, cellMean_pt]
  rw [setIntegral_openSquare]
  simp only [← hα, ← hβ, hnorm]
  rw [integral_add (memLp_cm α β l j _ _ 2).integrable_sq
    (memLp_cm α β l j _ _ 2).integrable_sq, scl, scl, nrm, nrm,
    Real.sq_sqrt (integral_nonneg fun q => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun q => sq_nonneg _)]

lemma gnorm_le (hl : 0 < l) (hp : MemLp p 2 (volume.restrict (openSquare z l))) (j : ℕ) :
    gnorm z l p j ≤ √(∫ x in openSquare z l, ‖p x‖ ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  have h := pow_le_pow_left' (avgNorm_cellMean_le hl j hp) 2
  rw [avgNorm_two_sq z hl (memLp_cellMean z l j p _ 2), avgNorm_two_sq z hl hp,
    ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _))] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- The series of the multiscale Poincaré inequality converges. -/
lemma summable_gnorm (hl : 0 < l) (hp : MemLp p 2 (volume.restrict (openSquare z l))) (i : ℕ) :
    Summable fun j : ℕ => ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * gnorm z l p (i + j) :=
  Summable.of_nonneg_of_le
    (fun j => mul_nonneg (by positivity) (gnorm_nonneg _))
    (fun j => mul_le_mul_of_nonneg_left (gnorm_le hl hp _) (by positivity))
    (summable_weight.mul_right _)

/-- The inequality on one square. -/
lemma integral_sq_sub_mean_le (hl : 0 < l) (h : IsH1 (openSquare z l) u p) :
    ∫ x in openSquare z l, (u x - ⨍ y in openSquare z l, u y) ^ 2 ≤
      (144 * l * ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * gnorm z l p j) ^ 2 := by
  have hS := (sqH1_of_isH1 hl h).1
  have hmain := nrm_sub_mean_le hl hS
  have hmean : ⨍ y in openSquare z l, u y =
      ⨍ q in box (z 0 - l / 2) (z 1 - l / 2) l, u (pt q) := by
    rw [setAverage_eq, setAverage_eq, Hoelder.volume_real_openSquare z hl.le, measureReal_box hl.le,
      setIntegral_openSquare]
  have hN : ∀ j : ℕ, l * mnrm (z 0 - l / 2) (z 1 - l / 2) l j (fun q => p (pt q) 0)
      (fun q => p (pt q) 1) = gnorm z l p j := by
    intro j
    rw [mnrm, mul_div_cancel₀ _ hl.ne', gnorm, integral_sq_cellMean hl h.gradMemLp]
  have hsum : 144 * l ^ 2 * ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j *
        mnrm (z 0 - l / 2) (z 1 - l / 2) l j (fun q => p (pt q) 0) (fun q => p (pt q) 1) =
      144 * l * ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * gnorm z l p j := by
    rw [sq, ← mul_assoc, mul_assoc (144 * l), ← tsum_mul_left]
    congr 1
    refine tsum_congr fun j => ?_
    rw [← hN j]
    ring
  rw [hsum] at hmain
  have h2 := pow_le_pow_left₀ (nrm_nonneg _) hmain 2
  rw [nrm, Real.sq_sqrt (integral_nonneg fun q => sq_nonneg _)] at h2
  rw [hmean, setIntegral_openSquare]
  exact h2

/-- Minkowski's inequality for a finite family of series. -/
lemma sqrt_sum_tsum_sq_le {ι : Type*} [Fintype ι] (b : ℕ → ι → ℝ) (c : ℕ → ℝ)
    (hbc : ∀ j, √(∑ K, b j K ^ 2) = c j) (hc : Summable c) :
    √(∑ K, (∑' j, b j K) ^ 2) ≤ ∑' j, c j := by
  set f : ℕ → EuclideanSpace ℝ ι := fun j => WithLp.toLp 2 (b j) with hf
  have hnorm : ∀ j, ‖f j‖ = c j := by
    intro j
    rw [← hbc j, EuclideanSpace.norm_eq]
    simp only [hf, Real.norm_eq_abs, sq_abs]
  have hsn : Summable fun j => ‖f j‖ := hc.congr fun j => (hnorm j).symm
  have hsf : Summable f := hsn.of_norm
  have hcoord : ∀ K, (∑' j, f j) K = ∑' j, b j K := fun K =>
    (EuclideanSpace.proj (𝕜 := ℝ) K).map_tsum hsf
  have h1 := norm_tsum_le_tsum_norm hsn
  rw [EuclideanSpace.norm_eq, tsum_congr hnorm] at h1
  simpa only [hcoord, Real.norm_eq_abs, sq_abs] using h1

/-- The squares of the averages over the cells of generation `i` add up. -/
lemma sum_gnorm_sq (hl : 0 < l) (p : Plane → Plane) (i j : ℕ) :
    ∑ K : Fin 2 → Fin (3 ^ i), gnorm (subCentre z l (3 ^ i) K) (l / 3 ^ i) p j ^ 2 =
      gnorm z l p (i + j) ^ 2 := by
  have hsq : ∀ (z' : Plane) (l' : ℝ) (m : ℕ),
      gnorm z' l' p m ^ 2 = ∫ x in openSquare z' l', ‖cellMean z' l' m p x‖ ^ 2 :=
    fun _ _ _ => Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
  have hi : IntegrableOn (fun x => ‖cellMean z l (i + j) p x‖ ^ 2) (openSquare z l) :=
    (memLp_cellMean z l (i + j) p _ 2).integrable_norm_pow (by norm_num)
  rw [hsq, setIntegral_eq_sum_cells hl i hi]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [hsq]
  exact setIntegral_congr_fun (measurableSet_cell K) fun x hx => by
    rw [cellMean_add_eqOn hl p K j hx]

/-- The inequality on the cells of generation `i`. -/
lemma integral_sq_sub_cellMean_le (hl : 0 < l) (h : IsH1 (openSquare z l) u p) (i : ℕ) :
    ∫ x in openSquare z l, (u x - cellMean z l i u x) ^ 2 ≤
      (144 * (l / 3 ^ i) *
        ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * gnorm z l p (i + j)) ^ 2 := by
  set s := l / 3 ^ i with hs
  have hs0 : 0 < s := by positivity
  set b : ℕ → (Fin 2 → Fin (3 ^ i)) → ℝ := fun j K =>
    ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * gnorm (subCentre z l (3 ^ i) K) s p j with hb
  set c : ℕ → ℝ := fun j => ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * gnorm z l p (i + j) with hc
  have hbc : ∀ j, √(∑ K, b j K ^ 2) = c j := by
    intro j
    have hw : (0 : ℝ) ≤ ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j := by positivity
    simp only [hb, hc, mul_pow (((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j)]
    rw [← Finset.mul_sum, hs, sum_gnorm_sq hl, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw,
      Real.sqrt_sq (gnorm_nonneg _)]
  have hmink := sqrt_sum_tsum_sq_le b c hbc (summable_gnorm hl h.gradMemLp i)
  have hu : MemLp u 2 (volume.restrict (openSquare z l)) := h.memLp
  have hint : IntegrableOn (fun x => (u x - cellMean z l i u x) ^ 2) (openSquare z l) :=
    (hu.sub (memLp_cellMean z l i u _ 2)).integrable_sq
  have hcell : ∀ K, ∫ x in cell z l i K, (u x - cellMean z l i u x) ^ 2 ≤
      (144 * s) ^ 2 * (∑' j, b j K) ^ 2 := by
    intro K
    have hK : IsH1 (cell z l i K) u p := h.mono (Norms.isOpen_openSquare _ _) (cell_subset hl.le K)
    rw [← mul_pow, setIntegral_congr_fun (measurableSet_cell K)
      (g := fun x => (u x - ⨍ y in cell z l i K, u y) ^ 2)
      (fun x hx => by dsimp only; rw [cellMean_of_mem hl.le u hx])]
    exact integral_sq_sub_mean_le hs0 hK
  have h0 : 0 ≤ ∑' j, c j :=
    tsum_nonneg fun j => mul_nonneg (by positivity) (gnorm_nonneg _)
  rw [setIntegral_eq_sum_cells hl i hint]
  refine (Finset.sum_le_sum fun K _ => hcell K).trans ?_
  rw [← Finset.mul_sum, mul_pow (144 * s)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (Real.sqrt_le_left h0).1 hmink

/-- The mean of a function of `H¹₀` is bounded by the averages of its gradient. -/
lemma abs_mean_le (hl : 0 < l) (h10 : IsH10 (openSquare z l) u p) :
    |⨍ y in openSquare z l, u y| ≤
      6 * ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * gnorm z l p j := by
  have h : IsH1 (openSquare z l) u p := h10.toIsH1
  have hSq := (sqH1_of_isH1 hl h).1
  set α := z 0 - l / 2 with hα
  set β := z 1 - l / 2 with hβ
  set H : ℝ × ℝ → ℝ := fun q => q.1 - z 0 with hH
  have hHm : Measurable H := measurable_fst.sub_const _
  have hHb : ∀ q ∈ box α β l, |H q| ≤ l := by
    intro q hq
    have h1 := hq.1.1
    have h2 := hq.1.2
    rw [hα] at h1 h2
    rw [hH, abs_le]
    constructor <;> dsimp only <;> linarith
  have hHo : ∀ j : ℕ, 1 ≤ j → ∀ k : Idx j, ∀ x ∈ qcell α β l j k,
      ∀ y ∈ qcell α β l j k, |H x - H y| ≤ l * (3 : ℝ)⁻¹ ^ j := by
    intro j _ k x hx y hy
    have e : l * (3 : ℝ)⁻¹ ^ j = l / 3 ^ j := by rw [inv_pow, div_eq_mul_inv]
    rw [e, hH, abs_le]
    constructor <;> dsimp only <;> linarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
  have K := abs_setIntegral_mul_le hl hHm hl.le hHb hHo hSq.memLp₁
  have hint : ∫ x in openSquare z l, u x = -∫ q in box α β l, H q * p (pt q) 0 := by
    rw [setIntegral_eq_of_isH10 h10, setIntegral_openSquare]
    rfl
  have hle : ∑' j : ℕ, (3 : ℝ)⁻¹ ^ j * scl α β l j (fun q => p (pt q) 0) ≤
      ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * gnorm z l p j := by
    have hsg := summable_gnorm hl h.gradMemLp 0
    simp only [zero_add] at hsg
    refine (summable_inv3_scl hl hSq.memLp₁).tsum_le_tsum (fun j => ?_) hsg
    have a1 : scl α β l j (fun q => p (pt q) 0) ≤ gnorm z l p j := by
      rw [gnorm, integral_sq_cellMean hl h.gradMemLp]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    refine mul_le_mul (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg j))) a1 (scl_nonneg _ _) (by positivity)
  rw [setAverage_eq, Hoelder.volume_real_openSquare z hl.le, smul_eq_mul, hint, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (l ^ 2)⁻¹), abs_neg,
    inv_mul_le_iff₀ (by positivity)]
  refine K.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans (le_of_eq ?_))
  ring

/-- The right side of the statement, as one real number. -/
lemma ofReal_mul_tsum_avgNorm (hl : 0 < l) (hp : MemLp p 2 (volume.restrict (openSquare z l)))
    {C : ℝ} (hC : 0 ≤ C) (i : ℕ) :
    ENNReal.ofReal (C * l) * ∑' j : ℕ, ENNReal.ofReal ((j + 1) / 3 ^ (i + j)) *
        avgNorm 2 z l (cellMean z l (i + j) p) =
      ENNReal.ofReal (C / 3 ^ i *
        ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * gnorm z l p (i + j)) := by
  set t : ℕ → ℝ := fun j => (j + 1) / 3 ^ (i + j) * (gnorm z l p (i + j) / l) with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j =>
    mul_nonneg (by positivity) (div_nonneg (gnorm_nonneg _) hl.le)
  have e : ∀ j : ℕ, t j =
      (l⁻¹ / 3 ^ i) * (((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * gnorm z l p (i + j)) := by
    intro j
    simp only [ht]
    rw [pow_add, inv_pow]
    field_simp
  have hts : Summable t :=
    ((summable_gnorm hl hp i).mul_left (l⁻¹ / 3 ^ i)).congr fun j => (e j).symm
  have hterm : ∀ j : ℕ, ENNReal.ofReal ((j + 1) / 3 ^ (i + j)) *
      avgNorm 2 z l (cellMean z l (i + j) p) = ENNReal.ofReal (t j) := by
    intro j
    rw [avgNorm_two_eq z hl (memLp_cellMean z l (i + j) p _ 2),
      ← ENNReal.ofReal_mul (by positivity)]
    rfl
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg ht0 hts,
    ← ENNReal.ofReal_mul (mul_nonneg hC hl.le), tsum_congr e, tsum_mul_left]
  congr 1
  field_simp

end PlanarDrift.Triadic

namespace PlanarDrift

open Triadic

/-- `b.poincare.multiscale` (§6.3). -/
theorem Bg.MultiscalePoincare.proof : Bg.MultiscalePoincare.Stmt := by
  refine ⟨150, fun z l u p hl => ⟨fun h i => ?_, fun h10 => ?_⟩⟩
  · have hu : MemLp u 2 (volume.restrict (openSquare z l)) := h.memLp
    set T := ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * gnorm z l p (i + j) with hT
    have hT0 : 0 ≤ T := tsum_nonneg fun j => mul_nonneg (by positivity) (gnorm_nonneg _)
    have hd : MemLp (fun x => u x - cellMean z l i u x) 2 (volume.restrict (openSquare z l)) :=
      hu.sub (memLp_cellMean z l i u _ 2)
    rw [ofReal_mul_tsum_avgNorm hl h.gradMemLp (by norm_num), avgNorm_two_eq z hl hd]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hT, div_le_iff₀ hl]
    simp only [Real.norm_eq_abs, sq_abs]
    refine (Real.sqrt_le_sqrt (integral_sq_sub_cellMean_le hl h i)).trans ?_
    rw [← hT, Real.sqrt_sq (by positivity)]
    have e : 150 / 3 ^ i * T * l = 150 * (l / 3 ^ i) * T := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hT0
  · have h : IsH1 (openSquare z l) u p := h10.toIsH1
    have hu : MemLp u 2 (volume.restrict (openSquare z l)) := h.memLp
    set T := ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ)⁻¹ ^ j * gnorm z l p j with hT
    have hT0 : 0 ≤ T := tsum_nonneg fun j => mul_nonneg (by positivity) (gnorm_nonneg _)
    have hrhs := ofReal_mul_tsum_avgNorm hl h.gradMemLp (C := 150) (by norm_num) 0
    simp only [zero_add, pow_zero, div_one, ← hT] at hrhs
    rw [hrhs]
    set m := ⨍ y in openSquare z l, u y with hm
    have hd : MemLp (fun x => u x - m) 2 (volume.restrict (openSquare z l)) :=
      hu.sub (memLp_const m)
    have h1 : avgNorm 2 z l (fun x => u x - m) ≤ ENNReal.ofReal (144 * T) := by
      rw [avgNorm_two_eq z hl hd]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hl]
      simp only [Real.norm_eq_abs, sq_abs]
      refine (Real.sqrt_le_sqrt (integral_sq_sub_mean_le hl h)).trans ?_
      rw [← hT, Real.sqrt_sq (by positivity)]
      exact le_of_eq (by ring)
    have h2 : avgNorm 2 z l (fun _ => m) ≤ ENNReal.ofReal (6 * T) := by
      have hP := isProbabilityMeasure_squareMeasure z hl
      rw [avgNorm, eLpNorm_const m (by norm_num) (IsProbabilityMeasure.ne_zero _),
        measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (abs_mean_le hl h10)
    have e : u = (fun x => u x - m) + fun _ => m := by
      funext x
      simp
    have htri : avgNorm 2 z l u ≤
        avgNorm 2 z l (fun x => u x - m) + avgNorm 2 z l (fun _ => m) := by
      conv_lhs => rw [e]
      exact eLpNorm_add_le (by norm_num)
    refine htri.trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
    norm_num

end PlanarDrift

end
