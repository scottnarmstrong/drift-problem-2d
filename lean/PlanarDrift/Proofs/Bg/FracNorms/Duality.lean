module

public import PlanarDrift.Proofs.Bg.Triadic.CellMean
public import PlanarDrift.Statements.Bg.FracNorms
public import Mathlib.Algebra.Order.Field.GeomSum

/-! Target `Bg.FracDuality`, node `b.frac.duality` (used in §6.3): the pairing of the norms of
orders `-s` and `s' ≥ s`, and the averages over cells from the norm of negative order. The test
field for the averages of generation `i` is `G_i` itself. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace FracNorms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {z : Plane} {l : ℝ}

lemma le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 h

lemma sq_rpow_half (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma rpow_half_le {X a : ℝ≥0∞} (h : X ≤ a ^ 2) : X ^ (1 / 2 : ℝ) ≤ a :=
  (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq (sq_rpow_half a)

lemma posNorm_sq (s : ℝ) (Ψ : Plane → E) :
    posNorm s z l Ψ ^ 2 = avgNorm 2 z l Ψ ^ 2 + fracSq s z l Ψ := by
  rw [posNorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

omit [InnerProductSpace ℝ E] in
/-- The normalized norms do not see null sets. -/
lemma avgNorm_congr {p : ℝ≥0∞} {f g : Plane → E} (h : f =ᵐ[volume] g) :
    avgNorm p z l f = avgNorm p z l g :=
  eLpNorm_congr_ae (Measure.ae_smul_measure (ae_restrict_of_ae h) _)

lemma avgNorm_cellMean_le [CompleteSpace E] (hM : Bg.CellMean.Stmt) (hl : 0 < l) {G : Plane → E}
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) (i : ℕ) :
    avgNorm 2 z l (cellMean z l i G) ≤ avgNorm 2 z l G :=
  le_of_sq_le (((hM E z l G G hl hG hG).2.2.2.2.1 i).symm ▸ le_self_add)

lemma avgNorm_sub_cellMean_le [CompleteSpace E] (hM : Bg.CellMean.Stmt) (hl : 0 < l) {G : Plane → E}
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) (i : ℕ) :
    avgNorm 2 z l (fun x => G x - cellMean z l i G x) ≤ avgNorm 2 z l G :=
  le_of_sq_le (((hM E z l G G hl hG hG).2.2.2.2.1 i).symm ▸ le_add_self)

lemma posNorm_mono {s s' : ℝ} (h : s ≤ s') (Ψ : Plane → E) :
    posNorm s z l Ψ ≤ posNorm s' z l Ψ := by
  refine ENNReal.rpow_le_rpow (add_le_add le_rfl (ENNReal.tsum_le_tsum fun i => ?_)) (by norm_num)
  gcongr
  norm_num

/-- The norm of order `s` of a field which is constant on the cells of generation `i`. -/
lemma posNorm_cellMean_le [CompleteSpace E] (hM : Bg.CellMean.Stmt) (hl : 0 < l) {s : ℝ}
    (hs : 0 < s) {G : Plane → E} (hG : MemLp G 2 (volume.restrict (openSquare z l))) (i : ℕ) :
    posNorm s z l (cellMean z l i G) ≤
      ENNReal.ofReal (√(1 + ((3 : ℝ) ^ (2 * s) - 1)⁻¹) * (3 : ℝ) ^ (s * i)) *
        avgNorm 2 z l (cellMean z l i G) := by
  obtain ⟨-, h2, -, h4, -, -⟩ := hM E z l G G hl hG hG
  have hq : 1 < (3 : ℝ) ^ (2 * s) := Real.one_lt_rpow (by norm_num) (by positivity)
  have hq' : 0 < (3 : ℝ) ^ (2 * s) - 1 := sub_pos.2 hq
  have hpow : ∀ j : ℕ, (3 : ℝ) ^ (2 * s * j) = ((3 : ℝ) ^ (2 * s)) ^ j := fun j =>
    Real.rpow_mul_natCast (by norm_num) _ _
  set a := avgNorm 2 z l (cellMean z l i G)
  have h1 : fracSq s z l (cellMean z l i G) ≤
      ENNReal.ofReal (((3 : ℝ) ^ (2 * s) - 1)⁻¹ * (3 : ℝ) ^ (2 * s * i)) * a ^ 2 := by
    rw [fracSq, tsum_eq_sum (s := Finset.range i) fun j hj => ?_]
    · calc _ ≤ ∑ j ∈ Finset.range i, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * j)) * a ^ 2 := by
            gcongr
            exact avgNorm_sub_cellMean_le hM hl (h2 i).1 _
        _ = ENNReal.ofReal (∑ j ∈ Finset.range i, (3 : ℝ) ^ (2 * s * j)) * a ^ 2 := by
            rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        _ ≤ _ := by
            gcongr
            simp_rw [hpow]
            rw [geom_sum_eq hq.ne', div_eq_inv_mul]
            gcongr
            linarith
    · have h0 : (fun x => cellMean z l i G x - cellMean z l j (cellMean z l i G) x)
          =ᵐ[volume] fun _ => (0 : E) := by
        filter_upwards [h4 i j (by simpa using hj)] with x hx
        rw [hx, sub_self]
      rw [avgNorm_congr h0]
      simp [avgNorm]
  refine rpow_half_le ?_
  have e : (√(1 + ((3 : ℝ) ^ (2 * s) - 1)⁻¹) * (3 : ℝ) ^ (s * i)) ^ 2 =
      (3 : ℝ) ^ (2 * s * i) + ((3 : ℝ) ^ (2 * s) - 1)⁻¹ * (3 : ℝ) ^ (2 * s * i) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast (by norm_num)]
    push_cast
    rw [show s * i * 2 = 2 * s * i by ring]
    ring
  rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), e,
    ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine add_le_add (le_mul_of_one_le_left' ?_) h1
  rw [ENNReal.one_le_ofReal]
  exact Real.one_le_rpow (by norm_num) (by positivity)

/-- The pairing, with the absolute value. -/
lemma pairing_abs_le (hl : 0 < l) (s : ℝ) {G Ψ : Plane → E} (hΨ : posNorm s z l Ψ ≠ ∞) :
    ENNReal.ofReal |⨍ x in openSquare z l, ⟪G x, Ψ x⟫| ≤ negNorm s z l G * posNorm s z l Ψ := by
  rcases abs_choice (⨍ x in openSquare z l, ⟪G x, Ψ x⟫) with h | h
  · rw [h]; exact Norms.pairing_le hl s hΨ
  · have e : posNorm s z l (fun x => (-1 : ℝ) • Ψ x) = posNorm s z l Ψ := by
      rw [Norms.posNorm_const_smul]; simp
    have h1 := Norms.pairing_le (G := G) hl s (e.symm ▸ hΨ)
    rw [e] at h1
    simp only [inner_smul_right, neg_one_mul, average, integral_neg] at h1
    rw [h]
    exact h1

/-- The norm in `L²` as an average. -/
lemma ofReal_average_norm_sq (hl : 0 < l) {G : Plane → E}
    (hG : MemLp G 2 (volume.restrict (openSquare z l))) :
    ENNReal.ofReal (⨍ x in openSquare z l, ⟪G x, G x⟫) = avgNorm 2 z l G ^ 2 := by
  have hG' := (Norms.memLp_squareMeasure_iff hl).2 hG
  rw [Norms.setAverage_eq_integral, avgNorm, ofReal_integral_eq_lintegral_ofReal
    (hG'.integrable_norm_pow (p := 2) two_ne_zero |>.congr (ae_of_all _ fun x => by simp))
    (ae_of_all _ fun x => real_inner_self_nonneg)]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hG'.aestronglyMeasurable
  norm_num at h
  rw [h]
  refine lintegral_congr fun x => ?_
  rw [real_inner_self_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end FracNorms

open FracNorms in
/-- `b.frac.duality`. -/
theorem Bg.FracDuality.proof_of (hM : Bg.CellMean.Stmt) : Bg.FracDuality.Stmt := by
  intro E _ _ _ s hs _
  refine ⟨√(1 + ((3 : ℝ) ^ (2 * s) - 1)⁻¹), fun z l G hl hG => ⟨fun s' Ψ hss' _ hΨ => ?_,
    fun i => ?_⟩⟩
  · have hm : posNorm s z l Ψ ≤ posNorm s' z l Ψ := posNorm_mono hss' Ψ
    exact (pairing_abs_le hl s (ne_top_of_le_ne_top hΨ hm)).trans (by gcongr)
  · obtain ⟨-, h2, h3, -, -, -⟩ := hM E z l G (cellMean z l i G) hl hG
      (((hM E z l G G hl hG hG).2.1 i).1)
    obtain ⟨h2m, h2e⟩ := h2 i
    set a := avgNorm 2 z l (cellMean z l i G) with ha
    have hat : a ≠ ∞ := ((Norms.memLp_squareMeasure_iff hl).2 h2m).ne
    have hP := posNorm_cellMean_le hM hl hs hG i
    rw [← ha] at hP
    have h5 : a ^ 2 ≤ negNorm s z l G * posNorm s z l (cellMean z l i G) := by
      refine le_trans (le_of_eq ?_) (Norms.pairing_le hl s
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hat) hP))
      rw [ha, ← ofReal_average_norm_sq hl h2m, average, average, integral_smul_measure,
        integral_smul_measure, h2e, h3 i i le_rfl]
    rcases eq_or_ne a 0 with h0 | h0
    · rw [h0]; exact zero_le
    have h6 : a * a ≤ ENNReal.ofReal (√(1 + ((3 : ℝ) ^ (2 * s) - 1)⁻¹) * (3 : ℝ) ^ (s * i)) *
        negNorm s z l G * a := by
      calc a * a = a ^ 2 := (sq a).symm
        _ ≤ _ := h5
        _ ≤ _ := mul_le_mul' le_rfl hP
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_left h0 hat).1 h6

/-- `b.frac.duality`. -/
theorem Bg.FracDuality.proof : Bg.FracDuality.Stmt :=
  Bg.FracDuality.proof_of Bg.CellMean.proof

end PlanarDrift
