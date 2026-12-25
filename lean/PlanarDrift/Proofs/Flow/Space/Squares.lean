module

public import PlanarDrift.Proofs.Elliptic.NormsGrid.Changes
public import PlanarDrift.Proofs.Flow.Space.Basic
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! The norms of `H^{9/10}` in squares of very different sides (`b.s7.localspace`, §7.1,
§7.2): the extension by zero and the restriction are bounded by a power of the larger side.
This is `TK.GridChange.Stmt` with ratio three, applied once for each power of three. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift.FlowSpace

variable {z z' : Plane} {l l' : ℝ}

/-- The change of the square for the norm of negative order, with a power of the side. -/
theorem exists_negNorm_indicator_le : ∃ C : ℕ, ∀ (z z' : Plane) (l l' L : ℝ), 1 ≤ l → 1 ≤ l' →
    l ≤ L → l' ≤ L → ∀ G : Plane → Plane,
      negNorm (1 / 10) z' l' ((openSquare z l).indicator G) ≤
        ENNReal.ofReal (C * L ^ C) * negNorm (1 / 10) z l G := by
  obtain ⟨K, hK, h⟩ := TK.GridChange.proof (1 / 10) 3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, K ≤ 3 ^ a := (pow_unbounded_of_one_lt K (by norm_num)).imp
    fun _ h => h.le
  have hs (z z' : Plane) (l l' : ℝ) (hl : 0 < l) (hl' : 0 < l') (h1 : l ≤ 3 * l')
      (h2 : l' ≤ 3 * l) (G : Plane → Plane) :
      negNorm (1 / 10) z' l' ((openSquare z l).indicator G) ≤
        ENNReal.ofReal (3 ^ a) * negNorm (1 / 10) z l G :=
    ((h Plane z z' l l' hl hl' h1 h2 G).2).trans (by gcongr)
  have hup (z : Plane) (l : ℝ) (hl : 0 < l) (G : Plane → Plane) (n : ℕ) :
      negNorm (1 / 10) z (3 ^ n * l) ((openSquare z l).indicator G) ≤
        ENNReal.ofReal ((3 ^ n) ^ a) * negNorm (1 / 10) z l G := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul, one_pow, ENNReal.ofReal_one]
      rw [Norms.negNorm_congr _ (Norms.indicator_ae z l G)]
    | succ n ih =>
      have hn : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
      have h1 := hs z z (3 ^ n * l) (3 ^ (n + 1) * l) (by positivity) (by positivity)
        (by rw [pow_succ]; nlinarith) (by rw [pow_succ]; linarith) ((openSquare z l).indicator G)
      rw [indicator_indicator, inter_eq_self_of_subset_right
        (Hoelder.openSquare_mono z (by nlinarith))] at h1
      refine h1.trans ((mul_le_mul_right ih _).trans_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
  have hdown (z : Plane) (l : ℝ) (hl : 0 < l) (G : Plane → Plane) (n : ℕ) :
      negNorm (1 / 10) z l G ≤
        ENNReal.ofReal ((3 ^ n) ^ a) * negNorm (1 / 10) z (3 ^ n * l) G := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
      have h1 := hs z z (3 ^ (n + 1) * l) (3 ^ n * l) (by positivity) (by positivity)
        (by rw [pow_succ]; linarith) (by rw [pow_succ]; nlinarith) G
      have h2 : (openSquare z (3 ^ (n + 1) * l)).indicator G
          =ᵐ[volume.restrict (openSquare z (3 ^ n * l))] G := by
        refine (ae_restrict_iff' (Norms.isOpen_openSquare _ _).measurableSet).2
          (.of_forall fun x hx => indicator_of_mem (Hoelder.openSquare_mono z ?_ hx) _)
        rw [pow_succ]; nlinarith
      rw [Norms.negNorm_congr _ h2] at h1
      refine ih.trans ((mul_le_mul_right h1 _).trans_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
  have hexp (t : ℝ) (ht : 1 ≤ t) : ∃ n : ℕ, (3 : ℝ) ^ n ≤ t ∧ t < 3 ^ (n + 1) :=
    exists_nat_pow_near ht (by norm_num)
  refine ⟨max a (3 ^ a), fun z z' l l' L hl hl' hL hL' G => ?_⟩
  have hL1 : 1 ≤ L := hl.trans hL
  -- both cases give `n + 1` steps with `3 ^ n ≤ L`
  have hfin (n : ℕ) (hn : (3 : ℝ) ^ n ≤ L) :
      ENNReal.ofReal (3 ^ a) * ENNReal.ofReal ((3 ^ n) ^ a) ≤
        ENNReal.ofReal ((max a (3 ^ a) : ℕ) * L ^ max a (3 ^ a)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact_mod_cast le_max_right a (3 ^ a)
    · exact (pow_le_pow_left₀ (by positivity) hn a).trans (pow_le_pow_right₀ hL1 (le_max_left _ _))
  rcases le_total l l' with hll | hll
  · obtain ⟨n, h1, h2⟩ := hexp (l' / l) ((one_le_div (by linarith)).2 hll)
    rw [le_div_iff₀ (by linarith)] at h1
    rw [div_lt_iff₀ (by linarith), pow_succ] at h2
    have h3 := hs z z' (3 ^ n * l) l' (by positivity) (by linarith) (by linarith) (by linarith)
      ((openSquare z l).indicator G)
    have hn : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    rw [indicator_indicator, inter_eq_self_of_subset_right
      (Hoelder.openSquare_mono z (by nlinarith))] at h3
    refine h3.trans ((mul_le_mul_right (hup z l (by linarith) G n) _).trans ?_)
    rw [← mul_assoc]
    gcongr
    exact hfin n (by nlinarith)
  · obtain ⟨n, h1, h2⟩ := hexp (l / l') ((one_le_div (by linarith)).2 hll)
    rw [le_div_iff₀ (by linarith)] at h1
    rw [div_lt_iff₀ (by linarith), pow_succ] at h2
    have h3 := hs z z' l (3 ^ n * l') (by linarith) (by positivity) (by linarith) (by linarith) G
    refine (hdown z' l' (by linarith) _ n).trans ((mul_le_mul_right h3 _).trans ?_)
    rw [← mul_assoc, mul_comm (ENNReal.ofReal ((3 ^ n) ^ a))]
    gcongr
    exact hfin n (by nlinarith)

theorem avgNorm_eq_eLpNorm (z : Plane) (hl : 0 < l) {E : Type*} [NormedAddCommGroup E]
    (f : Plane → E) :
    avgNorm 2 z l f = ENNReal.ofReal l⁻¹ * eLpNorm f 2 (volume.restrict (openSquare z l)) := by
  have h0 : ENNReal.ofReal (l ^ 2)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [avgNorm, Triadic.squareMeasure_eq_smul z hl, eLpNorm_smul_measure_of_ne_zero h0, smul_eq_mul,
    ENNReal.ofReal_rpow_of_pos (by positivity)]
  congr 2
  rw [show (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 by simp, ← Real.sqrt_eq_rpow, Real.sqrt_inv,
    Real.sqrt_sq hl.le]

theorem avgNorm_indicator_le (hl : 0 < l) (hl' : 0 < l') {E : Type*} [NormedAddCommGroup E]
    (f : Plane → E) : avgNorm 2 z' l' ((openSquare z l).indicator f) ≤
      ENNReal.ofReal (l / l') * avgNorm 2 z l f := by
  rw [avgNorm_eq_eLpNorm z' hl', avgNorm_eq_eLpNorm z hl, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have e : l / l' * l⁻¹ = l'⁻¹ := by field_simp
  rw [e]
  gcongr
  calc _ ≤ eLpNorm ((openSquare z l).indicator f) 2 volume := eLpNorm_restrict_le _ _ _ _
    _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict (Norms.isOpen_openSquare z l).measurableSet

/-- The change of the square for the norm of `H^{9/10}`, with a power of the side. -/
theorem exists_funNorm_indicator_le : ∃ C : ℕ, ∀ (z z' : Plane) (l l' L : ℝ), 1 ≤ l → 1 ≤ l' →
    l ≤ L → l' ≤ L → ∀ (f : Plane → ℝ) (p : Plane → Plane),
      funNorm (1 / 10) z' l' ((openSquare z l).indicator f) ((openSquare z l).indicator p) ≤
        ENNReal.ofReal (C * L ^ C) * funNorm (1 / 10) z l f p := by
  obtain ⟨C, h⟩ := exists_negNorm_indicator_le
  refine ⟨C + 1, fun z z' l l' L hl hl' hL hL' f p => ?_⟩
  have hL1 : 1 ≤ L := hl.trans hL
  have h1 : (1 : ℝ) ≤ L ^ C := one_le_pow₀ hL1
  have hC : (0 : ℝ) ≤ C := by positivity
  push_cast
  rw [funNorm, funNorm, mul_add]
  refine add_le_add ((avgNorm_indicator_le (by linarith) (by linarith) f).trans ?_) ?_
  · gcongr
    rw [div_le_iff₀ (by linarith), pow_succ]
    have h2 : L ≤ L ^ C * L := by nlinarith
    calc l ≤ L ^ C * L := hL.trans h2
      _ ≤ (C + 1) * (L ^ C * L) := by nlinarith [mul_nonneg hC (by positivity : 0 ≤ L ^ C * L)]
      _ ≤ (C + 1) * (L ^ C * L) * l' := le_mul_of_one_le_right (by positivity) hl'
  · refine (mul_le_mul_right (h z z' l l' L hl hl' hL hL' p) _).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    gcongr ENNReal.ofReal ?_ * _
    have h3 : 0 < L ^ C * L := by positivity
    calc l' * (C * L ^ C) ≤ L * (C * L ^ C) := by gcongr
      _ = C * (L ^ C * L) := by ring
      _ ≤ (C + 1) * (L ^ C * L) := by gcongr; linarith
      _ = (C + 1) * L ^ (C + 1) := by rw [pow_succ]
      _ ≤ (C + 1) * L ^ (C + 1) * l := le_mul_of_one_le_right (by positivity) hl

/-- Translations. -/
theorem funNorm_shift (hl : 0 < l) (x : Plane) (f : Plane → ℝ) (p : Plane → Plane) :
    funNorm (1 / 10) 0 l (fun y => f (y + x)) (fun y => p (y + x)) = funNorm (1 / 10) x l f p := by
  have e : ∀ y : Plane, 0 + l • y + x = x + l • y := fun y => by rw [zero_add, add_comm]
  rw [funNorm, funNorm, Norms.avgNorm_eq hl, Norms.negNorm_eq hl, Norms.avgNorm_eq (z := x) hl,
    Norms.negNorm_eq (z := x) hl]
  simp only [e]

end PlanarDrift.FlowSpace
