module

public import PlanarDrift.Statements.Model.Theorems
public import PlanarDrift.Proofs.Excess.Theorems.GoodSquare

/-! Target `Drift.OneScale` (4.10), §4.6, Step 1 of the proof of Theorem A, from
`Residual.NextScale` and `Excess.NextScale`. For `r ≥ 2η^{-2/5}` the two propositions are used with
`r / 2` in place of `R`; for smaller `r` the clauses (R), with `q = P log g_r⁻¹`, and (E) of
`InductionAt`. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PlanarDrift

namespace OneScaleStep

/-- The sum of the two norms is large only if one of them is large. -/
theorem measure_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F G : Ω → ℝ≥0∞}
    {t a a' p p' q : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (ht : a + a' ≤ t) (hp : 0 ≤ p)
    (hp' : 0 ≤ p') (hq : p + p' ≤ q)
    (h1 : μ {b | ENNReal.ofReal a < F b} ≤ ENNReal.ofReal p)
    (h2 : μ {b | ENNReal.ofReal a' < G b} ≤ ENNReal.ofReal p') :
    μ {b | ENNReal.ofReal t < F b + G b} ≤ ENNReal.ofReal q := by
  have hsub : {b | ENNReal.ofReal t < F b + G b} ⊆
      {b | ENNReal.ofReal a < F b} ∪ {b | ENNReal.ofReal a' < G b} := by
    intro b hb
    by_contra hneg
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hneg
    refine absurd (show ENNReal.ofReal t < F b + G b from hb) (not_lt.2 ?_)
    calc F b + G b ≤ ENNReal.ofReal a + ENNReal.ofReal a' := add_le_add hneg.1 hneg.2
      _ = ENNReal.ofReal (a + a') := (ENNReal.ofReal_add ha ha').symm
      _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal ht
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal p + ENNReal.ofReal p' := add_le_add h1 h2
    _ = ENNReal.ofReal (p + p') := (ENNReal.ofReal_add hp hp').symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hq

/-- A power of `g ≤ (log r)⁻¹` with an exponent at least `101`. -/
theorem rpow_le_inv_log_pow {g l a : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hgl : g ≤ l⁻¹)
    (ha : 101 ≤ a) : g ^ a ≤ (l ^ 101)⁻¹ := by
  calc g ^ a ≤ g ^ ((101 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hg hg1 (by exact_mod_cast ha)
    _ = g ^ 101 := Real.rpow_natCast g 101
    _ ≤ (l⁻¹) ^ 101 := pow_le_pow_left₀ hg.le hgl 101
    _ = _ := inv_pow l 101

/-- The clauses (R) and (E) give a bound of the order of `g_r^{1/2} log g_r⁻¹`. -/
theorem clause_bound_le {g Cst P : ℝ} (hg : 0 < g) (hCst : 0 ≤ Cst) (hP : 0 ≤ P)
    (hL : 1 ≤ Real.log g⁻¹) :
    Cst * √(P * Real.log g⁻¹ * g) + Cst * √(P * g) * Real.log g⁻¹ ≤ 8 * Cst * √P * √√g := by
  set L := Real.log g⁻¹ with hLd
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hsl : √g * L ≤ 4 * √√g := MainSteps.sqrt_mul_log_inv_le hg
  have t1 : √(P * L * g) ≤ √P * (√g * L) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hg.le]
    calc P * L * g = P * (g * (L * 1)) := by ring
      _ ≤ P * (g * (L * L)) := by gcongr
      _ = _ := by ring
  have t2 : Cst * √(P * g) * L = Cst * (√P * (√g * L)) := by rw [Real.sqrt_mul hP]; ring
  calc Cst * √(P * L * g) + Cst * √(P * g) * L
      ≤ Cst * (√P * (√g * L)) + Cst * (√P * (√g * L)) := by
        rw [t2]; gcongr
    _ ≤ Cst * (√P * (4 * √√g)) + Cst * (√P * (4 * √√g)) := by gcongr
    _ = _ := by ring

end OneScaleStep

open OneScaleStep

/-- (4.10), §4.6: the norm of the residual plus the excess at one scale. -/
theorem Drift.OneScale.proof_of (hR : Residual.NextScale.Stmt) (hE : Excess.NextScale.Stmt) :
    Drift.OneScale.Stmt := by
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨C₁, c₁, P₁, hC₁, hc₁, -, hR⟩ := hR μ Q hQ
  obtain ⟨C₂, c₂, P₂, hC₂, hc₂, -, hE⟩ := hE μ Q hQ
  refine ⟨max 101 (max P₁ P₂), fun Cst P hCst hP => ?_⟩
  have hP101 : 101 ≤ P := (le_max_left _ _).trans hP
  have hP12 : max P₁ P₂ ≤ P := (le_max_right _ _).trans hP
  obtain ⟨η₁, hη₁, hR⟩ := hR Cst P hCst ((le_max_left _ _).trans hP12)
  obtain ⟨η₂, hη₂, hE⟩ := hE Cst P hCst ((le_max_right _ _).trans hP12)
  have hCst0 : 0 < Cst := zero_lt_one.trans_le hCst
  have hP0 : 0 < P := by linarith only [hP101]
  have hqQ : 0 < Q / (4 * Real.pi) := by positivity
  set η₃ := Real.exp (-1) / (Q / (4 * Real.pi)) with hη₃
  have hη₃0 : 0 < η₃ := by positivity
  set D := √(2 * √(Q / (4 * Real.pi))) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  set B := 8 * Cst * √P * D with hB
  have hB0 : 0 ≤ B := by positivity
  set C := C₁ + C₂ + B + 3 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, min c₁ c₂, min (min 1 η₃) (min η₁ η₂), hC0, lt_min hc₁ hc₂, by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ hind r hr x T hT
  simp only [le_min_iff] at hη
  obtain ⟨⟨hη1, hηe⟩, hηR, hηE⟩ := hη
  have hr1 : 1 < r := by linarith only [hr]
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hl : 0 < Real.log r := Real.log_pos hr1
  have hg := coupling_pos hη0 hQ0 r
  have hglog := coupling_mul_log_le hη0 hQ0 hr1.le
  have hge : coupling η Q r ≤ Real.exp (-1) := by
    refine (coupling_le_g0 hη0 hQ0 r).trans ?_
    have h1 : η ^ 2 ≤ η₃ := (pow_le_of_le_one hη0.le hη1 two_ne_zero).trans hηe
    rw [hη₃, le_div_iff₀ hqQ] at h1
    exact le_of_eq_of_le (by ring) h1
  have hroot := MainSteps.fourth_root_coupling_le (r := r) hη0 hη1 hQ0 hr1
  have hindr := hind r hr1.le r ⟨hr1.le, le_rfl⟩
  have hRr := fun h => hR η ⟨hη0, hηR⟩ (r / 2) h
  have hEr := fun h => hE η ⟨hη0, hηE⟩ (r / 2) h
  set g := coupling η Q r with hgd
  have hg1 : g ≤ 1 := hge.trans (Real.exp_le_one_iff.2 (by norm_num))
  have hgl : g ≤ (Real.log r)⁻¹ := by rwa [← one_div, le_div_iff₀ hl]
  have hsl : 0 < √(Real.log r) := Real.sqrt_pos.2 hl
  have h1T : 1 ≤ 1 + T := le_add_of_nonneg_right hT
  have hinv : 0 ≤ (Real.log r ^ 101)⁻¹ := by positivity
  rw [div_eq_mul_inv C (Real.log r ^ 101)]
  rcases le_or_gt (2 * η ^ (-(2 / 5) : ℝ)) r with hrη | hrη
  · -- the propositions with `r / 2`
    have h2 : η ^ (-(2 / 5) : ℝ) ≤ r / 2 := (le_div_iff₀' two_pos).2 hrη
    have h1 : 1 ≤ r / 2 := by linarith only [hr]
    have hmem : r ∈ Icc (r / 2) (2 * (r / 2)) :=
      ⟨half_le_self hr0.le, (mul_div_cancel₀ r two_ne_zero).ge⟩
    have a1 : √g ≤ (√(Real.log r))⁻¹ := by
      rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hgl
    have hres := hRr h2 (hind _ h1) r hmem x T hT
    have hexc := hEr h2 (hind _ h1) r hmem x T hT
    refine measure_add_le (by positivity) (by positivity) ?_ (by positivity) (by positivity) ?_
      hres hexc
    · have a2 : T + C₂ * (1 + T) ≤ C * (1 + T) := by
        have : C₂ + 1 ≤ C := by rw [hC]; linarith only [hC₁, hB0]
        calc T + C₂ * (1 + T) ≤ (C₂ + 1) * (1 + T) := by linarith only
          _ ≤ C * (1 + T) := by gcongr
      calc T * √g + C₂ * (1 + T) * √g = (T + C₂ * (1 + T)) * √g := by ring
        _ ≤ C * (1 + T) * (√(Real.log r))⁻¹ :=
          mul_le_mul a2 a1 (Real.sqrt_nonneg _) (by positivity)
        _ = _ := (div_eq_mul_inv _ _).symm
    · have b1 := rpow_le_inv_log_pow (a := 3 * P) hg hg1 hgl (by linarith only [hP101])
      have b2 := rpow_le_inv_log_pow (a := P + 1) hg hg1 hgl (by linarith only [hP101])
      have e1 : C₁ * Real.exp (-(c₁ * T ^ 2)) ≤ C₁ * Real.exp (-(min c₁ c₂ * T ^ 2)) := by
        gcongr; exact min_le_left _ _
      have e2 : C₂ * Real.exp (-(c₂ * T ^ 2)) ≤ C₂ * Real.exp (-(min c₁ c₂ * T ^ 2)) := by
        gcongr; exact min_le_right _ _
      have e3 : (C₁ + C₂) * Real.exp (-(min c₁ c₂ * T ^ 2)) ≤
          C * Real.exp (-(min c₁ c₂ * T ^ 2)) := by
        gcongr; rw [hC]; linarith only [hB0]
      have e4 : 3 * (Real.log r ^ 101)⁻¹ ≤ C * (Real.log r ^ 101)⁻¹ := by
        gcongr; rw [hC]; linarith only [hB0, hC₁, hC₂]
      linarith only [b1, b2, e1, e2, e3, e4]
  · -- the induction statement at the length `r`
    set L := Real.log g⁻¹ with hL
    have hL1 : 1 ≤ L := by
      have := Real.log_le_log hg hge
      rw [Real.log_exp] at this
      rw [hL, Real.log_inv]; linarith only [this]
    have hexp : Real.exp (-(P * L)) = g ^ P := by
      rw [Real.rpow_def_of_pos hg, hL, Real.log_inv]; congr 1; ring
    have hPL : 0 ≤ P * L := mul_nonneg hP0.le (zero_le_one.trans hL1)
    have h1 := hindr.residual_tail x (P * L)
      (one_le_mul_of_one_le_of_one_le (le_trans (by norm_num) hP101) hL1)
      (by linarith only [hPL])
    have h2 := hindr.excess_tail x
    rw [hexp] at h1
    have hgP := rpow_le_inv_log_pow (a := P) hg hg1 hgl hP101
    refine measure_add_le (by positivity)
      (mul_nonneg (by positivity) (zero_le_one.trans hL1)) ?_ (by positivity) (by positivity) ?_
      h1 h2
    · calc Cst * √(P * L * g) + Cst * √(P * g) * L ≤ 8 * Cst * √P * √√g :=
            OneScaleStep.clause_bound_le hg hCst0.le hP0.le hL1
        _ ≤ 8 * Cst * √P * (D * (√(Real.log r))⁻¹) :=
            mul_le_mul_of_nonneg_left (hroot hrη) (by positivity)
        _ = B * (√(Real.log r))⁻¹ := by rw [hB]; ring
        _ ≤ C * (1 + T) * (√(Real.log r))⁻¹ := by
            gcongr
            calc B ≤ C := by rw [hC]; linarith only [hC₁, hC₂]
              _ ≤ C * (1 + T) := le_mul_of_one_le_right hC0.le h1T
        _ = _ := (div_eq_mul_inv _ _).symm
    · have e3 : 0 ≤ C * Real.exp (-(min c₁ c₂ * T ^ 2)) := by positivity
      have e4 : 2 * (Real.log r ^ 101)⁻¹ ≤ C * (Real.log r ^ 101)⁻¹ := by
        gcongr; rw [hC]; linarith only [hB0, hC₁, hC₂]
      linarith only [hgP, e3, e4]

end PlanarDrift
