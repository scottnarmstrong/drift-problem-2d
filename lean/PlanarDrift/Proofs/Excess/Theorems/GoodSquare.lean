module

public import PlanarDrift.Statements.Excess.Theorems
public import PlanarDrift.Statements.Excess.Main
public import PlanarDrift.Statements.Residual.Main
public import PlanarDrift.Proofs.Excess.Coupling
public import PlanarDrift.Proofs.Elliptic.NormsGrid.L2

/-! Target `Drift.GoodSquare` (§4.6), from `Residual.NextScale` and `Excess.NextScale`: if
`g_r` is small, then the square with centre `0` and side `r` is good at the length `r`, outside an
event of small probability. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PlanarDrift

namespace MainSteps

/-- `r ‖𝐞_r‖_{C^{1/8}} ≤ 3 ‖r𝐞_r‖_{C^{99/100}}` in the normalized norms of a square of side `r`. -/
theorem holderNorm_residual_le {η r K : ℝ} {x : Plane} {b : Drift} (hr : 0 < r) (hK : 0 ≤ K)
    (h : residualNorm η r x b ≤ ENNReal.ofReal K) :
    ENNReal.ofReal r * holderNorm (1 / 8) x r (residual η b r) ≤ ENNReal.ofReal (3 * K) := by
  obtain ⟨h1, h2⟩ := Norms.holderNorm_bounds hr hK h
  have hr8 : 0 < r ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hr _
  have en : ∀ v : Plane, ENNReal.ofReal r * ‖v‖ₑ = ‖r • v‖ₑ := fun v => by
    rw [enorm_smul, Real.enorm_eq_ofReal hr.le]
  unfold holderNorm
  rw [show 3 * K = K + 2 * K by ring, ENNReal.ofReal_add hK (by positivity), mul_add]
  gcongr
  · simp_rw [ENNReal.mul_iSup, en]
    exact iSup₂_le fun y hy => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h1 y hy)
  · simp_rw [ENNReal.mul_iSup]
    refine iSup₂_le fun y hy => iSup₂_le fun y' hy' => ?_
    rw [mul_left_comm, ← mul_div_assoc, en, ← mul_div_assoc, smul_sub]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ← ENNReal.ofReal_mul hr8.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := h2 y hy y' hy'
    set t := ‖y - y'‖ / r with ht
    have ht0 : 0 ≤ t := by positivity
    have ht2 : t ≤ 2 := by
      rw [ht, div_le_iff₀ hr]; exact NormsGrid.norm_sub_le_of_mem_openSquare hy hy'
    have h4 : t ^ (99 / 100 : ℝ) ≤ 2 * t ^ (1 / 8 : ℝ) := by
      have e : t ^ (99 / 100 : ℝ) = t ^ (173 / 200 : ℝ) * t ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg ht0 (by norm_num) (by norm_num)]; norm_num
      rw [e]
      gcongr
      calc t ^ (173 / 200 : ℝ) ≤ 2 ^ (173 / 200 : ℝ) :=
            Real.rpow_le_rpow ht0 ht2 (by norm_num)
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h5 : ‖y - y'‖ ^ (1 / 8 : ℝ) = r ^ (1 / 8 : ℝ) * t ^ (1 / 8 : ℝ) := by
      rw [← Real.mul_rpow hr.le ht0, ht, mul_div_cancel₀ _ hr.ne']
    rw [h5]
    calc _ ≤ r ^ (1 / 8 : ℝ) * (K * (2 * t ^ (1 / 8 : ℝ))) := by
          gcongr; exact h3.trans (by gcongr)
      _ = _ := by ring

/-- Only the square itself occurs in the second clause of Definition 3.5 if `S = r`. -/
theorem isGoodAt_of {μ : Measure Drift} {η r δ K : ℝ} {b : Drift} (hr : 0 < r) (hK : 0 ≤ K)
    (h1 : residualNorm η r 0 b ≤ ENNReal.ofReal K) (hKδ : 3 * K ≤ δ)
    (h2 : gaugeExcess μ η r 0 r b ≤ ENNReal.ofReal δ) : IsGoodAt μ η r δ 0 r b := by
  refine ⟨(holderNorm_residual_le hr hK h1).trans (ENNReal.ofReal_le_ofReal hKδ), ?_⟩
  rintro z ⟨y, hy, hy'⟩
  have hz : z = 0 := by
    funext i
    have a1 := abs_lt.1 (hy i)
    have a2 := abs_lt.1 (hy' i)
    simp only [latticePoint, PiLp.smul_apply, PiLp.zero_apply, zero_add,
      smul_eq_mul, sub_zero] at a1 a2
    have a3 : r * (z i : ℝ) < r * 1 := by linarith only [a1.1, a2.2]
    have a4 : r * (-1) < r * (z i : ℝ) := by linarith only [a1.2, a2.1]
    have a5 : (z i : ℝ) < 1 := lt_of_mul_lt_mul_left a3 hr.le
    have a6 : (-1 : ℝ) < z i := lt_of_mul_lt_mul_left a4 hr.le
    have a7 : z i < 1 := by exact_mod_cast a5
    have a8 : -1 < z i := by exact_mod_cast a6
    simp only [Pi.zero_apply]
    omega
  have e : (0 : Plane) + r • latticePoint z = 0 := by
    rw [hz]; ext i; simp [latticePoint]
  rw [e]
  exact h2

/-- The probability that the square is not good. -/
theorem measure_not_good_le {μ : Measure Drift} {η r δ K K' p p' ε : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hKδ : 3 * K ≤ δ) (hKδ' : K' ≤ δ) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hε : p + p' ≤ ε)
    (h1 : μ {b | ENNReal.ofReal K < residualNorm η r 0 b} ≤ ENNReal.ofReal p)
    (h2 : μ {b | ENNReal.ofReal K' < gaugeExcess μ η r 0 r b} ≤ ENNReal.ofReal p') :
    μ {b | ¬IsGoodAt μ η r δ 0 r b} ≤ ENNReal.ofReal ε := by
  have hsub : {b | ¬IsGoodAt μ η r δ 0 r b} ⊆ {b | ENNReal.ofReal K < residualNorm η r 0 b} ∪
      {b | ENNReal.ofReal K' < gaugeExcess μ η r 0 r b} := by
    intro b hb
    by_contra hneg
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hneg
    exact hb (isGoodAt_of hr hK hneg.1 hKδ (hneg.2.trans (ENNReal.ofReal_le_ofReal hKδ')))
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal p + ENNReal.ofReal p' := add_le_add h1 h2
    _ = ENNReal.ofReal (p + p') := (ENNReal.ofReal_add hp hp').symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hε

/-- A Gaussian tail is small for a large argument. -/
theorem eventually_gauss_le (C : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, C * Real.exp (-(c * T ^ 2)) ≤ ε := by
  have h1 : Tendsto (fun T : ℝ => c * T ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop hc
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
  rw [mul_zero] at h2
  exact h2.eventually (Iic_mem_nhds hε)

/-- `(log r)^{-1/2}` as a square root. -/
theorem rpow_neg_half {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 / 2) : ℝ) = (√x)⁻¹ := by
  rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

/-- For `r < 2η^{-2/5}` the fourth root of `g_r` is at most a multiple of `(log r)^{-1/2}`. -/
theorem fourth_root_coupling_le {η Q r : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hQ : 0 < Q) (hr : 1 < r)
    (hrη : r < 2 * η ^ (-(2 / 5) : ℝ)) :
    √√(coupling η Q r) ≤ √(2 * √(Q / (4 * Real.pi))) * (√(Real.log r))⁻¹ := by
  have hl : 0 < Real.log r := Real.log_pos hr
  have h1 : √(coupling η Q r) ≤ η * √(Q / (4 * Real.pi)) := by
    calc √(coupling η Q r) ≤ √(η ^ 2 * (Q / (4 * Real.pi))) := by
          refine Real.sqrt_le_sqrt ((coupling_le_g0 hη hQ r).trans_eq ?_); ring
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη.le]
  have h2 : η * Real.log r ≤ 2 := by
    have a1 : Real.log r ≤ Real.log 2 + -(2 / 5) * Real.log η := by
      rw [← Real.log_rpow hη, ← Real.log_mul two_ne_zero (by positivity)]
      exact Real.log_le_log (zero_lt_one.trans hr) hrη.le
    have a2 : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
    have a3 : -Real.log η ≤ η⁻¹ - 1 := by
      rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.2 hη)
    have a4 : Real.log r ≤ 1 + η⁻¹ := by
      have : 0 ≤ η⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hη).2 hη1)
      linarith only [this, a1, a2, a3]
    calc η * Real.log r ≤ η * (1 + η⁻¹) := by gcongr
      _ = η + 1 := by field_simp
      _ ≤ 2 := by linarith only [hη1]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← Real.sqrt_mul (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc √(coupling η Q r) * Real.log r ≤ η * √(Q / (4 * Real.pi)) * Real.log r := by gcongr
    _ = η * Real.log r * √(Q / (4 * Real.pi)) := by ring
    _ ≤ _ := by gcongr

/-- `g^{1/2} log g⁻¹ ≤ 4 g^{1/4}`. -/
theorem sqrt_mul_log_inv_le {g : ℝ} (hg : 0 < g) : √g * Real.log g⁻¹ ≤ 4 * √√g := by
  have h := Real.log_le_rpow_div (inv_pos.2 hg).le (by norm_num : (0 : ℝ) < 1 / 4)
  have e : g⁻¹ ^ (1 / 4 : ℝ) = (√√g)⁻¹ := by
    rw [Real.inv_rpow hg.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hg.le]
    norm_num
  have hs : 0 < √√g := by positivity
  rw [e] at h
  calc √g * Real.log g⁻¹ ≤ √g * ((√√g)⁻¹ / (1 / 4)) := by gcongr
    _ = √√g * √√g * ((√√g)⁻¹ / (1 / 4)) := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg g)]
    _ = _ := by field_simp

end MainSteps

open MainSteps

/-- §4.6: if `g_r` is small, then the square is good with a large probability. -/
theorem Drift.GoodSquare.proof_of (hR : Residual.NextScale.Stmt) (hE : Excess.NextScale.Stmt) :
    Drift.GoodSquare.Stmt := by
  intro μ _ Q hQ
  have hQ0 := hQ.nondegenerate
  obtain ⟨C₁, c₁, P₁, hC₁, hc₁, hP₁, hR⟩ := hR μ Q hQ
  obtain ⟨C₂, c₂, P₂, hC₂, hc₂, hP₂, hE⟩ := hE μ Q hQ
  refine ⟨max P₁ P₂, fun Cst P hCst hP => ?_⟩
  have hP1 : 1 ≤ P := hP₁.trans ((le_max_left _ _).trans hP)
  obtain ⟨η₁, hη₁, hR⟩ := hR Cst P hCst ((le_max_left _ _).trans hP)
  obtain ⟨η₂, hη₂, hE⟩ := hE Cst P hCst ((le_max_right _ _).trans hP)
  refine ⟨min 1 (min η₁ η₂), by positivity, fun ε δ₀ hε hδ₀ => ?_⟩
  obtain ⟨T, hT0, hT₁, hT₂⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_gauss_le C₁ hc₁ (by positivity : 0 < ε / 4)).and
      (eventually_gauss_le C₂ hc₂ (by positivity : 0 < ε / 4)))).exists
  set A := 3 * T + C₂ * (1 + T) with hA
  have hA0 : 0 < A := by positivity
  set B := 12 * Cst * √P with hB
  have hCst0 : 0 < Cst := by linarith
  have hP0 : 0 < P := by linarith
  have hB0 : 0 < B := by positivity
  set D := √(2 * √(Q / (4 * Real.pi))) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨min (Real.exp (-1)) (min (ε / 6) (min ((δ₀ / A) ^ 2) (((δ₀ / B) ^ 2) ^ 2))), A + B * D,
    by positivity, ?_⟩
  rintro η ⟨hη0, hη⟩ hind r hr hgc
  simp only [le_min_iff] at hη hgc
  obtain ⟨g1, g2, g3, g4⟩ := hgc
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hl : 0 < Real.log r := Real.log_pos hr
  have hglog := coupling_mul_log_le hη0 hQ0 hr.le
  have hg := coupling_pos hη0 hQ0 r
  have hroot := fourth_root_coupling_le (r := r) hη0 hη.1 hQ0 hr
  have hindr := hind r hr.le r ⟨hr.le, le_rfl⟩
  have hRr := fun h => hR η ⟨hη0, hη.2.1⟩ (r / 2) h
  have hEr := fun h => hE η ⟨hη0, hη.2.2⟩ (r / 2) h
  set g := coupling η Q r with hgd
  have hg1 : g ≤ 1 := g1.trans (Real.exp_le_one_iff.2 (by norm_num))
  have hpow : ∀ a : ℝ, 1 ≤ a → g ^ a ≤ g := fun a ha => by
    simpa using Real.rpow_le_rpow_of_exponent_ge hg hg1 ha
  have hs : 0 < √g := Real.sqrt_pos.2 hg
  rw [rpow_neg_half hl.le]
  have hli : 0 < (√(Real.log r))⁻¹ := by positivity
  rcases le_or_gt (2 * η ^ (-(2 / 5) : ℝ)) r with hrη | hrη
  · -- the propositions with `r / 2`
    have h2 : η ^ (-(2 / 5) : ℝ) ≤ r / 2 := (le_div_iff₀' two_pos).2 hrη
    have h1 : 1 ≤ r / 2 := h2.trans'
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη.1 (by norm_num))
    have hmem : r ∈ Icc (r / 2) (2 * (r / 2)) :=
      ⟨half_le_self hr0.le, (mul_div_cancel₀ r two_ne_zero).ge⟩
    refine ⟨A * √g, by positivity, ?_, ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ hA0]
      exact Real.sqrt_le_iff.2 ⟨by positivity, g3⟩
    · have a1 : √g ≤ (√(Real.log r))⁻¹ := by
        rw [← Real.sqrt_inv]
        refine Real.sqrt_le_sqrt ?_
        rwa [← one_div, le_div_iff₀ hl]
      calc A * √g ≤ A * (√(Real.log r))⁻¹ := mul_le_mul_of_nonneg_left a1 hA0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hB0.le hD0)) hli.le
    · refine measure_not_good_le hr0 (by positivity) ?_ ?_ (by positivity) (by positivity) ?_
        (hRr h2 (hind _ h1) r hmem 0 T hT0) (hEr h2 (hind _ h1) r hmem 0 T hT0)
      · rw [hA, add_mul, mul_assoc]
        exact le_add_of_nonneg_right (by positivity)
      · rw [hA, add_mul]
        exact le_add_of_nonneg_left (by positivity)
      · have b1 := hpow (3 * P) (by linarith only [hP1])
        have b2 := hpow (P + 1) (by linarith only [hP1])
        linarith only [b1, b2, g2, hT₁, hT₂]
  · -- the induction statement at the length `r`
    set L := Real.log g⁻¹ with hL
    have hL1 : 1 ≤ L := by
      have := Real.log_le_log hg g1
      rw [Real.log_exp] at this
      rw [hL, Real.log_inv]; linarith only [this]
    have hexp : Real.exp (-(P * L)) = g ^ P := by
      rw [Real.rpow_def_of_pos hg, hL, Real.log_inv]; congr 1; ring
    have hPL : 0 ≤ P * L := mul_nonneg hP0.le (zero_le_one.trans hL1)
    have h1 := hindr.residual_tail 0 (P * L) (one_le_mul_of_one_le_of_one_le hP1 hL1)
      (by linarith only [hPL])
    have h2 := hindr.excess_tail 0
    rw [hexp] at h1
    have hroot := hroot hrη
    have hsl := sqrt_mul_log_inv_le hg
    have hgP := hpow P hP1
    have t1 : √(P * L * g) ≤ √P * (√g * L) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt hP0.le, Real.sq_sqrt hg.le]
      calc P * L * g = P * (g * (L * 1)) := by ring
        _ ≤ P * (g * (L * L)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hL1 (zero_le_one.trans hL1)) hg.le) hP0.le
        _ = _ := by ring
    have t2 : √(P * g) * L = √P * (√g * L) := by rw [Real.sqrt_mul hP0.le]; ring
    have t3 : 3 * (Cst * (√P * (√g * L))) ≤ B * √√g :=
      calc 3 * (Cst * (√P * (√g * L))) ≤ 3 * (Cst * (√P * (4 * √√g))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsl (Real.sqrt_nonneg _)) hCst0.le) (by norm_num)
        _ = _ := by rw [hB]; ring
    have t4 : 0 ≤ Cst * (√P * (√g * L)) := by positivity
    refine ⟨B * √√g, by positivity, ?_, ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ hB0]
      exact Real.sqrt_le_iff.2 ⟨by positivity, Real.sqrt_le_iff.2 ⟨by positivity, g4⟩⟩
    · calc B * √√g ≤ B * (D * (√(Real.log r))⁻¹) := mul_le_mul_of_nonneg_left hroot hB0.le
        _ = B * D * (√(Real.log r))⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA0.le) hli.le
    · refine measure_not_good_le hr0 (by positivity) (le_trans ?_ t3) ?_ (by positivity)
        (by positivity) ?_ h1 h2
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1 hCst0.le) zero_le_three
      · rw [mul_assoc, t2]; exact (le_mul_of_one_le_left t4 (by norm_num)).trans t3
      · linarith only [hgP, g2, hε]

end PlanarDrift
