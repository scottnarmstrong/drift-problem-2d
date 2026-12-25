module

public import PlanarDrift.Statements.Elliptic.NormsGrid
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Straddle
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Schur
public import PlanarDrift.Proofs.Elliptic.NormsGrid.Frac
import PlanarDrift.Proofs.Bg.Hoelder.Square

/-! Proofs of `TK.GridChange.Stmt` (`b.hs.steps`, §6.1 and §6.3: the norms under a change of the
square) and `TK.Scaling.Stmt` ((6.16), §6.3). Both rest on one estimate of the
seminorm on a second square: the boundary layers (`Straddle.lean`) and the test of Schur
(`Schur.lean`). The proofs are those of. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PlanarDrift

namespace NormsGrid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {z z' : Plane} {l l' : ℝ}

/-- The seminorm on a second square through the differences of the averages on the first one. The
number `M` counts the generations by which the cells of the second square are smaller. -/
lemma fracSq_indicator_le (hl : 0 < l) (hl' : 0 < l') {Ψ : Plane → E}
    (hΨ : MemLp Ψ 2 (volume.restrict (openSquare z l))) (s : ℝ) (M : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (h : 4 * l' * 3 ^ M / l ≤ K) :
    fracSq s z' l' ((openSquare z l).indicator Ψ) ≤
      ENNReal.ofReal (l / l') ^ 2 * ENNReal.ofReal K *
        (ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s * M))) * kernSum s ^ 2 *
          ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) *
            avgNorm 2 z l (piece z l Ψ n) ^ 2) := by
  set a : ℕ → ℝ≥0∞ := fun n => avgNorm 2 z l (piece z l Ψ n) with ha
  refine le_trans ?_ (mul_le_mul' le_rfl (tsum_weight_le s M a))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have e : ENNReal.ofReal K = ENNReal.ofReal (√K) ^ 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hK0]
  rw [e, ← mul_pow, ← mul_pow]
  refine pow_le_pow_left' ((avgNorm_grid_le hl hl' hΨ j).trans ?_) 2
  rw [mul_assoc, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal (√K))]
  refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun n => ?_)
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x : ℝ := (3 : ℝ) ^ (-((j : ℝ) + M - n)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hsq : (3 : ℝ) ^ (-((j : ℝ) + M - n) / 2) = √x := by
    rw [Real.sqrt_eq_rpow, hx, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hxe : x = 3 ^ n / (3 ^ j * 3 ^ M) := by
    rw [hx, neg_sub, Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num)]
    simp only [Real.rpow_natCast]
  have h1 : 4 * (l' / 3 ^ j) / (l / 3 ^ n) ≤ K * x := by
    have e1 : 4 * (l' / 3 ^ j) / (l / 3 ^ n) = 4 * l' * 3 ^ M / l * x := by
      rw [hxe]
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_right h hx0
  have h2 : min 1 (4 * (l' / 3 ^ j) / (l / 3 ^ n)) ≤ K * min 1 x := by
    rw [mul_min_of_nonneg _ _ hK0, mul_one]
    exact le_min ((min_le_left _ _).trans hK) ((min_le_right _ _).trans h1)
  rw [hsq]
  refine (Real.sqrt_le_sqrt h2).trans_eq ?_
  rw [Real.sqrt_mul hK0]
  congr 1
  rcases le_total x 1 with h3 | h3
  · rw [min_eq_right h3, min_eq_right (Real.sqrt_le_one.2 h3)]
  · rw [min_eq_left h3, min_eq_left (Real.one_le_sqrt.2 h3), Real.sqrt_one]

/-- The sum of the differences of the averages is bounded by the seminorm. -/
lemma tsum_piece_le (hl : 0 < l) {Ψ : Plane → E}
    (hΨ : MemLp Ψ 2 (volume.restrict (openSquare z l))) (s : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) * avgNorm 2 z l (piece z l Ψ n) ^ 2 ≤
      avgNorm 2 z l (cellMean z l 0 Ψ) ^ 2 +
        ENNReal.ofReal ((3 : ℝ) ^ (2 * s)) * fracSq s z l Ψ := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  refine add_le_add (by simp [piece]) ?_
  rw [fracSq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have e : (3 : ℝ) ^ (2 * s * (n + 1 : ℕ)) = (3 : ℝ) ^ (2 * s) * (3 : ℝ) ^ (2 * s * n) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  rw [e, ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (pow_le_pow_left' (avgNorm_cellMean_sub_le hl (Nat.le_succ n) hΨ) 2))

/-- The part for `P_s` of the change of the square. -/
lemma posNorm_indicator_le {s m : ℝ} (hs : 0 < s) (hs' : s < 1 / 2) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (z z' : Plane) (l l' : ℝ), 0 < l → 0 < l' → l ≤ m * l' → l' ≤ m * l → ∀ Ψ : Plane → E,
        posNorm s z' l' ((openSquare z l).indicator Ψ) ≤
          ENNReal.ofReal C * posNorm s z l Ψ := by
  set A : ℝ≥0∞ := ENNReal.ofReal m ^ 2 *
    (1 + ENNReal.ofReal (4 * m) * kernSum s ^ 2 * ENNReal.ofReal ((3 : ℝ) ^ (2 * s))) with hA
  have hAtop : A ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (kernSum_ne_top hs hs'))) ENNReal.ofReal_ne_top⟩)
  set C : ℝ := A.toReal + 1 with hC
  have hC1 : 1 ≤ C := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  have hAC : A ≤ ENNReal.ofReal C ^ 2 := by
    refine le_trans ?_ (le_self_pow (by simpa using hC1) two_ne_zero)
    rw [← ENNReal.ofReal_toReal hAtop]
    exact ENNReal.ofReal_le_ofReal (by simp [hC])
  refine ⟨C, hC0, fun E _ _ _ z z' l l' hl hl' h1 h2 Ψ => ?_⟩
  rcases eq_or_ne (posNorm s z l Ψ) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by simpa using hC0)]
    exact le_top
  have hΨ := memLp_of_posNorm_ne_top hl htop
  have hratio : ENNReal.ofReal (l / l') ≤ ENNReal.ofReal m :=
    ENNReal.ofReal_le_ofReal ((div_le_iff₀ hl').2 h1)
  have hmain := fracSq_indicator_le (z' := z') hl hl' hΨ s 0 (K := 4 * m) (by linarith)
    (by rw [pow_zero, mul_one, div_le_iff₀ hl]; nlinarith)
  have h30 : (3 : ℝ) ^ (-(2 * s * (0 : ℕ))) = 1 := by simp
  rw [h30, ENNReal.ofReal_one, one_mul] at hmain
  have h9 : 1 ≤ ENNReal.ofReal ((3 : ℝ) ^ (2 * s)) :=
    ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by norm_num) (by linarith))
  have hsum : ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) *
      avgNorm 2 z l (piece z l Ψ n) ^ 2 ≤
        ENNReal.ofReal ((3 : ℝ) ^ (2 * s)) * posNorm s z l Ψ ^ 2 := by
    refine (tsum_piece_le hl hΨ s).trans ?_
    rw [posNorm_sq, mul_add]
    exact add_le_add ((pow_le_pow_left' (avgNorm_cellMean_le hl 0 hΨ) 2).trans
      (le_mul_of_one_le_left' h9)) le_rfl
  have havg : avgNorm 2 z' l' ((openSquare z l).indicator Ψ) ^ 2 ≤
      ENNReal.ofReal m ^ 2 * posNorm s z l Ψ ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left' ?_ 2
    exact (avgNorm_indicator_le hl hl' hΨ.aestronglyMeasurable).trans
      (mul_le_mul' hratio (Norms.avgNorm_le_posNorm s Ψ))
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, posNorm_sq]
  refine le_trans ?_ (mul_le_mul' hAC le_rfl)
  rw [hA, mul_assoc, add_mul, one_mul, mul_add]
  refine add_le_add havg (hmain.trans ?_)
  rw [mul_assoc]
  refine mul_le_mul' (pow_le_pow_left' hratio 2) ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hsum)).trans_eq ?_
  ring

end NormsGrid

open NormsGrid

theorem TK.GridChange.proof : TK.GridChange.Stmt := by
  intro s m hs hs' hm
  obtain ⟨C, hC0, hC⟩ := posNorm_indicator_le hs hs' hm
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  refine ⟨C + m ^ 2 * C, by positivity, fun E _ _ _ z z' l l' hl hl' h1 h2 Ψ => ?_⟩
  refine ⟨(hC E z z' l l' hl hl' h1 h2 Ψ).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (by positivity))) le_rfl), ?_⟩
  refine le_trans ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_left hC0.le : m ^ 2 * C ≤ C + m ^ 2 * C)) le_rfl)
  refine iSup_le fun Φ => iSup_le fun _ => iSup_le fun hΦ => ?_
  set Ξ : Plane → E := (openSquare z' l').indicator Φ with hΞ
  have hΞn : posNorm s z l Ξ ≤ ENNReal.ofReal C := by
    refine (hC E z' z l' l hl' hl h2 h1 Φ).trans ?_
    exact (mul_le_mul' le_rfl hΦ).trans (mul_one _).le
  have hswap : ∫ x in openSquare z' l', ⟪(openSquare z l).indicator Ψ x, Φ x⟫ =
      ∫ x in openSquare z l, ⟪Ψ x, Ξ x⟫ := by
    have e1 : (fun x => ⟪(openSquare z l).indicator Ψ x, Φ x⟫) =
        (openSquare z l).indicator fun x => ⟪Ψ x, Φ x⟫ := by
      funext x
      by_cases hx : x ∈ openSquare z l <;> simp [hx]
    have e2 : (fun x => ⟪Ψ x, Ξ x⟫) = (openSquare z' l').indicator fun x => ⟪Ψ x, Φ x⟫ := by
      funext x
      by_cases hx : x ∈ openSquare z' l' <;> simp [hΞ, hx]
    rw [e1, e2, setIntegral_indicator (measurableSet_openSquare z l),
      setIntegral_indicator (measurableSet_openSquare z' l'), inter_comm]
  have havg : ⨍ x in openSquare z' l', ⟪(openSquare z l).indicator Ψ x, Φ x⟫ =
      (l / l') ^ 2 * ⨍ x in openSquare z l, ⟪Ψ x, Ξ x⟫ := by
    rw [Norms.setAverage_eq_integral, Norms.setAverage_eq_integral,
      integral_squareMeasure _ hl', integral_squareMeasure _ hl, hswap, smul_eq_mul, smul_eq_mul]
    field_simp
  have hpair := Norms.pairing_le (z := z) hl s (G := Ψ) (Ψ := Ξ)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΞn)
  have hratio : (l / l') ^ 2 ≤ m ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hl').2 h1) 2
  rw [havg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal hratio) (hpair.trans ?_)
  rw [mul_comm]
  exact mul_le_mul' hΞn le_rfl

theorem TK.Scaling.proof : TK.Scaling.Stmt := by
  intro s hs hs'
  set S : ℝ := (kernSum s).toReal with hS
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hkS : kernSum s = ENNReal.ofReal S := (ENNReal.ofReal_toReal (kernSum_ne_top hs hs')).symm
  set w : ℝ := (3 : ℝ) ^ (2 * s) with hw
  have hw0 : 0 < w := by positivity
  refine ⟨2 * w * S + 1, by positivity, fun E _ _ _ z z' l t hl ht hsub g => ?_⟩
  have hP : 0 < (t / l) ^ s := Real.rpow_pos_of_pos (div_pos ht hl) s
  rcases eq_or_ne (fracSq s z l g) ∞ with htop | htop
  · have : fracSemi s z l g = ∞ := by
      rw [fracSemi, htop, ENNReal.top_rpow_of_pos (by norm_num)]
    rw [this, ENNReal.mul_top (by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity)]
    exact le_top
  have hg := memLp_of_fracSq_ne_top hl htop
  have htl : t ≤ l := by
    have h := measure_mono (μ := volume) hsub
    rw [Hoelder.volume_openSquare, Hoelder.volume_openSquare, ENNReal.pow_le_pow_left_iff
      two_ne_zero] at h
    exact (ENNReal.ofReal_le_ofReal_iff hl.le).1 h
  obtain ⟨M, hM1, hM2⟩ := exists_nat_pow_near ((one_le_div ht).2 htl) (by norm_num : (1 : ℝ) < 3)
  set c : E := ⨍ y in openSquare z l, g y with hc
  set h : Plane → E := fun x => g x - c with hh
  have hhm : MemLp h 2 (volume.restrict (openSquare z l)) := hg.sub (memLp_const c)
  have hg' : MemLp g 2 (volume.restrict (openSquare z' t)) :=
    hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1 : fracSq s z' t g = fracSq s z' t ((openSquare z l).indicator h) := by
    rw [← fracSq_sub_const ht s c hg']
    refine fracSq_congr_ae ht s ?_
    filter_upwards [ae_restrict_mem (measurableSet_openSquare z' t)] with x hx
    rw [indicator_of_mem (hsub hx)]
  have h0 : avgNorm 2 z l (cellMean z l 0 h) = 0 := by
    have : cellMean z l 0 h =ᵐ[squareMeasure z l] (0 : Plane → E) := by
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem (measurableSet_openSquare z l)] with x hx
      have hk : x ∈ cell z l 0 (fun _ => 0) := by rwa [cell_zero]
      rw [hh, cellMean_sub hl 0 hg (memLp_const c), cellMean_const hl 0 c hk,
        cellMean_zero_of_mem hl g hx, ← hc, sub_self, Pi.zero_apply]
    rw [avgNorm, eLpNorm_congr_ae this, eLpNorm_zero]
  have hsum : ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 * s * n)) *
      avgNorm 2 z l (piece z l h n) ^ 2 ≤ ENNReal.ofReal w * fracSq s z l g := by
    refine (tsum_piece_le hl hhm s).trans_eq ?_
    rw [h0, hh, fracSq_sub_const hl s c hg, zero_pow two_ne_zero, zero_add, hw]
  have h3M : 4 * t * 3 ^ M / l ≤ 4 := by
    rw [le_div_iff₀ ht] at hM1
    rw [div_le_iff₀ hl]
    nlinarith
  have hpow : (3 : ℝ) ^ (-(2 * s * M)) ≤ w * ((t / l) ^ s) ^ 2 := by
    have h2 : ((3 : ℝ) ^ M)⁻¹ ≤ 3 * (t / l) := by
      have h3 : l / t < 3 * 3 ^ M := by rwa [pow_succ'] at hM2
      rw [div_lt_iff₀ ht] at h3
      rw [inv_le_iff_one_le_mul₀ (by positivity), mul_div_assoc', div_mul_eq_mul_div,
        le_div_iff₀ hl]
      nlinarith
    have h4 := Real.rpow_le_rpow (by positivity) h2 (by linarith : (0 : ℝ) ≤ 2 * s)
    have e1 : (((3 : ℝ) ^ M)⁻¹) ^ (2 * s) = (3 : ℝ) ^ (-(2 * s * M)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    have e2 : (3 * (t / l)) ^ (2 * s) = w * ((t / l) ^ s) ^ 2 := by
      rw [Real.mul_rpow (by norm_num) (div_pos ht hl).le, ← hw,
        ← Real.rpow_natCast ((t / l) ^ s), ← Real.rpow_mul (div_pos ht hl).le]
      congr 2
      push_cast
      ring
    rwa [e1, e2] at h4
  have hmain := fracSq_indicator_le (z' := z') hl ht hhm s M (K := 4) (by norm_num) h3M
  rw [← h1] at hmain
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, fracSemi_sq, fracSemi_sq]
  have hfin : fracSq s z' t g ≤ ENNReal.ofReal ((l / t) ^ 2 * 4 *
      (w * ((t / l) ^ s) ^ 2 * S ^ 2 * w)) * fracSq s z l g := by
    refine hmain.trans ((mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul'
      (ENNReal.ofReal_le_ofReal hpow) le_rfl) hsum)).trans_eq ?_)
    rw [hkS, ENNReal.ofReal_mul (p := (l / t) ^ 2 * 4) (by positivity),
      ENNReal.ofReal_mul (p := (l / t) ^ 2) (by positivity),
      ENNReal.ofReal_mul (p := w * ((t / l) ^ s) ^ 2 * S ^ 2) (by positivity),
      ENNReal.ofReal_mul (p := w * ((t / l) ^ s) ^ 2) (by positivity),
      ENNReal.ofReal_pow (p := l / t) (by positivity), ENNReal.ofReal_pow (p := S) hS0]
    ring
  refine (mul_le_mul' le_rfl hfin).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have e : t ^ 2 * ((l / t) ^ 2 * 4 * (w * ((t / l) ^ s) ^ 2 * S ^ 2 * w)) =
      (2 * w * S * l * (t / l) ^ s) ^ 2 := by
    field_simp
    ring
  rw [e]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hl.le) hP.le

end PlanarDrift
