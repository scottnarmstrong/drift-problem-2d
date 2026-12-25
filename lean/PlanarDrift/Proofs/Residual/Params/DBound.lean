module

public import PlanarDrift.Proofs.Elliptic.NormsBasic
public import PlanarDrift.Proofs.Residual.AssemblySums
public import PlanarDrift.Proofs.Residual.Params.Params
public import PlanarDrift.Statements.Residual.AllScales
public import PlanarDrift.Statements.Residual.Comparison
public import PlanarDrift.Statements.Residual.Tests

/-! `Residual.DBound`, (11.16), Step 2 of Lemma 11.10, §11.5: the number `D` of
Lemma 11.6 is at most `Λ e^{|x|/8} (a μ(τ)/τ + g)`. -/

public section

open Filter Topology Set Real MeasureTheory
open scoped ENNReal

namespace PlanarDrift

namespace ResParams

/-- A test function at scale `τ` from one at scale one. -/
lemma isTestAt_rescale {τ : ℝ} (hτ : 0 < τ) {x y : Plane} {φ : Plane → ℝ} (hφ : IsTestAt 1 y φ) :
    IsTestAt τ (x + τ • y) (fun z => φ (τ⁻¹ • (z - x))) where
  contDiff := hφ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul τ⁻¹)
  support := by
    have hc : Continuous fun z : Plane => τ⁻¹ • (z - x) :=
      (continuous_id.sub continuous_const).const_smul τ⁻¹
    refine (tsupport_comp_subset_preimage φ hc).trans fun z hz => ?_
    have h := hφ.support hz
    rw [Metric.mem_ball, dist_eq_norm] at h ⊢
    have e : z - (x + τ • y) = τ • (τ⁻¹ • (z - x) - y) := by
      rw [smul_sub, smul_inv_smul₀ hτ.ne']; abel
    rw [e, norm_smul, Real.norm_of_nonneg hτ.le]
    exact mul_lt_of_lt_one_right hτ h
  bound := fun j hj z => by
    have h1 : ContDiff ℝ j φ := hφ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
    have e : (fun z => φ (τ⁻¹ • (z - x))) = fun z => (fun w => φ (τ⁻¹ • w)) (z - x) := rfl
    rw [e, iteratedFDeriv_comp_sub (f := fun w => φ (τ⁻¹ • w)) j x z,
      congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) τ⁻¹ h1) (z - x), norm_smul, norm_pow,
      Real.norm_of_nonneg (inv_nonneg.2 hτ.le), ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hτ.ne', one_pow, one_mul]
    simpa using hφ.bound j hj (τ⁻¹ • (z - x))

/-- The change of variables `u = (z - x) / τ` in the plane. -/
lemma integral_rescale {τ : ℝ} (hτ : 0 < τ) (x : Plane) (f : Plane → ℝ) (φ : Plane → ℝ) :
    ∫ u, f (x + τ • u) * φ u = (τ ^ 2)⁻¹ * ∫ z, f z * φ (τ⁻¹ • (z - x)) := by
  have h1 : ∫ u, f (x + τ • u) * φ u = ∫ u, (fun v => f (x + v) * φ (τ⁻¹ • v)) (τ • u) := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp [inv_smul_smul₀ hτ.ne']
  rw [h1, Measure.integral_comp_smul_of_nonneg volume
      (fun v => f (x + v) * φ (τ⁻¹ • v)) τ (hR := hτ.le), finrank_euclideanSpace_fin, smul_eq_mul]
  congr 1
  have h2 := (measurePreserving_add_left (volume : Measure Plane) x).integral_comp
    (Homeomorph.addLeft x).measurableEmbedding (fun z => f z * φ (τ⁻¹ • (z - x)))
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp

/-- The dyadic scales `≥ τ`. -/
lemma exists_dyadic {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) < τ ∧ τ ≤ (1 / 2 : ℝ) ^ m := by
  have h : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) < τ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hτ (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn⟩
  classical
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0, pow_zero]; exact hτ1
  · have h1 := Nat.find_min h (Nat.sub_lt h0 one_pos)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h), not_lt] at h1
    exact h1

/-- `m ≤ P log g⁻¹` if `g^{P/4} ≤ 2^{-m}`. -/
lemma dyadic_le_log {g P : ℝ} {m : ℕ} (hg : 0 < g) (hP : 0 ≤ P) (hl : 0 ≤ log g⁻¹)
    (h : g ^ (P / 4) ≤ (1 / 2 : ℝ) ^ m) : (m : ℝ) ≤ P * log g⁻¹ := by
  have h1 := log_le_log (rpow_pos_of_pos hg _) h
  rw [log_rpow hg, log_pow, one_div, log_inv] at h1
  have h2 : P / 4 * log g = -(P / 4 * log g⁻¹) := by rw [log_inv]; ring
  have h3 := log_two_gt_d9
  have h4 : (m : ℝ) * (1 / 4) ≤ (m : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_left (by norm_num at h3 ⊢; linarith) m.cast_nonneg
  have h5 : 0 ≤ P * log g⁻¹ := mul_nonneg hP hl
  linarith

/-- `μ(t)/t` is nonincreasing. -/
lemma weight_div_le {S : Scales} (hg : 0 < S.g) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    S.weight t / t ≤ S.weight s / s := by
  have ht : 0 < t := hs.trans_le hst
  set θ := S.g ^ (S.P / 8) with hθ
  have hθ0 : 0 < θ := rpow_pos_of_pos hg _
  have key : ∀ u : ℝ, 0 < u → S.weight u / u = (max u θ / u) ^ (1 / 50 : ℝ) := fun u hu => by
    have hm : 0 < max u θ := lt_max_of_lt_left hu
    have e : u ^ (49 / 50 : ℝ) = u / u ^ (1 / 50 : ℝ) := by
      rw [eq_div_iff (rpow_pos_of_pos hu _).ne', ← rpow_add hu]; norm_num
    rw [Scales.weight, ← hθ, div_rpow hm.le hu.le, e]
    field_simp
  rw [key t ht, key s hs]
  refine rpow_le_rpow (div_nonneg (le_trans hθ0.le (le_max_right _ _)) ht.le) ?_ (by norm_num)
  rw [div_le_div_iff₀ ht hs]
  rcases le_total t θ with h | h
  · rw [max_eq_right h, max_eq_right (hst.trans h)]
    exact mul_le_mul_of_nonneg_left hst hθ0.le
  · rw [max_eq_left h]
    calc t * s ≤ t * max s θ := mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le
      _ = _ := mul_comm _ _

/-- The bound of the number `D` for one realization. -/
lemma average_bound {S : Scales} {Cp C₁ CT L : ℝ} {k : ℕ} {b : Drift} {a τ : ℝ} {x : Plane}
    (hreg : Residual.IsRegular S Cp (1 / 1000)) (ha : 0 ≤ a)
    (hA : 100 ≤ S.A) (hP : 1 ≤ S.P) (hC₁ : 0 < C₁) (hCT : 0 < CT) (hk : 1 ≤ k)
    (hL : 6 * CT * S.P + 1 + C₁ ≤ L)
    (hNsmall : (S.A * S.P + 2) * log S.g⁻¹ * S.g ^ (1 / 40 : ℝ) ≤ 1)
    (hT : ∀ (A : ℕ → ℝ) (m : ℕ),
      (1 / 2 : ℝ) ^ (m + 1) < τ →
      (∀ j ≤ m, SeminormLE (rhsPair S.η b S.r S.σ 0 S.r) ((1 / 2 : ℝ) ^ j) (A j)) →
      ∀ (x : Plane) (φ : Plane → ℝ), IsTestAt τ x φ →
        |∫ y, (rescale 0 S.r (density S.η b S.r) y - 1) * φ y| ≤
          CT * τ ^ 2 * Real.exp (‖x‖ / 8) * ∑ j ∈ Finset.range (m + 1), 2 ^ j * A j)
    (hb : S.CrudeBounds C₁ b) (hall : S.AllScales b a)
    (hτ1 : max (S.g ^ (S.P / 4)) S.r⁻¹ ≤ τ) (hτ2 : τ ≤ S.g ^ (1 / 40 : ℝ)) :
    IsAverageBound S.η b S.r S.N (τ * S.r) (S.r • x)
      (S.lam k L * Real.exp (‖x‖ / 8) * (a * (S.weight τ / τ) + S.g)) := by
  have hg : 0 < S.g := hreg.g_pos
  have hg2 : S.g ≤ 1 / 1000 := hreg.g_le
  have hg1 : S.g ≤ 1 := hg2.trans (by norm_num)
  have hl1 : 1 ≤ log S.g⁻¹ := (by norm_num : (1 : ℝ) ≤ (1 / 1000)⁻¹).trans hreg.le_log
  set l := log S.g⁻¹ with hl
  have hτ4 : S.g ^ (S.P / 4) ≤ τ := (le_max_left _ _).trans hτ1
  have hτ0 : 0 < τ := (rpow_pos_of_pos hg _).trans_le hτ4
  have hτ11 : τ ≤ 1 := hτ2.trans (rpow_le_one hg.le hg1 (by norm_num))
  have hA0 : 0 ≤ S.A := by linarith
  have hP0 : 0 ≤ S.P := by linarith
  have hNτ : (S.N : ℝ) * τ ≤ 1 := by
    have h1 : (S.N : ℝ) ≤ (S.A * S.P + 2) * l := by
      have := hreg.N_le
      rw [← hl] at this
      linarith
    have h2 : 0 ≤ (S.A * S.P + 2) * l := le_trans (Nat.cast_nonneg _) h1
    exact (mul_le_mul h1 hτ2 hτ0.le h2).trans hNsmall
  have hN0 : (0 : ℝ) < S.N := by exact_mod_cast hreg.odd_N.pos
  have hN1 : (1 : ℝ) ≤ S.N := by exact_mod_cast hreg.odd_N.pos
  have hw : 0 < S.weight τ := hτ0.trans_le (le_scaleWeight hτ0)
  set V : ℝ := a * (S.weight τ / τ) with hV
  have hV0 : 0 ≤ V := mul_nonneg ha (div_nonneg hw.le hτ0.le)
  have hlk : l ≤ l ^ k := le_self_pow₀ hl1 (by omega)
  have hlam : S.lam k L = L * l ^ k := rfl
  have hL0 : 0 ≤ L := by
    have : 0 ≤ 6 * CT * S.P := by positivity
    linarith
  have hlam1 : L ≤ S.lam k L := by
    rw [hlam]; exact le_mul_of_one_le_right hL0 (one_le_pow₀ hl1)
  constructor
  · intro y hy φ hφ
    obtain ⟨m, hm1, hm2⟩ := exists_dyadic hτ0 hτ11
    have hbound := hT (fun j => a * S.weight ((1 / 2 : ℝ) ^ j)) m hm1 (fun j _ => hall j)
      (x + τ • y) _ (isTestAt_rescale hτ0 (x := x) hφ)
    have e : ∫ u, (rescale (S.r • x) (τ * S.r) (density S.η b S.r) u - 1) * φ u =
        (τ ^ 2)⁻¹ * ∫ z, (rescale 0 S.r (density S.η b S.r) z - 1) * φ (τ⁻¹ • (z - x)) := by
      rw [← integral_rescale hτ0 x (fun z => rescale 0 S.r (density S.η b S.r) z - 1) φ]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have : S.r • x + (τ * S.r) • u = S.r • (x + τ • u) := by
        rw [smul_add, smul_smul, mul_comm τ]
      simp only [rescale, zero_add, this]
    have hsum : ∑ j ∈ Finset.range (m + 1), 2 ^ j * (a * S.weight ((1 / 2 : ℝ) ^ j)) ≤
        (m + 1 : ℕ) • V := by
      rw [← Finset.card_range (m + 1), ← Finset.sum_const, Finset.card_range]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hτj : τ ≤ (1 / 2 : ℝ) ^ j :=
        hm2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjm)
      have := weight_div_le (S := S) hg hτ0 hτj
      have e2 : (2 : ℝ) ^ j * (a * S.weight ((1 / 2 : ℝ) ^ j)) =
          a * (S.weight ((1 / 2 : ℝ) ^ j) / (1 / 2) ^ j) := by
        rw [one_div, inv_pow, div_inv_eq_mul]; ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left this ha
    have hm3 : ((m + 1 : ℕ) : ℝ) ≤ 3 * S.P * l := by
      have h1 := dyadic_le_log hg hP0 (by linarith : (0 : ℝ) ≤ log S.g⁻¹) (hτ4.trans hm2)
      rw [← hl] at h1
      have h2 : 1 ≤ S.P * l := one_le_mul_of_one_le_of_one_le hP hl1
      push_cast; linarith
    have hexp : Real.exp (‖x + τ • y‖ / 8) ≤ 2 * Real.exp (‖x‖ / 8) := by
      have h1 : ‖x + τ • y‖ ≤ ‖x‖ + 1 := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_of_nonneg hτ0.le, mul_comm]
        exact (mul_le_mul_of_nonneg_right hy hτ0.le).trans hNτ
      have h2 : Real.exp (1 / 8) ≤ 2 := by
        have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
        exact this.trans (by norm_num)
      calc Real.exp (‖x + τ • y‖ / 8) ≤ Real.exp (1 / 8 + ‖x‖ / 8) :=
            Real.exp_le_exp.2 (by linarith)
        _ ≤ _ := by rw [Real.exp_add]; gcongr
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range (m + 1), 2 ^ j * (a * S.weight ((1 / 2 : ℝ) ^ j)) := by
      refine Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (mul_nonneg ha ?_)
      exact le_trans (by positivity) (le_scaleWeight (by positivity))
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (τ ^ 2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans ?_
    have e3 : ∀ E X : ℝ, (τ ^ 2)⁻¹ * (CT * τ ^ 2 * E * X) = CT * E * X := fun E X => by
      field_simp
    rw [e3]
    have h1 : ∑ j ∈ Finset.range (m + 1), 2 ^ j * (a * S.weight ((1 / 2 : ℝ) ^ j)) ≤
        3 * S.P * l * V := by
      refine hsum.trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hm3 hV0
    have h2 : 6 * CT * S.P * l ≤ S.lam k L := by
      rw [hlam]
      exact mul_le_mul (by linarith) hlk (by linarith) hL0
    calc CT * Real.exp (‖x + τ • y‖ / 8) *
          ∑ j ∈ Finset.range (m + 1), 2 ^ j * (a * S.weight ((1 / 2 : ℝ) ^ j))
        ≤ CT * (2 * Real.exp (‖x‖ / 8)) * (3 * S.P * l * V) := by gcongr
      _ = (6 * CT * S.P * l) * Real.exp (‖x‖ / 8) * V := by ring
      _ ≤ S.lam k L * Real.exp (‖x‖ / 8) * (V + S.g) := by
          have := hg.le
          have : 0 ≤ S.lam k L := le_trans hL0 hlam1
          gcongr
          linarith
  · have hNτ0 : 0 < (S.N : ℝ) * τ := mul_pos hN0 hτ0
    have h4 := hb.fourth x ((S.N : ℝ) * τ) hNτ0 hNτ
    have e : (S.N : ℝ) * (τ * S.r) = (S.N : ℝ) * τ * S.r := by ring
    rw [e]
    have hexpN : Real.exp (-(S.N / 16)) ≤ S.g ^ (S.P + 1) := by
      rw [rpow_def_of_pos hg]
      refine Real.exp_le_exp.2 ?_
      have h1 := hreg.le_N
      rw [← hl] at h1
      have h2 : Real.log S.g = -l := by rw [hl, log_inv, neg_neg]
      have h3 : 16 * (S.P + 1) ≤ S.A * S.P := by
        have : 100 * S.P ≤ S.A * S.P := mul_le_mul_of_nonneg_right hA hP0
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ l by linarith)
      rw [h2]
      linarith
    set X : ℝ := C₁ * S.g ^ (-(S.P / 1000)) * ((S.N : ℝ) * τ) ^ (-(1 / 1000) : ℝ) *
      Real.exp (‖x‖ / 16) with hX
    have hX0 : 0 ≤ X := by
      have h1 := rpow_nonneg hg.le (-(S.P / 1000))
      have h2 := rpow_nonneg hNτ0.le (-(1 / 1000) : ℝ)
      positivity
    refine (mul_le_mul_right (add_le_add le_rfl h4) _).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hX0,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hXle : X ≤ C₁ * S.g ^ (-(S.P / 500)) * Real.exp (‖x‖ / 16) := by
      have h1 : ((S.N : ℝ) * τ) ^ (-(1 / 1000) : ℝ) ≤ S.g ^ (-(S.P / 4000)) := by
        have h2 : S.g ^ (S.P / 4) ≤ (S.N : ℝ) * τ :=
          hτ4.trans (le_mul_of_one_le_left hτ0.le hN1)
        have h3 := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hg _) h2
          (show (-(1 / 1000) : ℝ) ≤ 0 by norm_num)
        rw [← rpow_mul hg.le] at h3
        refine h3.trans_eq ?_
        congr 1; ring
      have h4 : S.g ^ (-(S.P / 1000)) * S.g ^ (-(S.P / 4000)) ≤ S.g ^ (-(S.P / 500)) := by
        rw [← rpow_add hg]
        exact rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
      have h5 := rpow_nonneg hg.le (-(S.P / 1000))
      rw [hX]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 h5).trans h4) hC₁.le
    have hgp : S.g ^ (S.P + 1) ≤ S.g := by
      refine (rpow_le_rpow_of_exponent_ge hg hg1 (by linarith : (1 : ℝ) ≤ S.P + 1)).trans_eq
        (rpow_one _)
    have hgq : S.g ^ (S.P + 1) * S.g ^ (-(S.P / 500)) ≤ S.g := by
      rw [← rpow_add hg]
      refine (rpow_le_rpow_of_exponent_ge hg hg1 (by linarith : (1 : ℝ) ≤ S.P + 1 + -(S.P / 500)))
        |>.trans_eq (rpow_one _)
    have hE1 : 1 ≤ Real.exp (‖x‖ / 16) := Real.one_le_exp (by positivity)
    have hE2 : Real.exp (‖x‖ / 16) ≤ Real.exp (‖x‖ / 8) :=
      Real.exp_le_exp.2 (by linarith [norm_nonneg x])
    calc Real.exp (-(S.N / 16)) * (1 + X)
        ≤ S.g ^ (S.P + 1) * (1 + C₁ * S.g ^ (-(S.P / 500)) * Real.exp (‖x‖ / 16)) :=
          mul_le_mul hexpN (add_le_add le_rfl hXle) (by linarith) (rpow_nonneg hg.le _)
      _ = S.g ^ (S.P + 1) * 1 +
            C₁ * (S.g ^ (S.P + 1) * S.g ^ (-(S.P / 500))) * Real.exp (‖x‖ / 16) := by ring
      _ ≤ S.g * Real.exp (‖x‖ / 16) + C₁ * S.g * Real.exp (‖x‖ / 16) := by
          refine add_le_add ?_ ?_
          · rw [mul_one]
            exact hgp.trans (le_mul_of_one_le_right hg.le hE1)
          · gcongr
      _ = (1 + C₁) * Real.exp (‖x‖ / 16) * S.g := by ring
      _ ≤ S.lam k L * Real.exp (‖x‖ / 8) * (V + S.g) := by
          have h1 : 1 + C₁ ≤ S.lam k L := by
            refine le_trans ?_ hlam1
            have : 0 ≤ 6 * CT * S.P := by positivity
            linarith
          have h2 : 0 ≤ S.lam k L := le_trans hL0 hlam1
          have := hg.le
          gcongr
          linarith

/-- The arithmetic of the second bound of (11.16): `τ ≤ μ(τ)`. -/
lemma size_bound {τ w a g l E M C δ L : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hτw : τ ≤ w) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hl : 1 ≤ l) (hE : 1 ≤ E) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hL : 2 * C * (1 + M) ≤ L) :
    C * τ * δ * (1 + M * l * E * (a * (w / τ) + g)) ≤ L * l * δ * (1 + a) * E * w := by
  obtain ⟨X, hX⟩ : ∃ X, X = l * E * ((1 + a) * w) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hw.le)
  have h1 : τ ≤ X := by
    rw [hX]
    refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (by linarith) hw.le)
      (one_le_mul_of_one_le_of_one_le hl hE))
    exact hτw.trans (le_mul_of_one_le_left hw.le (by linarith))
  have h2 : a * w + τ * g ≤ (1 + a) * w := by
    have : τ * g ≤ w := (mul_le_of_le_one_right hτ.le hg1).trans hτw
    linarith
  have h3 : τ * (1 + M * l * E * (a * (w / τ) + g)) = τ + M * (l * E * (a * w + τ * g)) := by
    field_simp
  have h4 : M * (l * E * (a * w + τ * g)) ≤ M * X := by
    rw [hX]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 ?_) hM
    exact mul_nonneg (by linarith) (by linarith)
  have h5 : τ * (1 + M * l * E * (a * (w / τ) + g)) ≤ (1 + M) * X := by
    rw [h3]; linarith
  have h6 : 0 ≤ (1 + M) * X := mul_nonneg (by linarith) hX0
  calc C * τ * δ * (1 + M * l * E * (a * (w / τ) + g))
      = C * δ * (τ * (1 + M * l * E * (a * (w / τ) + g))) := by ring
    _ ≤ C * δ * ((1 + M) * X) := mul_le_mul_of_nonneg_left h5 (mul_nonneg hC hδ)
    _ ≤ 2 * C * δ * ((1 + M) * X) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hδ) h6
        linarith
    _ = (2 * C * (1 + M)) * (δ * X) := by ring
    _ ≤ L * (δ * X) := mul_le_mul_of_nonneg_right hL (mul_nonneg hδ hX0)
    _ = _ := by rw [hX]; ring

end ResParams

open ResParams in
/-- `u.CU.Dbound`, Step 2, from Lemma 11.2 (ii), Lemma 11.6 (ii) and Proposition 4.3 (through
`Residual.Params`). -/
theorem Residual.DBound.proof_of (hF : Flow.Running.Stmt) (hTD : Residual.TestsDensity.Stmt)
    (hCS : Residual.ComparisonSize.Stmt) : Residual.DBound.Stmt := by
  intro μ _ Q hμ C₁ hC₁
  have hQ := hμ.nondegenerate
  obtain ⟨CT, hCT, hTD⟩ := hTD
  obtain ⟨δ₀, CS, hδ₀, hCS0, hCS⟩ := hCS
  obtain ⟨Cp, -, hpar⟩ := Residual.Params.proof_of hF μ Q hμ
  refine ⟨1, 100, fun A hA => ?_⟩
  obtain ⟨P1, hpar⟩ := hpar A (min δ₀ (1 / 1000)) hA (lt_min hδ₀ (by norm_num))
  refine ⟨max 1 P1, fun Cst P hCst hP => ?_⟩
  simp only [max_le_iff] at hP
  obtain ⟨hP, hP1⟩ := hP
  obtain ⟨L1, e1, -, he1, hpar⟩ := hpar Cst P hCst hP1
  have ev : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), (A * P + 2) * log g⁻¹ ^ 1 * g ^ (1 / 40 : ℝ) ≤ 1 :=
    (eventually_log_pow_mul_rpow_le (A * P + 2) 1 (a := 1 / 40) (b := 0) (by norm_num)).mono
      fun g h => by rwa [rpow_zero] at h
  obtain ⟨e2, he2, h2⟩ := exists_eta_of_eventually ev hQ
  obtain ⟨L, hL1, hLT, hLS⟩ : ∃ L : ℝ, 1 ≤ L ∧ 6 * CT * P + 1 + C₁ ≤ L ∧
      2 * CS * (1 + (6 * CT * P + 1 + C₁)) ≤ L := by
    have : 0 ≤ 6 * CT * P := by positivity
    refine ⟨max (6 * CT * P + 1 + C₁) (2 * CS * (1 + (6 * CT * P + 1 + C₁))),
      le_trans (by linarith) (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  refine ⟨L, min 1 (min e1 e2), hL1, lt_min one_pos (lt_min he1 he2), ?_⟩
  intro η hη R hR hInd r hr b d a τ x ha hb hall hτ1 hτ2 hcomp
  obtain ⟨hη0, hη⟩ := hη
  simp only [le_min_iff] at hη
  obtain ⟨n0, n1, n2⟩ := hη
  have hR1 : 1 ≤ R :=
    (one_le_rpow_of_pos_of_le_one_of_nonpos hη0 n0 (by norm_num)).trans hR
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (hR1.trans hr.1)
  have hreg0 := hpar η ⟨hη0, n1⟩ R hR hInd r hr
  have h2 := h2 η ⟨hη0, n2⟩ r
  rw [pow_one] at h2
  obtain ⟨S, hS⟩ : ∃ S : Scales, S = ⟨μ, inferInstance, Q, η, A, Cst, P, r⟩ := ⟨_, rfl⟩
  have eg : S.g = coupling η Q r := by rw [hS]; rfl
  have eη : S.η = η := by rw [hS]
  have eQ : S.Q = Q := by rw [hS]
  have eA : S.A = A := by rw [hS]
  have eP : S.P = P := by rw [hS]
  have er : S.r = r := by rw [hS]
  rw [← hS] at hreg0 hb hall hτ1 hτ2 hcomp ⊢
  have hreg : Residual.IsRegular S Cp (1 / 1000) :=
    { hreg0 with
      g_le := hreg0.g_le.trans (min_le_right _ _)
      le_log := (inv_anti₀ (lt_min hδ₀ (by norm_num)) (min_le_right _ _)).trans hreg0.le_log
      le_r₀ := (inv_anti₀ (lt_min hδ₀ (by norm_num)) (min_le_right _ _)).trans hreg0.le_r₀
      δ_le := hreg0.δ_le.trans (min_le_right _ _) }
  have hη0' : 0 < S.η := eη ▸ hη0
  have hr0' : 0 < S.r := er ▸ hr0
  have hav := average_bound (k := 1) (C₁ := C₁) (CT := CT) (L := L) (x := x) (a := a)
    (τ := τ) hreg ha (eA ▸ hA) (eP ▸ hP) hC₁ hCT le_rfl (by rw [eP]; exact hLT)
    (by rw [eA, eP, eg]; exact h2)
    (fun As m hm hsem => hTD S.η S.r S.σ b As m τ hη0' hr0' hreg.σ_mem
      ((rpow_pos_of_pos hreg.g_pos _).trans_le ((le_max_left _ _).trans hτ1))
      (hτ2.trans (rpow_le_one hreg.g_pos.le (hreg.g_le.trans (by norm_num)) (by norm_num))) hm
      hsem) hb hall hτ1 hτ2
  refine ⟨hav, fun φ hφ => ?_⟩
  have hg : 0 < S.g := hreg.g_pos
  have hg1 : S.g ≤ 1 := hreg.g_le.trans (by norm_num)
  have hl1 : 1 ≤ log S.g⁻¹ := (by norm_num : (1 : ℝ) ≤ (1 / 1000)⁻¹).trans hreg.le_log
  have hτ4 : S.g ^ (S.P / 4) ≤ τ := (le_max_left _ _).trans hτ1
  have hτ0 : 0 < τ := (rpow_pos_of_pos hg _).trans_le hτ4
  have hτ11 : τ ≤ 1 := hτ2.trans (rpow_le_one hg.le hg1 (by norm_num))
  have hs1 : max 1 (S.g ^ (S.P / 4) * S.r) ≤ τ * S.r := by
    refine max_le ?_ (mul_le_mul_of_nonneg_right hτ4 hr0'.le)
    have := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hτ1) hr0'.le
    rwa [inv_mul_cancel₀ hr0'.ne'] at this
  have hs2 : τ * S.r ≤ S.g ^ (1 / 40 : ℝ) * S.r := mul_le_mul_of_nonneg_right hτ2 hr0'.le
  obtain ⟨-, -, -, -, hdiff, -, hδσ, hNs, hlogs⟩ := hreg.lengths _ hs1 hs2
  have hN100 : (100 : ℝ) ≤ S.N := by
    have a1 : (100 : ℝ) * 1 ≤ S.A * S.P :=
      mul_le_mul (eA ▸ hA) (eP ▸ hP) zero_le_one (by rw [eA]; linarith)
    have a2 : (100 : ℝ) * 1 * 1 ≤ S.A * S.P * log S.g⁻¹ :=
      mul_le_mul a1 hl1 zero_le_one (by linarith)
    linarith [hreg.le_N]
  have hN24 : 24 ≤ S.N := by
    have : (24 : ℝ) ≤ S.N := by linarith
    exact_mod_cast this
  have hw : 0 < S.weight τ := hτ0.trans_le (le_scaleWeight hτ0)
  set V : ℝ := a * (S.weight τ / τ) with hV
  have hV0 : 0 ≤ V := mul_nonneg ha (div_nonneg hw.le hτ0.le)
  set D : ℝ := S.lam 1 L * Real.exp (‖x‖ / 8) * (V + S.g) with hD
  have hset : ComparisonSetting S.μ S.Q S.η S.P S.N S.δ (τ * S.r) S.r (S.r • x) b d D :=
    { eta_pos := hη0'
      one_le := (le_max_left _ _).trans hs1
      le := mul_le_of_le_one_left hr0'.le hτ11
      odd := hreg.odd_N
      three_le := by omega
      delta_pos := hreg.δ_pos
      delta_le := hreg.δ_le.trans (by norm_num)
      diffusivity := hdiff
      completion := hcomp
      large := hN24
      log_le := hlogs
      average := hav }
  have hlam : S.lam 1 L = L * log S.g⁻¹ := by rw [Scales.lam, pow_one]
  -- the size
  have hτw : τ ≤ S.weight τ := le_scaleWeight hτ0
  have hE : 1 ≤ Real.exp (‖x‖ / 8) := Real.one_le_exp (by positivity)
  set E := Real.exp (‖x‖ / 8) with hEdef
  set l := log S.g⁻¹ with hl
  have hD0 : 0 ≤ D := by
    have : 0 ≤ S.lam 1 L := by rw [hlam]; exact mul_nonneg (by linarith) (by linarith)
    have := hg.le
    positivity
  -- `D` is bounded already with the constant `6 CT P + 1 + C₁`
  have hav' := average_bound (k := 1) (C₁ := C₁) (CT := CT) (L := 6 * CT * S.P + 1 + C₁)
    (x := x) (a := a) (τ := τ) hreg ha (eA ▸ hA) (eP ▸ hP) hC₁ hCT le_rfl le_rfl
    (by rw [eA, eP, eg]; exact h2)
    (fun As m hm hsem => hTD S.η S.r S.σ b As m τ hη0' hr0' hreg.σ_mem hτ0 hτ11 hm
      hsem) hb hall hτ1 hτ2
  set M : ℝ := 6 * CT * S.P + 1 + C₁ with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ 6 * CT * S.P := mul_nonneg (by positivity) (by rw [eP]; linarith)
    linarith
  have hsize' := hCS S.μ S.Q S.η S.P S.N S.δ τ S.r x b d (S.lam 1 M * E * (V + S.g))
    { hset with average := hav' } (hreg0.δ_le.trans (min_le_left _ _)) S.σ hreg.σ_mem hδσ φ hφ
  have hlamM : S.lam 1 M = M * l := by rw [Scales.lam, pow_one]
  have hfinal : CS * τ * S.δ * (1 + S.lam 1 M * E * (V + S.g)) ≤
      S.lam 1 L * S.δ * (1 + a) * E * S.weight τ := by
    rw [hlamM, hlam, hV]
    exact size_bound hτ0 hw hτw ha hg.le hg1 hl1 hE hM0 hCS0.le hreg.δ_pos.le
      (by rw [hM, eP]; exact hLS)
  exact hsize'.trans hfinal

end PlanarDrift
