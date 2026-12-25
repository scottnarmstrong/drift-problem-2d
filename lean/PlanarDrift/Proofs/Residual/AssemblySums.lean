module

public import PlanarDrift.Defs.Residual
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Sums over dyadic scales for the proofs of Proposition 4.10 and Proposition 11.11, §11.5, §11.5.
-/

public section

open MeasureTheory Set

namespace PlanarDrift

/-- The weight `min(x, 1/x)^{1/100}` for `x = l/t`, `t = 2^{-j}`. -/
@[expose] noncomputable def scaleGap (l : ℝ) (j : ℕ) : ℝ :=
  min (l * 2 ^ j) (l * 2 ^ j)⁻¹ ^ (1 / 100 : ℝ)

lemma scaleGap_nonneg {l : ℝ} (hl : 0 < l) (j : ℕ) : 0 ≤ scaleGap l j := by
  unfold scaleGap; positivity

/-- A sum which is geometric in both directions. -/
lemma exists_sum_scaleGap_le : ∃ K : ℝ, 0 < K ∧ ∀ l : ℝ, 0 < l → l ≤ 2 →
    Summable (scaleGap l) ∧ ∑' j, scaleGap l j ≤ K := by
  set q : ℝ := (1 / 2 : ℝ) ^ (1 / 100 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hgeo : Summable fun i : ℕ => q ^ i := summable_geometric_of_lt_one hq0.le hq1
  have hpow : ∀ i : ℕ, ((1 / 2 : ℝ) ^ i) ^ (1 / 100 : ℝ) = q ^ i := fun i => by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  refine ⟨3 * ∑' i : ℕ, q ^ i, by
    have := hgeo.tsum_pos (fun i => (pow_pos hq0 i).le) 0 (by simp); positivity, ?_⟩
  intro l hl hl2
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := l / 2) (y := (1 / 2 : ℝ))
    (by positivity) (by linarith) (by norm_num) (by norm_num)
  have h1 : (1 / 2 : ℝ) ^ n < l := by rw [pow_succ] at hn1; linarith
  have h2 : l ≤ 2 * (1 / 2 : ℝ) ^ n := by linarith
  have hnn : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have hbig : ∀ i : ℕ, scaleGap l (i + n) ≤ q ^ i := by
    intro i
    rw [← hpow, scaleGap]
    have hx : (2 : ℝ) ^ i ≤ l * 2 ^ (i + n) := by
      calc (2 : ℝ) ^ i = (1 / 2 : ℝ) ^ n * 2 ^ n * 2 ^ i := by rw [hnn, one_mul]
        _ ≤ l * 2 ^ n * 2 ^ i := by gcongr
        _ = _ := by rw [pow_add]; ring
    refine Real.rpow_le_rpow (by positivity) ((min_le_right _ _).trans ?_) (by norm_num)
    calc (l * 2 ^ (i + n))⁻¹ ≤ ((2 : ℝ) ^ i)⁻¹ := by gcongr
      _ = (1 / 2 : ℝ) ^ i := by rw [one_div, inv_pow]
  have hsmall : ∀ j ∈ Finset.range n, scaleGap l j ≤ 2 * q ^ (n - 1 - j) := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    have hx : l * 2 ^ j ≤ 2 * (1 / 2 : ℝ) ^ (n - 1 - j) := by
      calc l * 2 ^ j ≤ 2 * (1 / 2 : ℝ) ^ n * 2 ^ j := by gcongr
        _ = 2 * ((1 / 2 : ℝ) ^ (n - j) * ((1 / 2 : ℝ) ^ j * 2 ^ j)) := by
          rw [← mul_assoc ((1 / 2 : ℝ) ^ (n - j)), ← pow_add, Nat.sub_add_cancel hj.le]; ring
        _ = 2 * (1 / 2 : ℝ) ^ (n - j) := by rw [← mul_pow]; norm_num
        _ ≤ _ := by
          have : (1 / 2 : ℝ) ^ (n - j) ≤ (1 / 2 : ℝ) ^ (n - 1 - j) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
    calc scaleGap l j ≤ (2 * (1 / 2 : ℝ) ^ (n - 1 - j)) ^ (1 / 100 : ℝ) :=
          Real.rpow_le_rpow (by positivity) ((min_le_left _ _).trans hx) (by norm_num)
      _ = 2 ^ (1 / 100 : ℝ) * q ^ (n - 1 - j) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), hpow]
      _ ≤ 2 * q ^ (n - 1 - j) := by
          have : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at this
          gcongr
  have hs' : Summable fun i => scaleGap l (i + n) :=
    Summable.of_nonneg_of_le (fun i => scaleGap_nonneg hl _) hbig hgeo
  have hs : Summable (scaleGap l) := (summable_nat_add_iff n).1 hs'
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add n]
  have e1 : ∑ j ∈ Finset.range n, scaleGap l j ≤ 2 * ∑' i : ℕ, q ^ i := by
    calc ∑ j ∈ Finset.range n, scaleGap l j ≤ ∑ j ∈ Finset.range n, 2 * q ^ (n - 1 - j) :=
          Finset.sum_le_sum hsmall
      _ = 2 * ∑ j ∈ Finset.range n, q ^ j := by
          rw [← Finset.mul_sum, Finset.sum_range_reflect (fun j => q ^ j) n]
      _ ≤ _ := by
          have := hgeo.sum_le_tsum (Finset.range n) fun i _ => (pow_pos hq0 i).le
          linarith
  have e2 : ∑' i, scaleGap l (i + n) ≤ ∑' i : ℕ, q ^ i := hs'.tsum_le_tsum hbig hgeo
  linarith

/-- The terms of the sum in the proof of Proposition 4.10, §11.5. -/
lemma min_mul_rpow_le {l : ℝ} (hl : 0 < l) (j : ℕ) :
    min 1 (l * 2 ^ j) * ((1 / 2 : ℝ) ^ j) ^ (99 / 100 : ℝ) ≤
      l ^ (99 / 100 : ℝ) * scaleGap l j := by
  set x : ℝ := l * 2 ^ j with hx
  have hx0 : 0 < x := by positivity
  have ht : (1 / 2 : ℝ) ^ j = l * x⁻¹ := by rw [hx, one_div, inv_pow]; field_simp
  rw [ht, Real.mul_rpow hl.le (by positivity), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [scaleGap, ← hx]
  rcases le_total x 1 with h | h
  · rw [min_eq_right h, min_eq_left (h.trans (by rwa [one_le_inv₀ hx0]))]
    have : x * x⁻¹ ^ (99 / 100 : ℝ) = x ^ (1 / 100 : ℝ) := by
      rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]
      nth_rewrite 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]; norm_num
    exact this.le
  · rw [min_eq_left h, min_eq_right ((inv_le_one_of_one_le₀ h).trans h), one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (inv_le_one_of_one_le₀ h)
      (by norm_num)

/-- The weight `μ(t)` with the number `θ = g^{P/8}`. -/
@[expose] noncomputable def scaleWeight (θ t : ℝ) : ℝ := t ^ (49 / 50 : ℝ) * max t θ ^ (1 / 50 : ℝ)

lemma le_scaleWeight {θ t : ℝ} (ht : 0 < t) : t ≤ scaleWeight θ t := by
  calc t = t ^ (49 / 50 : ℝ) * t ^ (1 / 50 : ℝ) := by rw [← Real.rpow_add ht]; norm_num
    _ ≤ _ := by
      unfold scaleWeight
      gcongr
      exact le_max_left _ _

/-- The terms of the sum in the proof of Proposition 11.11, §11.5. -/
lemma min_mul_scaleWeight_le {l θ : ℝ} (hl : 0 < l) (j : ℕ) :
    min 1 (l * 2 ^ j) * scaleWeight θ ((1 / 2 : ℝ) ^ j) ≤
      scaleWeight θ l * scaleGap l j +
        scaleWeight θ l * {j : ℕ | θ ≤ (1 / 2 : ℝ) ^ j}.indicator 1 j := by
  set x : ℝ := l * 2 ^ j with hx
  have hx0 : 0 < x := by positivity
  set t : ℝ := (1 / 2 : ℝ) ^ j with ht
  have ht0 : 0 < t := by positivity
  have htx : t = l * x⁻¹ := by rw [hx, ht, one_div, inv_pow]; field_simp
  have hw : 0 < scaleWeight θ l := hl.trans_le (le_scaleWeight hl)
  have hind : (0 : ℝ) ≤ {j : ℕ | θ ≤ (1 / 2 : ℝ) ^ j}.indicator (1 : ℕ → ℝ) j :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  rcases le_total 1 x with h | h
  · have htl : t ≤ l := by
      rw [htx]; exact mul_le_of_le_one_right hl.le (inv_le_one_of_one_le₀ h)
    have : min 1 x * scaleWeight θ t ≤ scaleWeight θ l * scaleGap l j := by
      rw [min_eq_left h, one_mul, scaleGap, ← hx,
        min_eq_right ((inv_le_one_of_one_le₀ h).trans h)]
      calc scaleWeight θ t ≤ t ^ (49 / 50 : ℝ) * max l θ ^ (1 / 50 : ℝ) := by
            unfold scaleWeight; gcongr
        _ = scaleWeight θ l * x⁻¹ ^ (49 / 50 : ℝ) := by
            rw [scaleWeight, htx, Real.mul_rpow hl.le (by positivity)]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ hw.le
            exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (inv_le_one_of_one_le₀ h)
              (by norm_num)
    have h2 := mul_nonneg hw.le hind
    linarith
  · rw [min_eq_right h]
    have hlt : l ≤ t := by
      rw [htx]; exact le_mul_of_one_le_right hl.le (by rwa [one_le_inv₀ hx0])
    have hxt : x * t = l := by rw [htx]; field_simp
    rcases le_or_gt θ t with hθ | hθ
    · have e : scaleWeight θ t = t := by
        rw [scaleWeight, max_eq_left hθ, ← Real.rpow_add ht0]; norm_num
      have : {j : ℕ | θ ≤ (1 / 2 : ℝ) ^ j}.indicator (1 : ℕ → ℝ) j = 1 :=
        indicator_of_mem (by simpa [ht] using hθ) _
      rw [e, hxt, this, mul_one]
      have h1 := mul_nonneg hw.le (scaleGap_nonneg hl j)
      linarith [le_scaleWeight (θ := θ) hl]
    · have : x * scaleWeight θ t ≤ scaleWeight θ l * scaleGap l j := by
        rw [scaleGap, ← hx, min_eq_left (h.trans (by rwa [one_le_inv₀ hx0]))]
        calc x * scaleWeight θ t = scaleWeight θ l * x ^ (1 / 50 : ℝ) := by
              have hθ0 : 0 < θ := ht0.trans hθ
              rw [scaleWeight, scaleWeight, max_eq_right hθ.le,
                max_eq_right (hlt.trans hθ.le), ← hxt, Real.mul_rpow hx0.le ht0.le]
              have : x = x ^ (49 / 50 : ℝ) * x ^ (1 / 50 : ℝ) := by
                rw [← Real.rpow_add hx0]; norm_num
              nth_rewrite 1 [this]; ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ hw.le
              exact Real.rpow_le_rpow_of_exponent_ge hx0 h (by norm_num)
      have h2 := mul_nonneg hw.le hind
      linarith

/-- The number of dyadic scales between `θ` and one. -/
lemma sum_scales_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    Summable ({j : ℕ | θ ≤ (1 / 2 : ℝ) ^ j}.indicator (1 : ℕ → ℝ)) ∧
      ∑' j, {j : ℕ | θ ≤ (1 / 2 : ℝ) ^ j}.indicator (1 : ℕ → ℝ) j ≤ 1 + 2 * Real.log θ⁻¹ := by
  have hlog : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg (by rwa [one_le_inv₀ h0])
  set n := ⌊2 * Real.log θ⁻¹⌋₊ with hn
  have hsupp : ∀ j ∉ Finset.range (n + 1),
      {j : ℕ | θ ≤ (1 / 2 : ℝ) ^ j}.indicator (1 : ℕ → ℝ) j = 0 := by
    intro j hj
    refine indicator_of_notMem (fun h => hj ?_) _
    have h2 : θ ≤ (1 / 2 : ℝ) ^ j := h
    have h3 : (2 : ℝ) ^ j ≤ θ⁻¹ := by
      rw [one_div, inv_pow] at h2
      exact (le_inv_comm₀ h0 (by positivity)).1 h2
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_pow] at h4
    have h5 := Real.log_two_gt_d9
    refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_))
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    nlinarith
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp]
  calc ∑ j ∈ Finset.range (n + 1), {j : ℕ | θ ≤ (1 / 2 : ℝ) ^ j}.indicator (1 : ℕ → ℝ) j
      ≤ ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) j
    _ = n + 1 := by simp
    _ ≤ _ := by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Real.log θ⁻¹)]

lemma SeminormLE.mono {L : (Plane → Plane) → ℝ} {t A B : ℝ} (h : SeminormLE L t A) (hAB : A ≤ B) :
    SeminormLE L t B := fun x φ hφ => (h x φ hφ).trans (by gcongr)

end PlanarDrift
